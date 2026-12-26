// Maps — OpenStreetMap's map, searching it, places kept, and measuring.
//
// Tiles and search answers come through com.freebsdx.Fetch: Maps is sandboxed, and xfetch
// does the HTTPS and keeps tiles on the disk. The map is put together from them here, as
// one picture. What a search says, distances and the places kept: places.h.

#include "places.h"
#include "xkit/app_settings.h"
#include "xkit/translator.h"
#include "xkit/clipboard.h"
#include "xkit/widget.h"
#include "xkit/application.h"
#include "xkit/xbus_client.h"
#include "shared/protocol.h"
#include "xkit/fetch.h"
#include "xrender/font_manager.h"
#include <png.h>
#include <chrono>
#include <map>
#include <memory>
#include <optional>
#include <utility>
#include <string>
#include <vector>
#include <cstring>
#include <cstdlib>
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <functional>
#include <thread>
#include <mutex>
#include <unordered_map>
#include <sstream>
#include <list>

using namespace fbx::xkit;
using namespace fbx::shared;

// ── Constants ─────────────────────────────────────────────────────────────────

static constexpr int    kTileSize      = 256;
static constexpr float  kToolbarH      = 48.0f;
static constexpr int    kZoomMin       = 0;
static constexpr int    kZoomMax       = 18;
static constexpr int    kMemCacheMax   = 256;   // max decoded tiles in memory
static constexpr double kDefaultLat    = 48.8566;  // Paris
static constexpr double kDefaultLon    = 2.3522;
static constexpr int    kDefaultZoom   = 12;

static const char* kTileUrlFmt     = "https://tile.openstreetmap.org/%d/%d/%d.png";
// Where the computer is when there's no GPS receiver: ip-api.com's guess from its address on
// the internet (free, no key, HTTP only on the free tier). Asked only when "My Location"
// is pressed, and it tells ip-api.com that address: FREEBSDX_MAPS_IP_GEO=0 turns it off.
// It's the internet provider's area, often not the town (a Yongin line answers "Seoul").
static const char* kIpApiUrl = "http://ip-api.com/json?fields=status,lat,lon,city";

// ── Tile key ──────────────────────────────────────────────────────────────────

struct TileKey {
    int z, x, y;
    bool operator==(const TileKey& o) const noexcept {
        return z == o.z && x == o.x && y == o.y;
    }
};
struct TileKeyHash {
    size_t operator()(const TileKey& k) const noexcept {
        size_t h = static_cast<size_t>(k.z);
        h ^= static_cast<size_t>(k.x) * 2654435761ULL + 0x9e3779b9 + (h << 6) + (h >> 2);
        h ^= static_cast<size_t>(k.y) * 2246822519ULL + 0x9e3779b9 + (h << 6) + (h >> 2);
        return h;
    }
};

// ── POI ───────────────────────────────────────────────────────────────────────

struct Poi {
    double      lat, lon;
    std::string name;
    uint8_t     r{220}, g{50}, b{50};  // marker colour
};

// ── Map state ─────────────────────────────────────────────────────────────────

// The map canvas: the window's map area (set from the window size, at start and
// as it's resized). Defaults only matter before the window exists.
static int                g_map_w    = 1100;
static int                g_map_h    = 640;
static double             g_lat      = kDefaultLat;
static double             g_lon      = kDefaultLon;
static int                g_zoom     = kDefaultZoom;
static std::vector<Poi>   g_pois;

// Memory tile cache (LRU eviction via doubly-linked list + map)
static std::mutex         g_cache_mutex;
using TilePixels = std::vector<uint8_t>;  // RGBA, 256×256×4
struct CacheEntry {
    TileKey    key;
    TilePixels pixels;
};
static std::list<CacheEntry>                                      g_lru_list;
static std::unordered_map<TileKey, std::list<CacheEntry>::iterator,
                          TileKeyHash>                            g_cache_map;

// Set of tiles currently being fetched (to avoid duplicate requests)
static std::mutex              g_pending_mutex;
static std::unordered_map<TileKey, bool, TileKeyHash> g_pending;

// Rebuild hook (set in main after widget creation)
static std::function<void()>   g_redraw;

// Tiles arrive in bursts: repaint once for the burst, not once per tile (each
// repaint renders and uploads the whole map). UI thread only.
static bool g_redraw_queued = false;
static void requestRedraw() {
    if (g_redraw_queued) return;
    g_redraw_queued = true;
    XApplication::post([] {
        g_redraw_queued = false;
        if (g_redraw) g_redraw();
    });
}

// ── Helpers: coordinate math ──────────────────────────────────────────────────

static double lon2tx(double lon, int z) noexcept {
    return (lon + 180.0) / 360.0 * (1 << z);
}
static double lat2ty(double lat, int z) noexcept {
    double lr = lat * M_PI / 180.0;
    return (1.0 - std::log(std::tan(lr) + 1.0 / std::cos(lr)) / M_PI) / 2.0 * (1 << z);
}
static double tx2lon(double x, int z) noexcept {
    return x / (1 << z) * 360.0 - 180.0;
}
static double ty2lat(double y, int z) noexcept {
    double n = M_PI - 2.0 * M_PI * y / (1 << z);
    return 180.0 / M_PI * std::atan(0.5 * (std::exp(n) - std::exp(-n)));
}

static double wrapLon(double lon) noexcept { return lon - 360.0 * std::floor((lon + 180.0) / 360.0); }

// Pixel coordinates of a lat/lon in the composite canvas
static void latlonToPixel(double lat, double lon, int z,
                           double cx, double cy,
                           int& px, int& py) noexcept {
    double tx = lon2tx(lon, z);
    double ty = lat2ty(lat, z);
    // canvas center corresponds to (cx, cy) in tile-space
    double origin_x = g_map_w / 2.0 - cx * kTileSize;
    double origin_y = g_map_h / 2.0 - cy * kTileSize;
    px = static_cast<int>(origin_x + tx * kTileSize);
    py = static_cast<int>(origin_y + ty * kTileSize);
}

// ── PNG decode ────────────────────────────────────────────────────────────────

// Decode a PNG file to RGBA (256×256×4). Returns empty on failure.
// Decodes from an open stream and closes it.
static TilePixels decodePngStream(FILE* fp) {
    if (!fp) return {};

    uint8_t sig[8];
    if (std::fread(sig, 1, 8, fp) != 8 || png_sig_cmp(sig, 0, 8)) {
        std::fclose(fp);
        return {};
    }

    png_structp png = png_create_read_struct(
        PNG_LIBPNG_VER_STRING, nullptr, nullptr, nullptr);
    if (!png) { std::fclose(fp); return {}; }

    png_infop info = png_create_info_struct(png);
    if (!info) {
        png_destroy_read_struct(&png, nullptr, nullptr);
        std::fclose(fp);
        return {};
    }

    if (setjmp(png_jmpbuf(png))) {
        png_destroy_read_struct(&png, &info, nullptr);
        std::fclose(fp);
        return {};
    }

    png_init_io(png, fp);
    png_set_sig_bytes(png, 8);
    png_read_info(png, info);

    int w   = static_cast<int>(png_get_image_width(png, info));
    int h   = static_cast<int>(png_get_image_height(png, info));
    int ct  = png_get_color_type(png, info);
    int bd  = png_get_bit_depth(png, info);

    // Normalise to 8-bit RGBA
    if (bd == 16) png_set_strip_16(png);
    if (ct == PNG_COLOR_TYPE_PALETTE) png_set_palette_to_rgb(png);
    if (ct == PNG_COLOR_TYPE_GRAY && bd < 8) png_set_expand_gray_1_2_4_to_8(png);
    if (png_get_valid(png, info, PNG_INFO_tRNS)) png_set_tRNS_to_alpha(png);
    if (ct == PNG_COLOR_TYPE_RGB  || ct == PNG_COLOR_TYPE_GRAY ||
        ct == PNG_COLOR_TYPE_PALETTE)
        png_set_filler(png, 0xFF, PNG_FILLER_AFTER);
    if (ct == PNG_COLOR_TYPE_GRAY || ct == PNG_COLOR_TYPE_GRAY_ALPHA)
        png_set_gray_to_rgb(png);
    png_read_update_info(png, info);

    TilePixels pixels(static_cast<size_t>(w) * h * 4, 0xFF);
    std::vector<png_bytep> rows(h);
    for (int i = 0; i < h; ++i)
        rows[i] = pixels.data() + static_cast<ptrdiff_t>(i) * w * 4;
    png_read_image(png, rows.data());
    png_destroy_read_struct(&png, &info, nullptr);
    std::fclose(fp);

    // If tile isn't exactly 256×256, scale trivially (shouldn't normally happen)
    if (w != kTileSize || h != kTileSize) {
        TilePixels scaled(kTileSize * kTileSize * 4, 0x88);
        int sw = std::min(w, kTileSize), sh = std::min(h, kTileSize);
        for (int r = 0; r < sh; ++r)
            std::memcpy(scaled.data() + r * kTileSize * 4,
                        pixels.data() + r * w * 4,
                        static_cast<size_t>(sw) * 4);
        return scaled;
    }
    return pixels;
}

// A tile from the downloaded bytes. (Keeping tiles on disk is xfetch's job: this
// sandbox can't reach a cache directory.)
static TilePixels decodePngMemory(std::string& body) {
    return decodePngStream(::fmemopen(body.data(), body.size(), "rb"));
}

// ── Memory cache ──────────────────────────────────────────────────────────────

// Returns nullptr if not in memory cache.
static const TilePixels* lookupCache(const TileKey& key) {
    // Caller must hold g_cache_mutex
    auto it = g_cache_map.find(key);
    if (it == g_cache_map.end()) return nullptr;
    // Move to front (most-recently-used)
    g_lru_list.splice(g_lru_list.begin(), g_lru_list, it->second);
    return &it->second->pixels;
}

static void insertCache(TileKey key, TilePixels pixels) {
    // Caller must hold g_cache_mutex
    auto it = g_cache_map.find(key);
    if (it != g_cache_map.end()) return;  // already present

    if ((int)g_lru_list.size() >= kMemCacheMax) {
        // Evict least-recently-used
        TileKey evict = g_lru_list.back().key;
        g_cache_map.erase(evict);
        g_lru_list.pop_back();
    }
    g_lru_list.push_front({key, std::move(pixels)});
    g_cache_map[key] = g_lru_list.begin();
}

// ── Network ──────────────────────────────────────────────────────────────────

// Fetch a URL into a byte buffer (on a worker thread), returns false on error.
// Goes through com.freebsdx.Fetch: inside the Capsicum sandbox Maps can't open
// a socket, and the hosts it may reach are allowlisted for it.
static bool httpGet(const std::string& url, std::string& body) {
    auto r = fbx::xkit::fetchBlocking(url);
    if (!r.ok()) return false;
    body = std::move(r.body);
    return true;
}

// ── Tile fetching ─────────────────────────────────────────────────────────────

// Fetch tile from OSM, decode, insert into memory cache.
// Runs in a background thread; posts the cache insert + g_redraw to the UI thread.
static void fetchTile(TileKey key) {
    // Build OSM URL
    char url[128];
    std::snprintf(url, sizeof(url), kTileUrlFmt, key.z, key.x, key.y);

    std::string body;
    if (!httpGet(url, body) || body.size() < 8) {
        std::lock_guard<std::mutex> lk(g_pending_mutex);
        g_pending.erase(key);
        return;
    }

    auto pixels = decodePngMemory(body);

    // The cache insert (which can evict a tile the frame is drawing) and the
    // redraw run on the UI thread, never alongside the frame.
    auto shared = std::make_shared<TilePixels>(std::move(pixels));
    XApplication::post([key, shared] {
        {
            std::lock_guard<std::mutex> lk(g_cache_mutex);
            if (!shared->empty()) insertCache(key, std::move(*shared));
        }
        {
            std::lock_guard<std::mutex> lk(g_pending_mutex);
            g_pending.erase(key);
        }
        requestRedraw();
    });
}

// Get tile pixels (from memory → network). Returns nullptr if unavailable.
// If fetching needed, spawns background thread and returns nullptr immediately.
static const TilePixels* getTile(const TileKey& key) {
    // 1. Memory cache
    {
        std::lock_guard<std::mutex> lk(g_cache_mutex);
        if (auto* p = lookupCache(key)) return p;
    }

    // 2. Schedule network fetch (once per tile)
    {
        std::lock_guard<std::mutex> lk(g_pending_mutex);
        if (g_pending.count(key)) return nullptr;
        g_pending[key] = true;
    }
    TileKey k = key;
    std::thread([k]() { fetchTile(k); }).detach();
    return nullptr;
}

// ── Composite rendering ───────────────────────────────────────────────────────

// Blit a decoded tile (RGBA 256×256) into the canvas buffer at pixel (px,py).
static void blitTile(std::vector<uint8_t>& canvas, int cw, int ch,
                     const TilePixels& tile, int px, int py) {
    int src_x0 = std::max(0, -px);
    int src_y0 = std::max(0, -py);
    int src_x1 = std::min(kTileSize, cw - px);
    int src_y1 = std::min(kTileSize, ch - py);
    if (src_x1 <= src_x0 || src_y1 <= src_y0) return;

    for (int r = src_y0; r < src_y1; ++r) {
        int dst_y = py + r;
        if (dst_y < 0 || dst_y >= ch) continue;
        std::memcpy(canvas.data() + (dst_y * cw + px + src_x0) * 4,
                    tile.data()  + (r * kTileSize + src_x0) * 4,
                    static_cast<size_t>(src_x1 - src_x0) * 4);
    }
}

// Draw a placeholder dark square for tiles that are still loading.
static void blitPlaceholder(std::vector<uint8_t>& canvas, int cw, int ch,
                             int px, int py) {
    int x0 = std::max(0, px);
    int y0 = std::max(0, py);
    int x1 = std::min(cw, px + kTileSize);
    int y1 = std::min(ch, py + kTileSize);
    // The tile loop includes a row/column just past the edges; the border
    // below used to write row y0 of such an off-canvas tile past the end of
    // the canvas buffer (heap corruption that crashed Maps intermittently).
    if (x0 >= x1 || y0 >= y1) return;
    for (int r = y0; r < y1; ++r) {
        for (int c = x0; c < x1; ++c) {
            uint8_t* p = canvas.data() + (r * cw + c) * 4;
            p[0] = 0x25; p[1] = 0x26; p[2] = 0x27; p[3] = 0xFF;
        }
    }
    // 1-pixel border, on the tile's own top/bottom rows when they're visible
    for (int c = x0; c < x1; ++c) {
        if (py >= 0) {
            uint8_t* t = canvas.data() + (py * cw + c) * 4;
            t[0] = t[1] = t[2] = 0x44; t[3] = 0xFF;
        }
        if (py + kTileSize <= ch) {
            uint8_t* b = canvas.data() + ((y1 - 1) * cw + c) * 4;
            b[0] = b[1] = b[2] = 0x44; b[3] = 0xFF;
        }
    }
}

// Draw a filled circle (anti-aliased edge approximation) at (cx, cy) radius r.
static void drawCircle(std::vector<uint8_t>& canvas, int cw, int ch,
                       int cx, int cy, int r,
                       uint8_t cr, uint8_t cg, uint8_t cb, uint8_t ca = 255) {
    for (int y = cy - r - 1; y <= cy + r + 1; ++y) {
        for (int x = cx - r - 1; x <= cx + r + 1; ++x) {
            if (x < 0 || x >= cw || y < 0 || y >= ch) continue;
            double dist = std::sqrt((x - cx) * (x - cx) + (y - cy) * (y - cy));
            double alpha = std::clamp(static_cast<float>(r + 0.5 - dist), 0.0f, 1.0f);
            if (alpha <= 0.0) continue;
            uint8_t* p = canvas.data() + (y * cw + x) * 4;
            float a = alpha * ca / 255.0f;
            p[0] = static_cast<uint8_t>(p[0] * (1 - a) + cr * a);
            p[1] = static_cast<uint8_t>(p[1] * (1 - a) + cg * a);
            p[2] = static_cast<uint8_t>(p[2] * (1 - a) + cb * a);
            p[3] = 0xFF;
        }
    }
}

// Draw a teardrop-shaped location pin at (px, py) (pointing down).
static void drawPin(std::vector<uint8_t>& canvas, int cw, int ch,
                    int px, int py,
                    uint8_t r = 30, uint8_t g_c = 100, uint8_t b = 220) {
    // Circle body
    drawCircle(canvas, cw, ch, px, py - 10, 9, r, g_c, b);
    // White centre dot
    drawCircle(canvas, cw, ch, px, py - 10, 3, 255, 255, 255);
    // Triangle "tail" pointing down
    for (int dy = 0; dy <= 10; ++dy) {
        int half = static_cast<int>((10 - dy) * 0.5f + 0.5f);
        for (int dx = -half; dx <= half; ++dx) {
            int x = px + dx, y = py - dy;
            if (x < 0 || x >= cw || y < 0 || y >= ch) continue;
            uint8_t* p = canvas.data() + (y * cw + x) * 4;
            p[0] = r; p[1] = g_c; p[2] = b; p[3] = 0xFF;
        }
    }
}

// Draw the full composite map canvas.
static std::vector<uint8_t> renderMap(double lat, double lon, int zoom) {
    std::vector<uint8_t> canvas(g_map_w * g_map_h * 4);
    // Fill with a neutral dark-blue background (ocean colour)
    for (int i = 0; i < g_map_w * g_map_h; ++i) {
        canvas[i * 4 + 0] = 0x17;
        canvas[i * 4 + 1] = 0x2B;
        canvas[i * 4 + 2] = 0x3E;
        canvas[i * 4 + 3] = 0xFF;
    }

    double cx = lon2tx(lon, zoom);
    double cy = lat2ty(lat, zoom);
    double origin_x = g_map_w / 2.0 - cx * kTileSize;
    double origin_y = g_map_h / 2.0 - cy * kTileSize;

    int nTiles = 1 << zoom;
    int tx0 = static_cast<int>(std::floor(-origin_x / kTileSize));
    int ty0 = static_cast<int>(std::floor(-origin_y / kTileSize));
    // Exclusive: tiles tx0 .. tx1-1 cover the canvas. (This was inclusive, which
    // fetched a whole extra row and column of tiles nobody could see.)
    int tx1 = static_cast<int>(std::ceil((g_map_w - origin_x) / kTileSize));
    int ty1 = static_cast<int>(std::ceil((g_map_h - origin_y) / kTileSize));

    // Centre-out, so the part of the map being looked at is fetched first.
    std::vector<std::pair<int, int>> order;
    for (int ty = ty0; ty < ty1; ++ty)
        for (int tx = tx0; tx < tx1; ++tx) order.emplace_back(tx, ty);
    std::sort(order.begin(), order.end(), [&](const auto& a, const auto& b) {
        auto d = [&](const std::pair<int, int>& t) {
            double dx = t.first + 0.5 - cx, dy = t.second + 0.5 - cy;
            return dx * dx + dy * dy;
        };
        return d(a) < d(b);
    });

    for (const auto& [tx, ty] : order) {
        {
            int tx_w = ((tx % nTiles) + nTiles) % nTiles;
            int ty_c = std::max(0, std::min(nTiles - 1, ty));

            int px = static_cast<int>(origin_x + tx * kTileSize);
            int py = static_cast<int>(origin_y + ty * kTileSize);

            TileKey key{zoom, tx_w, ty_c};
            const TilePixels* tile;
            {
                std::lock_guard<std::mutex> lk(g_cache_mutex);
                tile = lookupCache(key);
            }
            if (!tile) {
                // Schedule fetch (getTile also checks disk)
                tile = getTile(key);
            }
            if (tile)
                blitTile(canvas, g_map_w, g_map_h, *tile, px, py);
            else
                blitPlaceholder(canvas, g_map_w, g_map_h, px, py);
        }
    }

    // Draw POI markers
    for (const auto& poi : g_pois) {
        int px, py;
        latlonToPixel(poi.lat, poi.lon, zoom, cx, cy, px, py);
        if (px >= -10 && px < g_map_w + 10 && py >= -10 && py < g_map_h + 10)
            drawPin(canvas, g_map_w, g_map_h, px, py, poi.r, poi.g, poi.b);
    }

    // Draw crosshair at map centre
    int mx = g_map_w / 2, my = g_map_h / 2;
    for (int d = -6; d <= 6; ++d) {
        if (d == 0) continue;
        auto set_pix = [&](int x, int y) {
            if (x < 0 || x >= g_map_w || y < 0 || y >= g_map_h) return;
            uint8_t* p = canvas.data() + (y * g_map_w + x) * 4;
            p[0] = p[1] = p[2] = 255; p[3] = 180;
        };
        set_pix(mx + d, my);
        set_pix(mx, my + d);
    }

    return canvas;
}

// ── Asking where things are ──────────────────────────────────────────────────

// IP geolocation on "My Location": on unless $FREEBSDX_MAPS_IP_GEO is "0" or "false".
static bool ipGeoEnabled() {
    const char* e = std::getenv("FREEBSDX_MAPS_IP_GEO");
    return !e || (std::strcmp(e, "0") != 0 && std::strcmp(e, "false") != 0);
}

// The city ip-api.com named (empty if none).
static std::string ipApiCity(const std::string& json) {
    const std::string k = "\"city\":\"";
    const size_t at = json.find(k);
    if (at == std::string::npos) return {};
    const size_t end = json.find('"', at + k.size());
    return end == std::string::npos || end - at - k.size() > 80 ? std::string{} : json.substr(at + k.size(), end - at - k.size());
}

// Parse ip-api.com/json: {"status":"success",...,"lat":48.85,"lon":2.35,"city":"…"}.
static bool parseIpApi(const std::string& json, double& out_lat, double& out_lon) {
    if (json.find("\"success\"") == std::string::npos) return false;   // status != success
    auto number = [&](const char* key, double& out) {
        const std::string k = std::string("\"") + key + "\":";
        const auto pos = json.find(k);
        if (pos == std::string::npos) return false;
        char* end = nullptr;
        out = std::strtod(json.c_str() + pos + k.size(), &end);
        return end != json.c_str() + pos + k.size() && std::isfinite(out);
    };
    return number("lat", out_lat) && number("lon", out_lon) && std::fabs(out_lat) <= 85 && std::fabs(out_lon) <= 180;
}

// URL-encode a query string (encode everything except unreserved chars).
static std::string urlEncode(const std::string& s) {
    std::string result;
    for (const unsigned char c : s) {
        if (std::isalnum(c) || c == '-' || c == '_' || c == '.' || c == '~') result += static_cast<char>(c);
        else {
            char hex[4];
            std::snprintf(hex, sizeof(hex), "%%%02X", c);
            result += hex;
        }
    }
    return result;
}

// "ko,en": names in the user's language, then in English.
static std::string language() {
    for (const char* v : {"LC_ALL", "LC_MESSAGES", "LANG"})
        if (const char* e = std::getenv(v); e && *e) {
            const std::string two(e, std::min<size_t>(2, std::strlen(e)));
            if (two.size() == 2 && std::islower(static_cast<unsigned char>(two[0])) && std::islower(static_cast<unsigned char>(two[1])) && two != "en") return two + ",en";
            break;
        }
    return "en";
}

// ── The window ───────────────────────────────────────────────────────────────

namespace {

using Widgets = std::vector<std::shared_ptr<Widget>>;
constexpr ThemeRole kText = ThemeRole::Text, kDim = ThemeRole::TextSecondary, kCard = ThemeRole::Surface, kField = ThemeRole::Background,
                    kKey = ThemeRole::SurfaceRaised, kBlue = ThemeRole::AccentFill;
// The map itself, and the scale and credit on it, keep their own colours: imagery, in either theme.
constexpr Color kOnMap{0.1f, 0.1f, 0.12f, 1.0f};
constexpr int    kPanelW = 290;
constexpr size_t kMostKept = 40, kMostPoints = 200;

class Maps {
public:
    std::shared_ptr<Widget> build() {
        map_ = std::make_shared<FlexColumn>(Widgets{});
        map_->setFlexGrow(1.0f);
        map_->setBackgroundColor({0.09f, 0.17f, 0.24f, 1.0f});
        map_->setKeepColors(true);                          // the map is imagery: never theme-adapted
        auto gesture = std::make_shared<GestureDetectorWidget>(map_, [this](float x, float y) { tapped(x, y); }, [this](float dx, float dy) { pan(dx, dy); },
                                                               [this](float s, float dx, float dy) { pinch(s, dx, dy); }, [this](float a, float x, float y) { wheel(a, x, y); });
        gesture->setFlexGrow(1.0f);
        scale_ = label("", textSize(TextRole::Caption), kOnMap, 600);
        auto scale = std::make_shared<FlexRow>(Widgets{scale_});
        auto credit = std::make_shared<FlexRow>(Widgets{label(fbx::xkit::tr("© OpenStreetMap contributors"), textSize(TextRole::Caption), kOnMap)});   // (its licence asks for this)
        for (const auto& b : {scale, credit}) {
            b->setPadding(4);
            b->setBackgroundColor({1.0f, 1.0f, 1.0f, 0.75f});
            b->setKeepColors(true);
        }
        scale->setStackAnchor(StackAnchor::BottomLeft);
        credit->setStackAnchor(StackAnchor::BottomRight);
        auto area = std::make_shared<StackWidget>(Widgets{gesture, scale, credit});
        area->setFlexGrow(1.0f);

        find_ = field(fbx::xkit::tr("Search for a place, or 37.5665, 126.978"), 0);
        find_->setFlexGrow(1.0f);
        find_->setOnSubmit([this](const std::string& q) { XApplication::post([this, q] { search(q); }); });
        zoom_text_ = label(std::to_string(g_zoom), textSize(TextRole::Body), kDim);
        auto in = button("+", [this] { zoomAt(g_zoom + 1, g_map_w / 2.0, g_map_h / 2.0); }), out = button("−", [this] { zoomAt(g_zoom - 1, g_map_w / 2.0, g_map_h / 2.0); });
        in->setAccessibilityLabel(fbx::xkit::tr("Zoom in"));                // (a screen reader can't say "+")
        out->setAccessibilityLabel(fbx::xkit::tr("Zoom out"));
        measure_ = button(fbx::xkit::tr("Measure"), [this] { XApplication::post([this] { measuring(!measuring_); }); });
        auto places = button(fbx::xkit::tr("Places"), [this] { XApplication::post([this] { panel(!panel_on_); AppSettings::save("panel", panel_on_ ? "on" : "off"); }); });
        auto top = std::make_shared<FlexRow>(Widgets{find_, button(fbx::xkit::tr("Search"), [this] { search(find_->text()); }, kBlue), out, zoom_text_, in, button(fbx::xkit::tr("My Location"), [this] { myPlace(); }), measure_, places});
        top->setFixedSize(0, kToolbarH);
        top->setPadding(6);
        top->setGap(6);
        top->setCrossAxisAlignment(CrossAxisAlignment::Center);
        top->setBackgroundColor(ThemeRole::Surface);

        side_ = std::make_shared<FlexColumn>();
        side_->setCrossAxisAlignment(CrossAxisAlignment::Stretch);
        side_->setPadding(12);
        side_->setGap(6);
        side_scroll_ = std::make_shared<ScrollViewWidget>(side_);
        side_scroll_->setFixedSize(kPanelW, 0);
        under_ = std::make_shared<FlexRow>(Widgets{area, side_scroll_});
        under_->setCrossAxisAlignment(CrossAxisAlignment::Stretch);
        under_->setFlexGrow(1.0f);
        area_ = area;
        auto root = std::make_shared<FlexColumn>(Widgets{top, under_});
        root->setCrossAxisAlignment(CrossAxisAlignment::Stretch);
        root->setBackgroundColor(ThemeRole::Background);
        g_redraw = [this] { redraw(); };
        fillSide();
        return root;
    }

    void start(XBusClient& bus, const std::string& query) {
        XApplication::setTitle(fbx::xkit::tr("Maps"));
        int w = 0, h = 0;
        XApplication::windowSize(w, h);
        resized(w > 0 ? w : 800, h > 0 ? h : 600);
        AppSettings::load("view", [this, query](const std::string& v) {
            double lat = 0, lon = 0;
            int z = 0;
            if (!query.empty() || std::sscanf(v.c_str(), "%lf %lf %d", &lat, &lon, &z) != 3 || !(std::fabs(lat) <= 85.06) || !(std::fabs(lon) <= 180) || z < kZoomMin || z > kZoomMax) return;
            g_lat = lat, g_lon = lon, g_zoom = z;
            moved();
        });
        AppSettings::load("panel", [this](const std::string& v) { panel(v != "off"); });
        for (size_t i = 0; i < kMostKept; ++i)
            AppSettings::load("place" + std::to_string(i), [this, i](const std::string& v) {
                if (auto k = places::fromLine(v)) { kept_[i] = std::move(*k); later(); }
            });
        // com.freebsdx.GPS LocationUpdate: two little-endian doubles (lat, lon).
        bus.OnBroadcast([this](const XBusMessage& m) {
            if (std::strcmp(m.service_name_, "com.freebsdx.GPS") != 0 || m.opcode_ != 0x01) return;
            places::Point p;
            std::memcpy(&p.lat, m.payload_, sizeof(p.lat));
            std::memcpy(&p.lon, m.payload_ + 8, sizeof(p.lon));
            here(p);
        });
        if (!query.empty()) { find_->setText(query); search(query); }
    }

    void resized(int w, int h) {
        win_w_ = w;
        if (h <= static_cast<int>(kToolbarH)) return;
        g_map_h = h - static_cast<int>(kToolbarH);
        g_map_w = std::max(80, w - (panel_on_ ? kPanelW : 0));
        redraw();
    }

    // Esc: no more measuring; + and − by the keyboard.
    bool key(const InputMessage& e) {
        if (e.type_ != InputEventType::KeyPress || e.value_b_ == 0) return false;
        if (e.value_a_ == 1 && measuring_) { measuring(false); return true; }
        if (e.value_a_ == 1 && chosen_) { chosen_.reset(); fillSide(); requestRedraw(); return true; }
        if (!(e.modifiers_ & 2u)) return false;
        if (e.value_a_ == 13) zoomAt(g_zoom + 1, g_map_w / 2.0, g_map_h / 2.0);
        else if (e.value_a_ == 12) zoomAt(g_zoom - 1, g_map_w / 2.0, g_map_h / 2.0);
        else return false;
        return true;
    }

private:
    template <class C>   // a ThemeRole, or kOnMap
    static std::shared_ptr<TextWidget> label(const std::string& s, float size, C c, uint32_t weight = 400) {
        auto t = std::make_shared<TextWidget>(s, size);
        t->setColor(c);
        t->setFontWeight(weight);
        return t;
    }
    static std::shared_ptr<ButtonWidget> button(const std::string& s, std::function<void()> f, ThemeRole back = kKey) {
        auto b = std::make_shared<ButtonWidget>(std::make_shared<TextWidget>(s, textSize(TextRole::Body)), std::move(f));
        b->setPadding(8);
        b->setBackgroundColor(back);
        b->setBorderRadius(radius::control);
        return b;
    }
    static std::shared_ptr<TextInputWidget> field(const std::string& hint, float w) {
        auto f = std::make_shared<TextInputWidget>("");
        f->setPlaceholder(hint);
        f->setAccessibilityLabel(hint);
        f->setFontSize(textSize(TextRole::Body));
        f->setFixedSize(w, 34.0f);
        f->setPadding(8);
        f->setCrossAxisAlignment(CrossAxisAlignment::Center);
        f->setBackgroundColor(kField);
        f->setBorderRadius(radius::control);
        return f;
    }
    static std::shared_ptr<FlexRow> row(Widgets in) {
        auto r = std::make_shared<FlexRow>(std::move(in));
        r->setGap(6);
        r->setCrossAxisAlignment(CrossAxisAlignment::Center);
        return r;
    }
    // Cut to what fits the panel.
    static std::string fits(const std::string& s, float size, float room) {
        auto wide = [&](const std::string& t) { return fbx::xrender::FontManager::measureText(t, size * textScale()); };
        if (wide(s) <= room) return s;
        std::string t = s;
        while (!t.empty() && wide(t + "…") > room) {
            while (!t.empty() && (static_cast<unsigned char>(t.back()) & 0xC0) == 0x80) t.pop_back();
            if (!t.empty()) t.pop_back();
        }
        return t + "…";
    }
    // Several things may ask for it at once.
    void later() {
        if (std::exchange(side_soon_, true)) return;
        XApplication::post([this] { side_soon_ = false; fillSide(); requestRedraw(); });
    }

    // ── The map ──────────────────────────────────────────────────────────────

    void redraw() {
        g_pois.clear();
        for (const auto& [i, k] : kept_) g_pois.push_back({k.at.lat, k.at.lon, k.name, 235, 150, 30});
        for (const auto& f : found_) g_pois.push_back({f.at.lat, f.at.lon, f.name, 80, 140, 220});
        if (here_) g_pois.push_back({here_->lat, here_->lon, "", 60, 180, 80});
        if (chosen_) g_pois.push_back({chosen_->at.lat, chosen_->at.lon, chosen_->name, 220, 50, 50});
        const double per_pixel = 156543.03392 * std::cos(g_lat * M_PI / 180) / (1 << g_zoom);
        const auto s = places::scale(per_pixel, 130);
        scale_->setText(s.metres >= 1000 ? std::to_string(static_cast<int>(s.metres / 1000)) + " km" : std::to_string(static_cast<int>(s.metres)) + " m");
        auto pixels = renderMap(g_lat, g_lon, g_zoom);
        drawMeasure(pixels);
        // The scale's line, above its words.
        for (int x = 6; x < 6 + static_cast<int>(s.pixels) && x < g_map_w; ++x)
            for (int y = g_map_h - 30; y < g_map_h - 26; ++y) if (y >= 0) paint(pixels, x, y, y == g_map_h - 30 || y == g_map_h - 27 ? 255 : 20);
        map_->clearChildren();
        map_->addChild(std::make_shared<ImageWidget>(std::move(pixels), g_map_w, g_map_h));
        zoom_text_->setText(std::to_string(g_zoom));
        XApplication::requestFrame();
    }
    static void paint(std::vector<uint8_t>& px, int x, int y, uint8_t grey) {
        uint8_t* p = px.data() + (static_cast<size_t>(y) * static_cast<size_t>(g_map_w) + static_cast<size_t>(x)) * 4;
        p[0] = p[1] = p[2] = grey;
        p[3] = 255;
    }
    void drawMeasure(std::vector<uint8_t>& px) const {
        const double cx = lon2tx(g_lon, g_zoom), cy = lat2ty(g_lat, g_zoom);
        auto at = [&](places::Point p) { int x = 0, y = 0; latlonToPixel(p.lat, p.lon, g_zoom, cx, cy, x, y); return std::pair{x, y}; };
        for (size_t i = 1; i < points_.size(); ++i) {
            auto [x0, y0] = at(points_[i - 1]);
            auto [x1, y1] = at(points_[i]);
            // Only the part in view: a line can be a million pixels long.
            double t0 = 0, t1 = 1;
            const double dx = x1 - x0, dy = y1 - y0;
            bool seen = true;
            for (const auto& [p, q] : {std::pair<double, double>{-dx, x0 + 4.0}, {dx, g_map_w + 4.0 - x0}, {-dy, y0 + 4.0}, {dy, g_map_h + 4.0 - y0}}) {
                if (p == 0) { if (q < 0) seen = false; }
                else if (p < 0) t0 = std::max(t0, q / p);
                else t1 = std::min(t1, q / p);
            }
            if (!seen || t0 > t1) continue;
            const int steps = std::max(1, static_cast<int>(std::hypot(dx, dy) * (t1 - t0)));
            for (int k = 0; k <= steps; ++k) {
                const double t = t0 + (t1 - t0) * k / steps;
                drawCircle(px, g_map_w, g_map_h, static_cast<int>(x0 + dx * t), static_cast<int>(y0 + dy * t), 1, 200, 30, 90);
            }
        }
        for (const auto& p : points_) {
            const auto [x, y] = at(p);
            if (x < -10 || y < -10 || x > g_map_w + 10 || y > g_map_h + 10) continue;
            drawCircle(px, g_map_w, g_map_h, x, y, 6, 255, 255, 255);
            drawCircle(px, g_map_w, g_map_h, x, y, 4, 200, 30, 90);
        }
    }
    void moved() {
        char s[64];
        std::snprintf(s, sizeof(s), "%.6f %.6f %d", g_lat, g_lon, g_zoom);
        AppSettings::save("view", s);
        requestRedraw();
    }
    void pan(float dx, float dy) {
        ++flight_;
        g_lon = wrapLon(g_lon - dx / (kTileSize * static_cast<double>(1 << g_zoom)) * 360.0);
        g_lat = std::clamp(ty2lat(lat2ty(g_lat, g_zoom) - dy / kTileSize, g_zoom), -85.0511, 85.0511);   // the map goes with the hand
        moved();
    }
    // To zoom level `z`, what's at (x, y) on the map staying there.
    void zoomAt(int z, double x, double y) {
        ++flight_;
        z = std::clamp(z, kZoomMin, kZoomMax);
        if (z == g_zoom) return;
        const double dx = (x - g_map_w / 2.0) / kTileSize, dy = (y - g_map_h / 2.0) / kTileSize, by = std::pow(2.0, z - g_zoom);
        const double lon = wrapLon(tx2lon((lon2tx(g_lon, g_zoom) + dx) * by - dx, z));
        g_lat = std::clamp(ty2lat((lat2ty(g_lat, g_zoom) + dy) * by - dy, z), -85.0511, 85.0511);
        g_lon = lon;
        g_zoom = z;
        moved();
    }
    // A wheel's notch is a level. (A touchpad's many small turns come to as much.)
    void wheel(float amount, float x, float y) {
        constexpr float kLevel = 10.0f;
        const auto now = std::chrono::steady_clock::now();
        if (now - turned_at_ > std::chrono::milliseconds(250)) turned_ = amount > 0 ? kLevel : -kLevel;   // a new one
        else turned_ += amount;
        turned_at_ = now;
        if (std::abs(turned_) < kLevel) return;
        zoomAt(g_zoom + (turned_ > 0 ? -1 : 1), x, y);
        turned_ = 0;
    }
    void pinch(float scale, float dx, float dy) {
        if (dx != 0 || dy != 0) pan(dx, dy);
        pinched_ *= scale;
        const int levels = static_cast<int>(std::round(std::log2(pinched_)));
        if (levels == 0) return;
        zoomAt(g_zoom + levels, g_map_w / 2.0, g_map_h / 2.0);
        pinched_ = 1.0f;
    }
    // There: slowly if it's near, at once if not (no need to load what's in between).
    void go(places::Point to, int zoom) {
        const uint64_t mine = ++flight_;
        to.lat = std::clamp(to.lat, -85.0511, 85.0511);
        const double dx = (lon2tx(to.lon, g_zoom) - lon2tx(g_lon, g_zoom)) * kTileSize, dy = (lat2ty(to.lat, g_zoom) - lat2ty(g_lat, g_zoom)) * kTileSize;
        if (zoom != g_zoom || std::fabs(dx) > g_map_w * 1.5 || std::fabs(dy) > g_map_h * 1.5) {
            g_lat = to.lat, g_lon = wrapLon(to.lon), g_zoom = zoom;
            moved();
            return;
        }
        const places::Point from{g_lat, g_lon};
        std::thread([this, mine, from, to] {
            for (int i = 1; i <= 14; ++i) {
                const double t = i / 14.0, ease = t < 0.5 ? 4 * t * t * t : 1 - std::pow(-2 * t + 2, 3) / 2;
                XApplication::post([=, this] {
                    if (flight_ != mine) return;             // (the hand has taken over)
                    g_lat = from.lat + (to.lat - from.lat) * ease;
                    g_lon = wrapLon(from.lon + (to.lon - from.lon) * ease);
                    moved();
                });
                std::this_thread::sleep_for(std::chrono::milliseconds(25));
            }
        }).detach();
    }

    void tapped(float x, float y) {
        const double tx = (x - g_map_w / 2.0) / kTileSize + lon2tx(g_lon, g_zoom), ty = (y - g_map_h / 2.0) / kTileSize + lat2ty(g_lat, g_zoom);
        const places::Point p{std::clamp(ty2lat(ty, g_zoom), -85.0511, 85.0511), wrapLon(tx2lon(tx, g_zoom))};
        if (measuring_) { if (points_.size() < kMostPoints) points_.push_back(p); }
        else {
            // On a pin: that one. Else there.
            chosen_ = places::Found{"", "", p, p, p};
            double best = 14;
            auto near = [&](const std::string& name, const std::string& detail, places::Point at) {
                int px = 0, py = 0;
                latlonToPixel(at.lat, at.lon, g_zoom, lon2tx(g_lon, g_zoom), lat2ty(g_lat, g_zoom), px, py);
                const double d = std::hypot(x - px, y - (py - 10));
                if (d < best) { best = d; chosen_ = places::Found{name, detail, at, at, at}; }
            };
            for (const auto& [i, k] : kept_) near(k.name, "", k.at);
            for (const auto& f : found_) near(f.name, f.detail, f.at);
            if (!panel_on_) panel(true);
        }
        later();
    }

    // ── Searching ────────────────────────────────────────────────────────────

    void note(const std::string& s) { said_ = fbx::xkit::tr(s); later(); }
    void search(const std::string& words) {
        const size_t a = words.find_first_not_of(' ');
        if (a == std::string::npos) return;
        const std::string q = words.substr(a, 200);
        if (!panel_on_) panel(true);
        if (const auto p = places::typed(q)) {
            found_.clear();
            chosen_ = places::Found{"", "", *p, *p, *p};
            note("");
            go(*p, std::max(g_zoom, 14));
            return;
        }
        note(fbx::xkit::tr("Searching…"));
        const uint64_t mine = ++asked_;
        std::thread([this, q, mine] {
            std::string body;
            const bool came = httpGet("https://nominatim.openstreetmap.org/search?q=" + urlEncode(q) + "&format=json&limit=10&accept-language=" + language(), body);
            const auto r = came ? places::read(body) : std::nullopt;
            XApplication::post([this, r, q, mine] {
                if (mine != asked_) return;                   // (something else was looked for since)
                found_ = r.value_or(std::vector<places::Found>{});
                looked_for_ = q;
                chosen_.reset();
                note(!r ? fbx::xkit::tr("The search can't be reached. Is the computer online?") : found_.empty() ? fbx::xkit::trf("Nothing found for “{0}”.", {q}) : "");
                if (!found_.empty()) pick(found_[0]);
            });
        }).detach();
    }
    void pick(const places::Found& f) {
        chosen_ = f;
        const bool point = f.least.lat == f.most.lat && f.least.lon == f.most.lon;
        go(point ? f.at : places::Point{(f.least.lat + f.most.lat) / 2, (f.least.lon + f.most.lon) / 2}, point ? std::max(g_zoom, 16) : places::zoomFor(f, g_map_w, g_map_h, 17));
        later();
    }

    void myPlace() {
        go_here_ = true;
        if (!panel_on_) panel(true);
        if (here_) go(*here_, std::max(g_zoom, 15));
        note(fbx::xkit::tr("Asking where you are…"));
        XApplication::getBus()->Call("com.freebsdx.GPS", 0x02u, {}, [this](const XBusMessage& m) {
            if (m.payload_[0]) { said_.clear(); later(); return; }       // (where, comes as a broadcast)
            if (!ipGeoEnabled()) {
                go_here_ = false;
                note(fbx::xkit::tr("This computer doesn't know where it is. A GPS receiver would tell it."));
                return;
            }
            // Only after this very press: it tells ip-api.com the computer's address on
            // the internet, and gets back roughly where that is.
            note(fbx::xkit::tr("Asking ip-api.com where this internet connection is…"));
            std::thread([this] {
                std::string body;
                places::Point p;
                const bool ok = httpGet(kIpApiUrl, body) && parseIpApi(body, p.lat, p.lon);
                const std::string city = ok ? ipApiCity(body) : std::string{};
                XApplication::post([this, ok, p, city] {
                    if (!ok) {
                        go_here_ = false;
                        note(fbx::xkit::tr("Where you are couldn't be found out."));
                        return;
                    }
                    here(p);
                    note(city.empty() ? fbx::xkit::tr("Roughly here: by this internet connection's address (ip-api.com), which can be a town or two off.")
                                      : fbx::xkit::trf("Roughly here, near {0}: by this internet connection's address (ip-api.com), which can be a town or two off.", {city}));
                });
            }).detach();
        });
    }
    void here(places::Point p) {
        if (!std::isfinite(p.lat) || !std::isfinite(p.lon) || std::fabs(p.lat) > 90 || std::fabs(p.lon) > 180) return;
        here_ = p;
        // The map goes there when asked for, not whenever the receiver says something.
        if (std::exchange(go_here_, false)) { said_.clear(); go(p, std::max(g_zoom, 15)); }
        later();
    }

    void measuring(bool on) {
        measuring_ = on;
        points_.clear();
        measure_->setBackgroundColor(on ? kBlue : kKey);
        if (on && !panel_on_) panel(true);
        later();
    }

    // ── At the right ─────────────────────────────────────────────────────────

    void panel(bool on) {
        if (on == panel_on_) return;
        panel_on_ = on;
        under_->clearChildren();
        under_->addChild(area_);
        if (on) under_->addChild(side_scroll_);
        resized(win_w_, g_map_h + static_cast<int>(kToolbarH));
    }
    std::shared_ptr<Widget> entry(const std::string& name, const std::string& detail, std::function<void()> f, bool on) {
        Widgets in{label(fits(name, textSize(TextRole::Subtitle), kPanelW - 46), textSize(TextRole::Subtitle), kText, 600)};
        if (!detail.empty()) in.push_back(label(fits(detail, textSize(TextRole::Caption), kPanelW - 46), textSize(TextRole::Caption), kDim));
        auto words = std::make_shared<FlexColumn>(std::move(in));
        words->setGap(2);
        auto b = std::make_shared<ButtonWidget>(row({words, std::make_shared<Spacer>(1, 1, true)}), std::move(f));
        b->setAccessibilityLabel(name);
        b->setPadding(8);
        b->setBackgroundColor(on ? ThemeRole::AccentSubtle : kCard);
        b->setBorderRadius(radius::control);
        return b;
    }
    [[nodiscard]] std::optional<size_t> keptAt(places::Point p) const {
        for (const auto& [i, k] : kept_) if (places::metres(k.at, p) < 1) return i;
        return std::nullopt;
    }
    void fillSide() {
        side_->clearChildren();
        if (!said_.empty()) {
            // (a line is as wide as the panel: so in parts)
            std::string rest = said_, part;
            auto put = [&] { if (!part.empty()) side_->addChild(label(part, textSize(TextRole::Body), ThemeRole::Warning)); part.clear(); };
            std::istringstream words(rest);
            for (std::string w; words >> w;) {
                const std::string t = part.empty() ? w : part + " " + w;
                if (fits(t, textSize(TextRole::Body), kPanelW - 26) != t) { put(); part = fits(w, textSize(TextRole::Body), kPanelW - 26); } else part = t;
            }
            put();
        }
        if (measuring_) {
            double total = 0;
            for (size_t i = 1; i < points_.size(); ++i) total += places::metres(points_[i - 1], points_[i]);
            side_->addChild(label(fbx::xkit::tr("Measure"), textSize(TextRole::Body), kDim, 600));
            side_->addChild(label(places::distance(total), textSize(TextRole::Display), kText, 300));
            side_->addChild(label(fbx::xkit::tr(points_.size() < 2 ? "Click the map, point after point." : "In straight lines, not along roads."), textSize(TextRole::Body), kDim));
            side_->addChild(row({button(fbx::xkit::tr("Undo"), [this] { if (!points_.empty()) points_.pop_back(); later(); }), button(fbx::xkit::tr("Start Again"), [this] { points_.clear(); later(); }), button(fbx::xkit::tr("Done"), [this] { XApplication::post([this] { measuring(false); }); }, kBlue)}));
            for (size_t i = 1; i < points_.size(); ++i)
                side_->addChild(label(std::to_string(i) + ".  " + places::distance(places::metres(points_[i - 1], points_[i])), textSize(TextRole::Body), kDim));
            return;
        }
        if (chosen_) {
            const auto c = *chosen_;
            const auto kept = keptAt(c.at);
            side_->addChild(label(fits(kept ? kept_.at(*kept).name : c.name.empty() ? fbx::xkit::tr("This place") : c.name, textSize(TextRole::Title), kPanelW - 26), textSize(TextRole::Title), kText, 600));
            if (!c.detail.empty()) side_->addChild(label(fits(c.detail, textSize(TextRole::Body), kPanelW - 26), textSize(TextRole::Body), kDim));
            side_->addChild(label(places::shown(c.at) + (here_ ? "  ·  " + fbx::xkit::trf("{0} from you", {places::distance(places::metres(*here_, c.at))}) : ""), textSize(TextRole::Body), kDim));
            auto copy = button(fbx::xkit::tr("Copy"), [c] { Clipboard::setString(*XApplication::getBus(), places::shown(c.at)); });
            copy->setAccessibilityLabel(fbx::xkit::tr("Copy where it is"));
            name_ = field(fbx::xkit::tr("Name"), 0);
            name_->setFlexGrow(1.0f);
            name_->setText(kept ? kept_.at(*kept).name : c.name);
            name_->setOnSubmit([this](const std::string&) { XApplication::post([this] { keep(); }); });
            side_->addChild(row({name_, button(fbx::xkit::tr(kept ? "Rename" : "Save"), [this] { XApplication::post([this] { keep(); }); }, kBlue)}));
            auto under = row({copy});
            if (kept) under->addChild(button(fbx::xkit::tr("Remove"), [this, i = *kept] { XApplication::post([this, i] { kept_.erase(i); AppSettings::save("place" + std::to_string(i), ""); later(); }); }));
            side_->addChild(under);
            side_->addChild(std::make_shared<Spacer>(1, 8));
        }
        if (!found_.empty()) {
            auto clear = button(fbx::xkit::tr("Clear"), [this] { found_.clear(); chosen_.reset(); later(); });
            clear->setAccessibilityLabel(fbx::xkit::tr("Clear the search"));
            side_->addChild(row({label(fits(fbx::xkit::trf("Found for “{0}”", {looked_for_}), textSize(TextRole::Body), kPanelW - 90), textSize(TextRole::Body), kDim, 600), std::make_shared<Spacer>(1, 1, true), clear}));
            for (const auto& f : found_) side_->addChild(entry(f.name, f.detail, [this, f] { XApplication::post([this, f] { pick(f); }); }, chosen_ && places::metres(chosen_->at, f.at) < 1));
            side_->addChild(std::make_shared<Spacer>(1, 8));
        }
        side_->addChild(label(fbx::xkit::tr("Saved places"), textSize(TextRole::Body), kDim, 600));
        if (kept_.empty()) side_->addChild(label(fbx::xkit::tr("Click the map or search, then Save."), textSize(TextRole::Body), kDim));
        std::vector<places::Kept> sorted;
        for (const auto& [i, k] : kept_) sorted.push_back(k);
        std::stable_sort(sorted.begin(), sorted.end(), [](const auto& a, const auto& b) { return a.name < b.name; });
        for (const auto& k : sorted)
            side_->addChild(entry(k.name, here_ ? fbx::xkit::trf("{0} from you", {places::distance(places::metres(*here_, k.at))}) : "", [this, k] {
                XApplication::post([this, k] { chosen_ = places::Found{k.name, "", k.at, k.at, k.at}; go(k.at, std::max(g_zoom, 14)); later(); });
            }, false));
        XApplication::requestFrame();
    }
    void keep() {
        if (!chosen_ || !name_) return;
        std::string name = name_->text();
        name.erase(0, std::min(name.size(), name.find_first_not_of(' ')));
        if (name.empty()) { note(fbx::xkit::tr("Give it a name first.")); return; }
        size_t i = 0;
        if (const auto k = keptAt(chosen_->at)) i = *k;
        else while (kept_.contains(i)) ++i;
        if (i >= kMostKept) { note(fbx::xkit::tr("There's no room for more places. Remove one first.")); return; }
        const std::string line = places::line({name, chosen_->at});
        AppSettings::save("place" + std::to_string(i), line);
        kept_[i] = *places::fromLine(line);
        chosen_->at = kept_[i].at;
        note("");
    }

    int win_w_ = 800;
    bool panel_on_ = true, measuring_ = false, go_here_ = false, side_soon_ = false;
    float turned_ = 0, pinched_ = 1;
    std::chrono::steady_clock::time_point turned_at_{};
    uint64_t flight_ = 0, asked_ = 0;
    std::map<size_t, places::Kept> kept_;
    std::vector<places::Found> found_;
    std::optional<places::Found> chosen_;
    std::optional<places::Point> here_;
    std::vector<places::Point> points_;
    std::string said_, looked_for_;
    std::shared_ptr<FlexColumn> map_, side_;
    std::shared_ptr<FlexRow> under_;
    std::shared_ptr<Widget> area_;
    std::shared_ptr<ScrollViewWidget> side_scroll_;
    std::shared_ptr<TextInputWidget> find_, name_;
    std::shared_ptr<TextWidget> zoom_text_, scale_;
    std::shared_ptr<ButtonWidget> measure_;
};

}  // namespace

int main(int argc, char** argv) {
    const std::string query = argc >= 2 ? argv[1] : "";      // "lat, lon" or a place's name
    static Maps app;
    const auto root = app.build();
    XApplication::setOnResize([](int w, int h) { app.resized(w, h); });
    const int rc = XApplication::Run(root, "/tmp/freebsdx.sock", false, false, [&query](XBusClient& bus) {
        XApplication::setOnShortcut([](const InputMessage& e) { return app.key(e); });
        app.start(bus, query);
    });
    // Leave without exit-time teardown: detached tile / search threads may be waiting on a
    // fetch, and running their atexit cleanup under them crashed the app as its window
    // closed. Nothing here needs it.
    std::_Exit(rc);
}
