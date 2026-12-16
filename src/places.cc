#include "places.h"

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <map>

namespace places {

namespace {

bool good(Point p) { return std::isfinite(p.lat) && std::isfinite(p.lon) && std::fabs(p.lat) <= 90 && std::fabs(p.lon) <= 180; }

std::optional<double> number(const std::string& s) {
    if (s.empty() || s.size() > 32) return std::nullopt;
    char* end = nullptr;
    const double v = std::strtod(s.c_str(), &end);
    return *end == '\0' && end != s.c_str() && std::isfinite(v) ? std::optional(v) : std::nullopt;
}

// Just enough JSON: an array of objects, of which the plain members and lists of plain
// things are kept, as text.
class Json {
public:
    explicit Json(const std::string& s) : s_(s) {}
    using Object = std::map<std::string, std::vector<std::string>>;

    std::optional<std::vector<Object>> objects() {
        std::vector<Object> out;
        if (!take('[')) return std::nullopt;
        if (take(']')) return out;
        do {
            Object o;
            if (!object(&o, 0)) return std::nullopt;
            out.push_back(std::move(o));
        } while (take(','));
        return take(']') ? std::optional(out) : std::nullopt;
    }

private:
    void skip() { while (at_ < s_.size() && (s_[at_] == ' ' || s_[at_] == '\n' || s_[at_] == '\r' || s_[at_] == '\t')) ++at_; }
    bool take(char c) { skip(); if (at_ >= s_.size() || s_[at_] != c) return false; ++at_; return true; }

    bool object(Object* o, int deep) {
        if (deep > 20 || !take('{')) return false;
        if (take('}')) return true;
        do {
            std::string name;
            std::vector<std::string> v;
            if (!text(name) || !take(':') || !value(v, deep + 1)) return false;
            if (o) (*o)[name] = std::move(v);
        } while (take(','));
        return take('}');
    }
    bool value(std::vector<std::string>& v, int deep) {
        skip();
        if (deep > 20 || at_ >= s_.size()) return false;
        if (s_[at_] == '{') return object(nullptr, deep);
        if (s_[at_] == '[') {
            ++at_;
            if (take(']')) return true;
            do if (!value(v, deep + 1)) return false; while (take(','));
            return take(']');
        }
        std::string t;
        if (s_[at_] == '"') { if (!text(t)) return false; }
        else {
            const size_t from = at_;
            while (at_ < s_.size() && (std::isalnum(static_cast<unsigned char>(s_[at_])) || s_[at_] == '-' || s_[at_] == '+' || s_[at_] == '.')) ++at_;
            if (at_ == from) return false;
            t = s_.substr(from, at_ - from);
        }
        v.push_back(std::move(t));
        return true;
    }
    bool four(unsigned& u) {
        if (at_ + 4 > s_.size()) return false;
        u = 0;
        for (int i = 0; i < 4; ++i) {
            const char c = s_[at_++];
            if (!std::isxdigit(static_cast<unsigned char>(c))) return false;
            u = u * 16 + static_cast<unsigned>(c <= '9' ? c - '0' : (c | 32) - 'a' + 10);
        }
        return true;
    }
    bool text(std::string& out) {
        if (!take('"')) return false;
        while (at_ < s_.size()) {
            const char c = s_[at_++];
            if (c == '"') return true;
            if (c != '\\') { out += static_cast<unsigned char>(c) < 0x20 ? ' ' : c; continue; }
            if (at_ >= s_.size()) return false;
            const char e = s_[at_++];
            if (e != 'u') { out += e == 'n' || e == 't' || e == 'r' || e == 'b' || e == 'f' ? ' ' : e; continue; }
            unsigned u = 0, low = 0;
            if (!four(u)) return false;
            if (u >= 0xD800 && u < 0xDC00 && s_.compare(at_, 2, "\\u") == 0) {
                at_ += 2;
                if (!four(low)) return false;
                u = low >= 0xDC00 && low < 0xE000 ? 0x10000 + ((u - 0xD800) << 10) + (low - 0xDC00) : 0xFFFD;
            }
            if (u < 0x20 || (u >= 0xD800 && u < 0xE000)) u = u < 0x20 ? ' ' : 0xFFFD;
            if (u < 0x80) out += static_cast<char>(u);
            else if (u < 0x800) { out += static_cast<char>(0xC0 | u >> 6); out += static_cast<char>(0x80 | (u & 63)); }
            else if (u < 0x10000) { out += static_cast<char>(0xE0 | u >> 12); out += static_cast<char>(0x80 | (u >> 6 & 63)); out += static_cast<char>(0x80 | (u & 63)); }
            else { out += static_cast<char>(0xF0 | u >> 18); out += static_cast<char>(0x80 | (u >> 12 & 63)); out += static_cast<char>(0x80 | (u >> 6 & 63)); out += static_cast<char>(0x80 | (u & 63)); }
        }
        return false;
    }
    const std::string& s_;
    size_t at_ = 0;
};

}  // namespace

std::optional<std::vector<Found>> read(const std::string& json) {
    const auto all = Json(json).objects();
    if (!all) return std::nullopt;
    std::vector<Found> out;
    for (const auto& o : *all) {
        auto one = [&](const char* k) { const auto it = o.find(k); return it == o.end() || it->second.empty() ? std::string() : it->second[0]; };
        const auto lat = number(one("lat")), lon = number(one("lon"));
        Found f;
        std::string whole = one("display_name");
        if (!lat || !lon || whole.empty() || !good({*lat, *lon})) continue;
        f.at = f.least = f.most = {*lat, *lon};
        const size_t comma = whole.find(", ");
        f.name = whole.substr(0, comma);
        if (comma != std::string::npos) f.detail = whole.substr(comma + 2);
        if (const auto it = o.find("boundingbox"); it != o.end() && it->second.size() == 4) {      // south, north, west, east
            const auto s = number(it->second[0]), n = number(it->second[1]), w = number(it->second[2]), e = number(it->second[3]);
            if (s && n && w && e && good({*s, *w}) && good({*n, *e}) && *s <= *n && *w <= *e) { f.least = {*s, *w}; f.most = {*n, *e}; }
        }
        out.push_back(std::move(f));
    }
    return out;
}

std::string line(const Kept& k) {
    char s[64];
    std::snprintf(s, sizeof(s), "%.6f|%.6f|", k.at.lat, k.at.lon);
    std::string name;
    for (const char c : k.name) name += static_cast<unsigned char>(c) < 0x20 || c == 0x7f ? ' ' : c;
    if (name.size() > 150) {
        size_t n = 150;
        while (n && (static_cast<unsigned char>(name[n]) & 0xC0) == 0x80) --n;
        name.resize(n);
    }
    return s + name;
}

std::optional<Kept> fromLine(const std::string& s) {
    const size_t a = s.find('|'), b = a == std::string::npos ? a : s.find('|', a + 1);
    if (b == std::string::npos || b + 1 >= s.size()) return std::nullopt;
    const auto lat = number(s.substr(0, a)), lon = number(s.substr(a + 1, b - a - 1));
    if (!lat || !lon || !good({*lat, *lon})) return std::nullopt;
    return Kept{s.substr(b + 1), {*lat, *lon}};
}

std::optional<Point> typed(const std::string& s) {
    const size_t sep = s.find_first_of(", ");
    if (sep == std::string::npos) return std::nullopt;
    std::string a = s.substr(0, sep), b = s.substr(sep);
    b.erase(0, std::min(b.size(), b.find_first_not_of(", ")));
    while (!b.empty() && b.back() == ' ') b.pop_back();
    const auto digits = [](const std::string& t) { return !t.empty() && t.find_first_not_of("+-.0123456789") == std::string::npos; };
    if (!digits(a) || !digits(b)) return std::nullopt;
    const auto lat = number(a), lon = number(b);
    return lat && lon && good({*lat, *lon}) ? std::optional(Point{*lat, *lon}) : std::nullopt;
}

std::string shown(Point p) {
    char s[48];
    std::snprintf(s, sizeof(s), "%.5f, %.5f", p.lat, p.lon);
    return s;
}

double metres(Point a, Point b) {
    constexpr double kRound = 6371008.8, kRad = 3.14159265358979323846 / 180;
    const double y = std::sin((b.lat - a.lat) * kRad / 2), x = std::sin((b.lon - a.lon) * kRad / 2);
    return 2 * kRound * std::asin(std::min(1.0, std::sqrt(y * y + std::cos(a.lat * kRad) * std::cos(b.lat * kRad) * x * x)));
}

std::string distance(double m) {
    char s[32];
    if (m < 999.5) std::snprintf(s, sizeof(s), "%.0f m", m);
    else if (m < 99950) std::snprintf(s, sizeof(s), "%.1f km", m / 1000);
    else std::snprintf(s, sizeof(s), "%.0f km", m / 1000);
    return s;
}

Scale scale(double per_pixel, double room) {
    if (!(per_pixel > 0) || !(room > 0)) return {};
    const double most = per_pixel * room, ten = std::pow(10, std::floor(std::log10(most)));
    const double m = (most >= ten * 5 ? 5 : most >= ten * 2 ? 2 : 1) * ten;
    return {m, m / per_pixel};
}

int zoomFor(const Found& f, int w, int h, int most) {
    auto y = [](double lat) { const double r = std::clamp(lat, -85.0, 85.0) * 3.14159265358979323846 / 180; return std::log(std::tan(r) + 1 / std::cos(r)) / 3.14159265358979323846 / 2; };
    const double across = (f.most.lon - f.least.lon) / 360, down = y(f.most.lat) - y(f.least.lat);
    for (int z = most; z > 1; --z) if (across * 256 * (1 << z) <= w * 0.9 && down * 256 * (1 << z) <= h * 0.9) return z;
    return 1;
}

}  // namespace places
