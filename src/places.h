#pragma once

// Places: what a search answers, the ones kept, and how far it is between them.

#include <optional>
#include <string>
#include <vector>

namespace places {

struct Point { double lat = 0, lon = 0; };

struct Found {
    std::string name, detail;               // "Seoul Station", "Jung-gu, Seoul, South Korea"
    Point at;
    Point least, most;                      // what it covers (the same point: not said)
};
// Nominatim's answer. Nullopt: it isn't one; empty: nothing found.
std::optional<std::vector<Found>> read(const std::string& json);

struct Kept { std::string name; Point at; };
std::string line(const Kept& k);                        // "37.56650|126.97800|Home"
std::optional<Kept> fromLine(const std::string& s);

// "37.5665, 126.978" as typed or pasted, instead of a name to look for.
std::optional<Point> typed(const std::string& s);
std::string shown(Point p);

double metres(Point a, Point b);                        // along the earth, straight
std::string distance(double metres);                    // "85 m", "1.2 km", "340 km"
// A round length for the scale, and how many pixels of `metres_per_pixel` it is, at most `room`.
struct Scale { double metres = 0, pixels = 0; };
Scale scale(double metres_per_pixel, double room);
// The closest zoom at which all of it fits a window of w × h.
int zoomFor(const Found& f, int w, int h, int most);

}  // namespace places
