#include "../src/places.h"
#include <gtest/gtest.h>

using namespace places;

namespace {
const std::string kAnswer = R"([{"place_id":1,"licence":"x","lat":"37.5547","lon":"126.9707","class":"railway","display_name":"\uc11c\uc6b8\uc5ed, \uc911\uad6c, \uc11c\uc6b8",
 "boundingbox":["37.5500","37.5600","126.9650","126.9750"],"extratags":{"a":[1,{"b":null}]}},
 {"lat":"48.8566","lon":"2.3522","display_name":"Paris \"old\""}, {"lat":"x","lon":"2","display_name":"not a place"}, {"lat":"99","lon":"2","display_name":"nor this"}])";
}

TEST(Places, Read) {
    const auto r = read(kAnswer);
    ASSERT_TRUE(r);
    ASSERT_EQ(2u, r->size());
    EXPECT_EQ("서울역", (*r)[0].name);
    EXPECT_EQ("중구, 서울", (*r)[0].detail);
    EXPECT_DOUBLE_EQ(37.55, (*r)[0].least.lat);
    EXPECT_DOUBLE_EQ(126.975, (*r)[0].most.lon);
    EXPECT_EQ("Paris \"old\"", (*r)[1].name);
    EXPECT_EQ(0u, read("[]")->size());
    for (const char* s : {"", "{}", "[", "[{", "[{\"a\":}]", "<html>", "[{\"a\":\"\\u12\"}]"}) EXPECT_FALSE(read(s)) << s;
    for (size_t n = 0; n < kAnswer.size(); ++n) EXPECT_FALSE(read(kAnswer.substr(0, n)));
    EXPECT_FALSE(read("[{\"a\":" + std::string(5000, '[')));
}

TEST(Places, Kept) {
    const auto k = fromLine(line({"집 | home", {37.5665, -126.978}}));
    ASSERT_TRUE(k);
    EXPECT_EQ("집 | home", k->name);
    EXPECT_NEAR(-126.978, k->at.lon, 1e-6);
    EXPECT_EQ("0.000000|0.000000|a b", line({"a\nb", {}}));
    EXPECT_LT(line({std::string(1000, 'x'), {-80.123456, -170.123456}}).size(), 215u);
    for (const char* s : {"", "1|2|", "1|2", "x|2|a", "91|2|a", "1|nan|a"}) EXPECT_FALSE(fromLine(s)) << s;
}

TEST(Places, Typed) {
    EXPECT_DOUBLE_EQ(126.978, typed("37.5665, 126.978 ")->lon);
    EXPECT_DOUBLE_EQ(-33.9, typed("-33.9 18.4")->lat);
    for (const char* s : {"Seoul", "5 Main Street", "37.5", "95, 10", "1,2,3", "12, "}) EXPECT_FALSE(typed(s)) << s;
    EXPECT_EQ("37.56650, 126.97800", shown({37.5665, 126.978}));
}

TEST(Places, HowFar) {
    EXPECT_NEAR(325000, metres({37.5665, 126.978}, {35.1796, 129.0756}), 2000);        // Seoul, Busan
    EXPECT_NEAR(111195, metres({0, 179.5}, {0, -179.5}), 10);                          // over the date line
    EXPECT_NEAR(20015000, metres({90, 0}, {-90, 0}), 1000);
    EXPECT_EQ("85 m", distance(85.2));
    EXPECT_EQ("1.0 km", distance(999.7));
    EXPECT_EQ("12.3 km", distance(12345));
    EXPECT_EQ("325 km", distance(325000));
}

TEST(Places, Scale) {
    const auto s = scale(10, 120);
    EXPECT_DOUBLE_EQ(1000, s.metres);
    EXPECT_DOUBLE_EQ(100, s.pixels);
    EXPECT_DOUBLE_EQ(500, scale(5, 120).metres);
    EXPECT_DOUBLE_EQ(200, scale(3, 120).metres);
    EXPECT_DOUBLE_EQ(0, scale(0, 120).metres);
    const auto r = read(kAnswer);
    EXPECT_EQ(15, zoomFor((*r)[0], 800, 600, 18));
    EXPECT_EQ(18, zoomFor((*r)[1], 800, 600, 18));
    EXPECT_EQ(1, zoomFor({"", "", {}, {-80, -180}, {80, 180}}, 400, 300, 18));
}
