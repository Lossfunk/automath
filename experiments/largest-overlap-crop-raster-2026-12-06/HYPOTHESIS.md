When a polygon boundary does not hit an open raster cell, coverage is either 0 or 1.
Thus for largest individual polygon, burn the cheapest center mask for pure cells and
compute intersections only in raster cells possibly hit by a boundary. Expected payoff
on large, mostly pure pixels; compare tiled rasterio/GEOS hybrid against exactextract's
native scan plus vectorized reduction. Rasterio center only is a correctness control,
not a speed comparator. Winner among tied nonempty features is lowest input row.
Benchmark the 10 m problem first; hold out shifted grids and finer grids. No claim of
production speed before native measurements and all pixel outputs agree.
