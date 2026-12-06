# Pinned current-source replay

GDAL a6d30f65f729e9d3afb53b83db6a156f1c1077cb (3.14.0 development). Use a minimal build with the GTiff driver, bundled TIFF/zlib and PROJ available. Disable optional raster/vector drivers, applications, testing and language bindings if only running the C ABI replay. Do not infer that testing the Rasterio wheel runs the pinned GDAL code: `python replay.py /path/to/libgdal.so` uses the supplied library only for the lines labeled `band` and `dataset`.

Build configuration: GCC 14.2, CMake/Ninja, Debian PROJ 9.6.0 headers and library, with:
```sh
cmake -S src -B build -G Ninja \
  -DGDAL_USE_EXTERNAL_LIBS=OFF -DGDAL_USE_INTERNAL_LIBS=ON \
  -DGDAL_BUILD_OPTIONAL_DRIVERS=OFF -DOGR_BUILD_OPTIONAL_DRIVERS=OFF \
  -DBUILD_APPS=OFF -DBUILD_TESTING=OFF -DBUILD_PYTHON_BINDINGS=OFF \
  -DBUILD_JAVA_BINDINGS=OFF -DBUILD_CSHARP_BINDINGS=OFF -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_C_FLAGS_RELEASE='-O1 -DNDEBUG' -DCMAKE_CXX_FLAGS_RELEASE='-O1 -DNDEBUG'
cmake --build build -j 8
python replay.py "$PWD/build/libgdal.so"
```

Supply `PROJ_INCLUDE_DIR` and `PROJ_LIBRARY_RELEASE` if your headers and library are in nonstandard locations. For the local experiment only, apply `local-guard.diff` to the pinned tree using `patch -p1`, rebuild, and rerun. Compare only the direct paths, not the Rasterio wheel labels, for the source change. Full GDAL CI and native Rasterio integration with the patched build were not run.
