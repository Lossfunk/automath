# Reproduce the exact-background measurements

Requires Python with scikit-image 0.26.0, NumPy, Pillow and tifffile,
plus GCC with C++20 and OpenMP. Run `bash run.sh 4`. Pin it to four
available hardware threads with taskset for close comparison. The
experiment used GCC 14.2 with -O3 -march=native and one group of four
AMD EPYC 9V74 cores. The scripts download source images and check
their SHA-256 digests; no input data are included. Timings exclude
decoding and disk writes but include kernel tables, transforms, tree
construction, thread setup, and output computation. Medians of three
runs. The C++ variants rotate in order; stock scikit-image is run in
a separate batch for the same input and radius.

The C++ driver compares the clipped exact integer scan, a 2D Monge
row method, spatial tree search, and one/four tangent passes plus
the same tree for unresolved pixels. The spatial tree is an important
control: it uses both the minimum intensity in each tile and the
minimum distance to that tile. The final array is checked against stock
scikit-image, not just a checksum. Console SHA-256 values are from a
common unsigned 16-bit layout. See the logs for every tested radius.

The 16-bit full tile is channel 1 at z=30 in the original Allen Institute
cells3d fixture. The 3D test uses channel 1, z=22:38, y=64:160, x=64:160
(zero-based, upper limits excluded). These are index-coordinate balls
as in the stock call, not physical voxel-spacing corrections.
