# Reproduce the exact short-axis benchmarks

Run `bash run.sh 4` in an environment with Python, scikit-image 0.26.0,
NumPy, Pillow, tifffile, and GCC/OpenMP. All public inputs are downloaded
from pinned data URLs and checked with SHA-256. Stock on the large
three-axis issue shape can take several minutes.

The input/output hashes compare common types within each row. The five
modes are the public default, geometric bounds supplied as a custom
kernel, geometric plus finite-contrast bounds supplied as a custom
kernel, independent native in-image scan with geometric bounds, and
the native scan with both bounds. Comparisons retain channel coupling,
not independent channels or an RGB color model. For each mode, the
output hash uses exact array bytes, not approximate floating-point
agreement. Timing excludes importing libraries and loading input but
includes every kernel construction, output, padding (if used), and
image min/max (if used). Peak RSS is the process high-water mark in KiB;
the existing files include the high-water mark before the call too.
