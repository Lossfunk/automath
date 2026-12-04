"""Three scheduled stops on a 0 -> 1 -> 0 out-and-back shape."""
import ctypes as C
lib = C.CDLL('./audit.so')
ptr = C.POINTER(C.c_double)
lib.place.argtypes = [ptr, ptr, C.c_long, ptr, ptr, C.c_long, ptr, C.c_int]
lib.place.restype = C.c_int
lat = (C.c_double * 3)(0, 0, 0)
lon = (C.c_double * 3)(0, .01, 0)
runs = []
for mode in range(4):
    out = (C.c_double * 3)()
    status = lib.place(lat, lon, 3, lat, lon, 3, out, mode)
    runs.append((status, tuple(out)))
    print(mode, status, list(out))
half = runs[0][1][1]
assert half > 0
assert runs[0][1] == runs[1][1] == runs[3][1] == (0, half, 2 * half)
assert runs[2][1] == (0, half, 0)
assert runs[1][0] != -1
