# Full-matrix recovery timing

December 9, 2026. This is a synthetic exact-arithmetic benchmark, not a deployed workflow or a floating-point accuracy test.

We timed the time to materialize every entry of symmetric 4,096 × 4,096 matrices modulo 65,537. The tested matrix is an independent random diagonal plus the difference of two rank-one matrices. The recovery routines only see black-box replies. Outside the timer, every complete output was checked against the coordinate sweep: all 16,777,216 entries had to match. The fixed seed succeeded on all timed fixtures; the proof gives a randomized guarantee, not a guarantee for this fixed seed on other matrices.

Each cell is a median of nine measurements (three problem seeds, three measured repetitions per seed). The first pass was a warm-up and method order rotated. Timed work includes allocations, probe construction, queries, decoding, and filling the dense result. It excludes fixture generation, compilation, and after-the-fact checking. Single-threaded C++ on an AMD EPYC 9V74 cloud CPU, GCC 14.2.0. The specialized coordinate endpoint produces a column without processing an explicit mostly-zero vector; because the matrix is symmetric, the consumer can store it as a row without transposing.

| Fixture | Added delay per call | Coordinate sweep (4,096 calls) | Five product probes | Adaptive anchors with fallback |
| --- | ---: | ---: | ---: | ---: |
| Dense correction | 0 µs | 114.5 ms | 69.8 ms | **33.8 ms**, 5 calls |
| Correction on last 1,024 coordinates | 0 µs | 54.7 ms | 70.9 ms | **35.3 ms**, 26 calls |
| Correction on last four coordinates | 0 µs | **51.7 ms** | 70.8 ms | 72.1 ms, 37 calls |
| Dense correction | 100 µs | 536.7 ms | 73.2 ms | **35.5 ms**, 5 calls |
| Correction on last 1,024 coordinates | 100 µs | 474.5 ms | 73.7 ms | **40.1 ms**, 26 calls |
| Correction on last four coordinates | 100 µs | 469.1 ms | **73.4 ms** | 77.5 ms, 37 calls |

The simpler anchor comparator looks for a nonsingular 2 × 2 off-diagonal block built from four different anchor columns. Once it has one, the rank-two correction gives every off-diagonal entry not already observed. One all-ones probe then gives the missing diagonal entries by subtraction. A nonadaptive control using the first four columns found a usable block on dense inputs (34.3 ms with no added delay), but detected a singular block and reported no solution on either localized fixture. The adaptive comparator searches columns in a seeded randomized order; after 32 unsuccessful calls it falls back to the five-probe method. This is a concrete strong comparator on these fixtures, not an optimality claim or a guarantee that all other anchor strategies take as many calls. The no-delay numbers in the first chat update used an earlier fixed-anchor harness.

The artificial delay is a 100 µs spin per serialized call for **all** methods, not a measured API or simulator cost. Call count does not imply the same speedup when probes can be batched or coordinate calls are cheaper. In particular, 4,096/5 is a count ratio, not a measured speedup. For matrices with available factors, or available entries, use them directly. Approximate real-valued replies may also lose the information needed for exact reconstruction; see the [precision barrier](../../When-five-matrix-probes-are-not-enough-December-8-2026/).

## Reproduce

```sh
g++ -O3 -march=native -std=c++17 -Wall -Wextra benchmark.cpp -o benchmark
./benchmark > reproduced.csv
```

[Source](benchmark.cpp) · [Raw timed measurements](timings.csv)
