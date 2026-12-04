# Native replay

Requires a C++20 compiler, Armadillo headers (14.2.3 used), Python with
`rdata` (1.1.0 used), curl and standard GNU utilities. Run `bash run.sh`.
Set `CPU=4` (or an allowed core) for pinning, and optional
`ARMADILLO_INCLUDE` to the non-system header location.

The audited input files and stock source are fetched, not redistributed.
GPL-3-or-later matrixCorr pieces are extracted at build time. The test
adapts the CRAN C++ kernel for standalone Armadillo: it splits out the
unchanged interval solver so every path shares it, maps R's missing
number to NaN, uses an equivalent index-sort expression compatible with
standalone Armadillo, and substitutes the fixed 95% chi-square critical
value. It does not exercise R-level dispatch, missing-value filtering or
parallel matrix assembly. The comparison times complete single-pair
95% intervals after loading the two vectors. The same full-sample estimate
and interval calculation are used on every path.

The sort-once baseline avoids every repeated sort and scans dense ranks
once per deletion. The fast method uses one grouped sweep. The executable
replicates exact integer moment checks against the quadratic baseline and
matches pseudo-values, endpoints and validity against the reranking
kernel. It also tests 2,400 seeded input panels, including ties, constants,
zero variance after a deletion and perfect correlation of both signs.
