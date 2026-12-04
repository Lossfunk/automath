# PostgreSQL portability check

The same SQL works without a DISTINCT window implementation. The untouched
[example.sql](../example.sql) ran on PostgreSQL 17.5 (PGlite 0.3.14) and
the PostgreSQL 19.0 development engine packaged in PGlite 0.6.1. Both
rejected the control `COUNT(DISTINCT ...) OVER (... EXCLUDE GROUP)` with
SQLSTATE 0A000. The query rewrite requires no patch or new aggregate.

On the identical 90,188 January 1, 2025 NYC taxi rows, PostgreSQL matched
the independently written native counter elementwise for GROUP and TIES
at both ±15 and ±60 minute widths. The ±15-minute complete-output hashes
also match the stored DuckDB run. At ±60, GROUP runs the untouched example;
the other cases instantiate the same generator. This is a correctness and
compatibility check on embedded WebAssembly builds, **not** a benchmark
against a native PostgreSQL server, stock SQL workarounds, or a proposed patch.

PostgreSQL [Commitfest patch #6667](https://commitfest.postgresql.org/patch/6667/)
is evidence of work on DISTINCT windows, not an endorsement of this rewrite
or evidence that peer exclusion is a common demand.

## Reproduce

Use Node with Blob support, npm, Python with pyarrow, and a C++17 compiler.
Download the January 2025 Yellow Taxi Parquet described in the parent
reproduction archive (SHA-256 9af277e4c0d3f9deb30644da822981e1e7df6af58313170fd3aa8a474485488a).
From this directory:

```sh
unzip -o ../replay.zip queries.py native.cpp timings.json
cp ../example.sql .
python prepare.py /path/to/yellow_tripdata_2025-01.parquet
g++ -std=c++17 -O3 native.cpp -o native
npm install --ignore-scripts
node verify.mjs pg17
node verify.mjs
```

No trip data are included. The fixture projection matches the public-source
filter and key definition in the parent replay. See [17.5 log](check17.log)
and [19.0 development engine log](check19.log).
