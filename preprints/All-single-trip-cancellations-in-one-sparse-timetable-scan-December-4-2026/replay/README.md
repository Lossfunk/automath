# Native replay

Run `bash run.sh` with Python 3 and GCC 14 or compatible, OpenMP,
curl and standard GNU utilities. Optionally set CPU to an available
core for the timing suite. The source archive URL, file checksum,
date selection, and boarding and transfer policies are fixed.
The raw public GTFS data are not redistributed.

The eight queries per day start at South Station, Harvard, Forest Hills
or Wonderland, at 07:30 or 17:00. Use a two-hour horizon, a 120-second
minimum transfer at a stop except at the origin, GTFS pickup/drop-off
flags, and continuation on the same trip. Normalize each platform to
its GTFS parent station if present. No street walking, explicit station
pathways or guaranteed transfers, spontaneous replanning under unknown
disruption, vehicle capacity or real-time delays. This is a static
counterfactual timetable analysis, not a passenger prediction.

Each timing includes nominal witness generation if a comparator uses
it, profile construction, and output generation after loading the data.
The scheduled route index is prebuilt and excluded from its timing.
Four native controls use only cancellation labels appearing on a
nominal witness for at least one reached stop. All omitted labels are
unchanged by the witness argument. The controls are scalar scans,
32-lane SIMD batches, a priority-queue search with trip-indexed boarding,
and the same SIMD batches emitting the same compressed output as the
proposed method. Comparison is at one core, GCC 14.2, AMD EPYC 9V74,
-O3 -march=native, after loading the schedule. Medians of five rotated
runs. The strongest numerical comparison is per reported alternative,
not against a full routing platform.

The additional full check bypasses witness pruning and explicitly
reruns all 16,623 cancellations on the Tuesday South Station morning
query. Each of its 115,280,505 integer times is compared to the sparse
result; infinity means beyond the selected horizon. 420 random problems
also compare every cancellation using both a chronological and an
independent trip-indexed router, including simultaneous connections and
restricted board/alight events.
