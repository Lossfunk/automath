# Reproduce the matched accessibility sidecar

Requires GCC 14 or compatible with C++20 and OpenMP, Python with
NumPy, SciPy, osmium and pyshp, curl and standard GNU utilities.
Download about 400 MB of public data with `bash fetch.sh`, then run
`bash run.sh`. Inputs are verified by SHA-256; they are not
redistributed here. The main experiment uses one pinned EPYC
9V74 core; set CPU to any available core for pinning. CPU caches
and preprocessing not included in reported scenario timings
are shared between the methods.

The road graph is clipped to the stated bounding box from the
dated Massachusetts OSM extract by Geofabrik. OpenStreetMap
data © OpenStreetMap contributors, ODbL. Public pedestrian ways
use common OSM access and oneway:foot tags; no elevation, waiting
at crossings, or wheelchair-specific treatment. Snap stops and
official Census block internal points to the nearest included
graph vertex (200 m cap) and add a straight-line snap cost.
Walking on graph arcs is modeled at 1.33 m/s, rounded up per
arc to integer seconds. There are 15-minute walk limits on the
access and egress legs and a direct walking alternative within
the full 45-minute budget. Walking transfers between distinct
stops after boarding are not allowed in this model. Scheduled
same-stop transfers use a two-minute allowance; platforms are
grouped at their GTFS parent station. No capacity, updated RT
delays or rearranged departures. This is not an R5 or Conveyal
replication.

The algorithm builds the exact loss set of each block separately
per departure, counts lost successes, and only then applies job
weights from Census LODES8.5 2024 WAC file C000 total jobs.
The comparison holds routing, walking and aggregation fixed
and changes only how the cancellation states are evaluated:
32-lane exact native batches with compact output versus the
sparse scan. Scalar reruns check targeted and pseudorandom
cancellations without that aggregation shortcut.

The scheduled queries sample one departure every five minutes
from 07:00 to 07:55. The denser control uses every minute from
07:00 to 07:59 with the same walking data. Each destination
must be reachable in strictly less than 45 minutes on at
least half of the chosen departures. Lost jobs means positions
that no longer meet this modeled rule; it is not a loss of
employment. The relevant scheduled stops, block weights,
and routing assumptions are identical for both methods.
