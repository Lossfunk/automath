Public NYC TLC January 2025 trip records: monitor distinct directed pickup/drop-off
zone pairs active in the past 30 minutes, evaluated once a minute and once an hour
at otherwise empty reporting instants too. Hypothesis: map exact event semantics
to grid buckets, dedup repeated (bucket, route) and sum additions/removals of the
disjoint “most recent report” intervals. Compare stock DuckDB COUNT(DISTINCT) on
RANGE frames with null-valued query anchors, plain native bounded-code histogram
scan, and a stronger SQL query computing native RANGE on unique bucket+route rows.
Report all results and compare full read/filter/materialize stages. NYC zone IDs
encode the routes without collisions. Use (end-width,end] and ensure duplicates
and nulls are accounted for. No novelty claim for a sweep-line or last-occurrence.
