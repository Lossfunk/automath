-- DuckDB 2.0.1. Input src(rid,t,k,eligible); RANGE +/-60, EXCLUDE GROUP.
WITH occ AS MATERIALIZED (SELECT DISTINCT t,k FROM src WHERE eligible AND k IS NOT NULL),
    near AS MATERIALIZED (SELECT t,k,
      lag(t) OVER w AS pr,lead(t) OVER w AS nx
      FROM occ WINDOW w AS (PARTITION BY k ORDER BY t)),
    lost AS MATERIALIZED (
      SELECT t,k FROM near WHERE (pr IS NULL OR pr<t-60)
        AND (nx IS NULL OR nx>t+60)
    ),
    delta AS (SELECT t,count(*) AS d FROM lost GROUP BY t),
    
            events AS (
              SELECT DISTINCT t,0 AS d FROM src
              UNION ALL SELECT t-60 AS t,1 AS d FROM near WHERE pr IS NULL OR pr<t-121
              UNION ALL SELECT t+60+1 AS t,-1 AS d FROM near WHERE nx IS NULL OR nx>t+121
            ),
            at_t AS (SELECT t,sum(d) AS d FROM events GROUP BY t),
            base AS (SELECT t,(sum(d) OVER (ORDER BY t ROWS UNBOUNDED PRECEDING))::BIGINT AS c FROM at_t)
            
    SELECT s.rid, (b.c-coalesce(d.d,0))::BIGINT AS c
      FROM src s JOIN base b USING(t) LEFT JOIN delta d USING(t);
