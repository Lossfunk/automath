-- Run in DuckDB 2.0.1 with the NYC TLC file in the current directory.
WITH raw AS (
      SELECT date_diff('second', TIMESTAMP '2025-01-01', tpep_pickup_datetime) t,
          (PULocationID*266+DOLocationID)::integer r
      FROM read_parquet('yellow_tripdata_2025-01.parquet')
      WHERE tpep_pickup_datetime >= TIMESTAMP '2025-01-01' AND tpep_pickup_datetime < TIMESTAMP '2025-02-01'
      AND PULocationID BETWEEN 1 AND 265 AND DOLocationID BETWEEN 1 AND 265),
      g AS (FROM range(44641) gr(k)),
      u AS (SELECT DISTINCT (t+59)//60 b,r FROM raw), keys AS (SELECT (t+59)//60 b,r FROM raw), adjacent AS (
            SELECT b, lag(b) OVER wnd p, lead(b) OVER wnd nx FROM keys
            WINDOW wnd AS (PARTITION BY r ORDER BY b)),
         mix AS (
            SELECT b k, 1 a FROM adjacent WHERE p IS NULL OR p+30<b
            UNION ALL
            SELECT b+30 k, -1 a FROM adjacent WHERE nx IS NULL OR b+30<nx),
         totals AS (SELECT k,sum(a) a FROM mix GROUP BY k)
         SELECT g.k,sum(coalesce(totals.a,0)) OVER (ORDER BY g.k ROWS UNBOUNDED PRECEDING)::BIGINT n
         FROM g LEFT JOIN totals USING(k) ORDER BY g.k;
