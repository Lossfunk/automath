#!/usr/bin/env python3
"""Exact finite-outcome replay; one archived pair per scenario, tasks equally weighted."""
import argparse
import csv
import json
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

def summarize(rows, tau=F(0), delta=F(1, 20)):
    tasks = defaultdict(dict)
    for row in rows:
        t, s = row["task_id"], row["scenario_id"]
        if not t or not s or s in tasks[t]:
            raise ValueError("task/scenario IDs must be nonempty and unique as pairs")
        a, b = int(row["a"]), int(row["b"])
        if a not in (0, 1) or b not in (0, 1):
            raise ValueError("each model outcome must be 0 or 1")
        tasks[t][s] = (a, b)
    if not tasks:
        raise ValueError("empty panel")
    result = []
    for t, table in sorted(tasks.items()):
        pairs = list(table.values())
        n = len(pairs)
        if n < 2:
            raise ValueError(f"task {t} has fewer than two scenarios")
        a = F(sum(a for a, b in pairs), n)
        b = F(sum(b for a, b in pairs), n)
        both = F(sum(a*b for a, b in pairs), n)
        shared = F(sum(a != b for a, b in pairs), n)
        crossed = a*(1-b)+(1-a)*b
        assert crossed - shared == 2*(both-a*b)
        result.append((shared, crossed, a-b))
    n = len(result)
    shared = sum((s for s,c,d in result), F(0))/n
    crossed = sum((c for s,c,d in result), F(0))/n
    return dict(tasks=n, scenarios=sum(len(t) for t in tasks.values()),
                q_shared=shared, q_unshared=crossed,
                q_difference=crossed-shared,
                fraction_over_threshold=F(sum(d>tau for s,c,d in result), n),
                fraction_in_closed_band=F(sum(abs(d-tau)<=delta for s,c,d in result), n),
                tasks_with_positive_gain=sum(c>s for s,c,d in result),
                tasks_with_negative_gain=sum(c<s for s,c,d in result))

def self_test():
    for n in (2, 3):
        for pairs in product(list(product(range(2), repeat=2)), repeat=n):
            rows=[dict(task_id="task", scenario_id=str(i),a=a,b=b)
                  for i,(a,b) in enumerate(pairs)]
            report=summarize(rows)
            aq=F(sum(a!=d for (a,b),(c,d) in product(pairs, repeat=2)), n*n)
            assert report["q_unshared"] == aq
    print("All 80 exact scenario replays matched direct enumeration.")

if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("csv", nargs="?")
    p.add_argument("--tau", type=F, default=F(0))
    p.add_argument("--delta", type=F, default=F(1,20))
    p.add_argument("--self-test", action="store_true")
    a=p.parse_args()
    if a.self_test:
        self_test()
    else:
        if a.delta <= 0 or not a.csv:
            p.error("provide the CSV and a positive delta")
        with open(a.csv, newline="") as f:
            print(json.dumps(summarize(csv.DictReader(f), a.tau, a.delta),
                             default=str, indent=2))
