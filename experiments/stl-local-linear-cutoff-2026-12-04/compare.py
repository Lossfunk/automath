import json
import numpy as np
import sys

base = np.load(sys.argv[1])
paths = sys.argv[2:]
results = {}
for path in paths:
    alt = np.load(path)
    components = {}
    for name in ("trend", "seasonal"):
        left, right = base[name], alt[name]
        d = np.abs(left-right)
        interior = d[10*1440:-10*1440]
        i = int(d.argmax())
        components[name] = dict(
            bitwise=bool(np.array_equal(left.view(np.uint64),right.view(np.uint64))),
            mean_abs=float(d.mean()), p99_abs=float(np.quantile(d,.99)),
            count_over_0_01_kw=int(np.count_nonzero(d > .01)),
            count_over_0_1_kw=int(np.count_nonzero(d > .1)),
            max_abs=float(d[i]), max_index=i, stock_at_max=float(left[i]),
            other_at_max=float(right[i]), first_abs=float(d[0]), last_abs=float(d[-1]),
            interior_max_abs=float(interior.max()))
    results[path] = components
print(json.dumps(results, indent=2))
