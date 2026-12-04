"""Conservative exact-arithmetic check for full-length statsmodels STL passes."""
import json
import sys

def degree_audit(nobs, config):
    if nobs < 2:
        raise ValueError("nobs must be at least two")
    result = {}
    for name in ("trend", "low_pass"):
        width = min(nobs, config[name])-1
        if not config[name+"_deg"]:
            state = "local constant explicitly requested"
        elif 500*width <= nobs-1:
            state = "linear adjustment excluded by exact-arithmetic cutoff"
        else:
            state = "not decided by width bound"
        result[name] = {"requested_degree": config[name+"_deg"], "width_bound": width,
                        "weighted_sd_bound": width / 2, "stock_sd_threshold": (nobs-1) / 1000,
                        "state": state}
    return result

if __name__ == "__main__":
    document = json.load(sys.stdin)
    print(json.dumps(degree_audit(document["n"], document["config"]), indent=2))
