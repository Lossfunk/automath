"""Recreate the stock SYNERGY+ 3.0 export for two related train/test pairs."""
import csv
import hashlib
import io
import json
import zipfile
from collections import Counter
from pathlib import Path
from urllib.request import urlopen

# DataverseNL 10.34894/DDCVCV, version 3.0; package 34375b68771fdd32b9f638fbabe21e1b878817cf.
FILES = {
    "Kerschbaumer_2024a": ((670449, "1d09521f9cb519f5863a1042e7c4f170f31027b1"), (670289, "ac670b2922a7ba13678fb4d4707c19a83bfe7c1a")),
    "Kerschbaumer_2024b": ((670173, "e428393b1da171814d99344b6ae8f78b1ad88dc3"), (670120, "8664938014b836d86286a1707eec1580ed464171")),
    "Parodis_2023a": ((670405, "6a88e9f5f17bc126e5c4c20d7c44998dfeb4a6f1"), (670246, "795e4e8b074dcb9b575714422f790c1a8172a9d3")),
    "Parodis_2023b": ((670267, "41c605f1675e3ec29ab9d3fd7ec17caf33f91faa"), (670591, "70a9bcb9f1cd5f488d4c730b587c9060fb7a7497")),
}

def fetch(file, name, ext):
    i, expected_sha1 = file
    p = Path("inputs") / (name + ext)
    if not p.is_file():
        with urlopen(f"https://dataverse.nl/api/access/datafile/{i}?format=original", timeout=90) as r:
            payload = r.read()
        assert hashlib.sha1(payload).hexdigest() == expected_sha1, i
        p.parent.mkdir(exist_ok=True)
        p.write_bytes(payload)
    payload = p.read_bytes()
    assert hashlib.sha1(payload).hexdigest() == expected_sha1, i
    return payload

def clean(s):
    return s.replace("\n", " ").replace("\r", "") if s is not None else s

def export(name):
    a, b = FILES[name]
    labels = {x["openalex_id"].lower(): int(x["label_included"]) for x in csv.DictReader(io.StringIO(fetch(a, name, ".csv").decode("utf8")))}
    out = {}
    with zipfile.ZipFile(io.BytesIO(fetch(b, name, ".zip"))) as z:
        for f in z.namelist():
            if not f.endswith(".json"):
                continue
            for w in json.loads(z.read(f)):
                i = w["id"].lower()
                if i not in labels or not (w.get("open_access") or {}).get("is_oa", False):
                    continue
                idx = w.get("abstract_inverted_index_cleaned") or {}
                abstract = " ".join(word for _, word in sorted(((k, v) for v, pos in idx.items() for k in pos), key=lambda p:p[0]))
                if not abstract or (len(abstract.split()) < 20 and len(abstract) < 100):
                    continue
                assert i not in out
                out[i] = (labels[i], clean(w.get("title")), clean(abstract))
    return out

checks = [
    ("Kerschbaumer_2024", (1949, 29, 1146, 15, 724, 577, 13, 10)),
    ("Parodis_2023", (4125, 52, 1679, 33, 191, 189, 0, 0)),
]
for name, expected in checks:
    a, b = export(name + "a"), export(name + "b")
    shared = a.keys() & b.keys()
    counts = Counter((a[i][0], b[i][0]) for i in shared)
    same = sum(a[i][1:] == b[i][1:] for i in shared)
    positive_conflicts_exact = sum(a[i][0]==0 and b[i][0]==1 and a[i][1:]==b[i][1:] for i in shared)
    summary = (len(a), sum(x[0] for x in a.values()), len(b), sum(x[0] for x in b.values()),len(shared),same,counts[0,1],positive_conflicts_exact)
    assert summary == expected, (name, summary, expected)
    print(name, summary, dict(sorted(counts.items())))
