from pathlib import Path
from zipfile import ZipFile
from collections import Counter
import csv, io
import rdata

fire = rdata.read_rda("fire.RData")["fire"]
full = rdata.read_rda("danishmulti.rda")["danishmulti"]
paired = full[(full.Building > 0) & (full.Contents > 0)]
assert Counter(zip(fire.building, fire.contents)) == Counter(zip(paired.Building, paired.Contents))
for df, names, f, n in [
    (fire, ["building", "contents"], "fire.txt", 1502),
    (full, ["Building", "Contents"], "full.txt", 2167),
]:
    assert len(df) == n
    df[names].to_csv(f,index=False,header=False,sep=" ",float_format="%.17g")
with ZipFile("winequality.zip") as z, z.open("winequality-white.csv") as f:
    xs = list(csv.DictReader(io.TextIOWrapper(f), delimiter=";"))
    assert len(xs) == 4898
    Path("white.txt").write_text("".join(f"{x['alcohol']} {x['quality']}\n" for x in xs))
