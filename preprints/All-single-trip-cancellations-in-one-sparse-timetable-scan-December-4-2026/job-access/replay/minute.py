from pathlib import Path
p=Path("walk.txt").read_text().splitlines()
h=p[0].split();h[-1]="60"
p[0]=" ".join(h);p[1]=" ".join(str(7*3600+i*60) for i in range(60))
Path("walk-minute.txt").write_text("\n".join(p)+"\n")
