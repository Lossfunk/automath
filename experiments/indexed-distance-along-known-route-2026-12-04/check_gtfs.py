"""Pin the archive by the precise ZIP members used, not publication metadata."""
from zipfile import ZipFile
from hashlib import sha256
import json
with ZipFile('MBTA_GTFS.zip') as z:
    for name,want in json.load(open('mbta-inputs.json')).items():
        got=sha256(z.read(name)).hexdigest()
        print(name,got)
        if got!=want:
            raise ValueError(f"{name} differs from the archived benchmark input")
