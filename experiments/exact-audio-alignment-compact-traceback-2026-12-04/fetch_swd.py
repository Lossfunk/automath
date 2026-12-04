"""Fetch only four public WAV entries of the published Zenodo ZIP, verify ZIP CRC."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import struct
from urllib.request import Request, urlopen
import zipfile

URL="https://zenodo.org/api/records/3968389/files/Schubert_Winterreise_Dataset_v1-0.zip/content"
SIZE=505714521
def fetch(a,b):
    req=Request(URL+f"?seek={a}",headers={"Range":f"bytes={a}-{b}"})
    with urlopen(req,timeout=90) as f:
        assert f.status==206 and f.headers["Content-Range"]==f"bytes {a}-{b}/{SIZE}"
        data=f.read()
    assert len(data)==b+1-a
    return data

if not Path("swd-sparse.zip").exists() or Path("swd-sparse.zip").stat().st_size!=SIZE:
    tail=fetch(SIZE-65536,SIZE-1)
    i=tail.rindex(b"PK\x05\x06")
    t=struct.unpack_from("<4s4H2IH",tail,i)
    cd=t[6]
    data=fetch(cd,SIZE-1)
    with open("swd-sparse.zip","wb") as f:
        f.seek(cd); f.write(data)
with zipfile.ZipFile("swd-sparse.zip") as z:
    names=[x for x in z.infolist() if re.fullmatch(
        r"01_RawData/audio_wav/Schubert_D911-(01|14)_(HU33|SC06)\.wav",x.filename)]
    assert len(names)==4
    def entry(x):
        a=x.header_offset
        # The local file extra-field length is stored in the fixed header.
        h=fetch(a,a+29)
        nf,ne=struct.unpack_from("<HH",h,26)
        return a,h+fetch(a+30,a+29+nf+ne+x.compress_size)
    with ThreadPoolExecutor(4) as e:
        regions=list(e.map(entry,names))
with open("swd-sparse.zip","r+b") as f:
    for a,data in regions: f.seek(a); f.write(data)
with zipfile.ZipFile("swd-sparse.zip") as z:
    for x in names:
        name=Path(x.filename).name
        Path(name).write_bytes(z.read(x))
        print(name,x.file_size,hex(x.CRC))
