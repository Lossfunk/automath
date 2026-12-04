"""Fetch the public recordings and hand-annotated measure files; verify ZIP CRCs."""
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

import sys
import os
import binascii
import zlib
from time import sleep
if not Path("swd-sparse.zip").exists():
    tail=fetch(SIZE-65536,SIZE-1)
    i=tail.rindex(b"PK\x05\x06")
    t=struct.unpack_from("<4s4H2IH",tail,i)
    cd=t[6]
    with open("swd-sparse.zip","wb") as f:
        f.seek(cd); f.write(fetch(cd,SIZE-1))
kset=set(sys.argv[1:] or (f"{k:02}" for k in range(1,25)))
with zipfile.ZipFile("swd-sparse.zip") as z:
    def entry(x):
        name=Path(x.filename).name
        if Path(name).exists():
            have=Path(name).read_bytes()
            if len(have)==x.file_size and binascii.crc32(have)==x.CRC: return
        a=x.header_offset
        h=fetch(a,a+29)
        nf,ne=struct.unpack_from("<HH",h,26)
        payload=fetch(a+30,a+29+nf+ne+x.compress_size)
        # For the two releases here these records use stored or raw deflate.
        if x.compress_type==8:
            data=zlib.decompress(payload[nf+ne:],-15)
        elif x.compress_type==0: data=payload[nf+ne:]
        else: raise ValueError(x)
        assert binascii.crc32(data)==x.CRC and len(data)==x.file_size
        tmp=Path(f"{name}.{os.getpid()}.part")
        tmp.write_bytes(data)
        tmp.replace(name)
        print(x.filename,x.file_size,hex(x.CRC),flush=True)
    names=[x for x in z.infolist() if x.filename.startswith(("01_RawData/audio_wav/","02_Annotations/ann_audio_measure/")) and (m:=re.fullmatch(
        r".*?/Schubert_D911-(\d\d)_(HU33|SC06)\.(wav|csv)",x.filename))
        and m[1] in kset and (m[3]=="wav" or "/ann_audio_measure/" in x.filename)]
    assert len(names)==4*len(kset),(len(names),kset)
    names.append(z.getinfo("02_Annotations/ann_audio_globalkey.csv"))
    def retry(x):
        for tries in range(4):
            try: return entry(x)
            except (OSError,TimeoutError):
                if tries==3: raise
                sleep(2**tries)
    with ThreadPoolExecutor(6) as e: list(e.map(retry,names))
