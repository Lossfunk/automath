"""Fetch the public pinned source and cells3d asset; never patch an installed wheel."""
from pathlib import Path
import hashlib, os
from urllib.request import urlretrieve

here=Path(__file__).resolve().parent
pinned='9d3d93d2c739288b0fa16c6505c79c5d954ec676'
source=here/'main.pyx'
url=f'https://raw.githubusercontent.com/scikit-image/scikit-image/{pinned}/src/_skimage2/filters/_multiotsu.pyx'
if not source.exists(): urlretrieve(url,source)
assert hashlib.sha256(source.read_bytes()).hexdigest()=='e83bbdc469d19fe317997c5a368302decef54b5f42efebe9bca8aa3b14ec8937'
s=source.read_text()
assert s.count('first_moment[0] = prob[0]')==2
(here/'fixed.pyx').write_text(s.replace('first_moment[0] = prob[0]','first_moment[0] = 0'))

os.environ.setdefault('XDG_CACHE_HOME',str(here/'image-cache'))
import numpy as np
from skimage import data
image=data.cells3d()
assert image.shape==(60,2,256,256) and image.dtype==np.uint16
slice=image[30,1]
assert hashlib.sha256(slice.tobytes()).hexdigest()=='b68231c81ff1aad1fc2564ee9e7d0644bbfea99cd085ec66e8f64e1e910808a0'
np.save(here/'cells3d-channel1-slice30.npy',slice)
