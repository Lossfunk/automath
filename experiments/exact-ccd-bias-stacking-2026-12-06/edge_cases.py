import tempfile
from pathlib import Path
import numpy as np
from astropy.io import fits
from astropy.nddata import CCDData
from bench import stack
from finish_fits import write_exact
from verify import oracle

rng=np.random.default_rng(301)
checks=0
with tempfile.TemporaryDirectory() as d:
 root=Path(d)
 for n in (2,5,6,16,512):
    a=rng.integers(0,65536,size=(n,4,7),dtype=np.uint16)
    a[:,0,0]=65535
    a[:,0,1]=np.arange(n,dtype=np.uint16)%2*65535
    a[:,0,2]=0
    a[-1,0,2]=65535  # exact 2-sigma tie when n=5
    a[:,0,3]=65300
    a[-1,0,3]=65301
    files=[]
    for i,v in enumerate(a):
        p=root/f'{i:03d}.fits'
        fits.PrimaryHDU(v).writeto(p,overwrite=True)
        files.append(p)
    for k in (0,1,2,3,8):
        out=stack(files,'exact',3,k,50000000)
        assert not out[2].any()
        for y,x in np.ndindex(a.shape[1:]):
            r=oracle(a[:,y,x].tolist(),k)
            np.testing.assert_allclose([out[0][y,x],out[1][y,x]],r[:2],rtol=0,atol=1e-12)
            checks+=1
        if n==5 and k==2:
            assert out[0][0,2]==13107
    if n==6:
        target=root/'out.fit'
        write_exact(files,target,3,2)
        reread=CCDData.read(target)
        expected=stack(files,'exact',3,2,50000000)
        np.testing.assert_array_equal(reread.data,expected[0])
        np.testing.assert_array_equal(reread.uncertainty.array,expected[1])
        np.testing.assert_array_equal(reread.mask,expected[2])
 print('Synthetic exact oracle matched',checks,'pixel cases, including 512 frames, 16-bit extremes, 2-sigma ties, partial bands, FITS reread')
