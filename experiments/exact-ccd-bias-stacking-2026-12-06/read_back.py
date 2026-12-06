from astropy.nddata import CCDData
from astropy.wcs import FITSFixedWarning
import numpy as np,sys,warnings
warnings.filterwarnings('ignore',category=FITSFixedWarning)
a,b=map(CCDData.read,sys.argv[1:])
assert a.unit==b.unit and a.shape==b.shape
for name in ('IMAGETYP','EXPTIME','FILTER'):
    assert a.meta.get(name)==b.meta.get(name)
np.testing.assert_array_equal(a.mask,b.mask)
np.testing.assert_allclose(a.data,b.data,rtol=0,atol=5e-10)
np.testing.assert_allclose(a.uncertainty.array,b.uncertainty.array,rtol=0,atol=5e-10)
print('same',a.shape,a.unit,'exposure metadata and 3 science arrays match')
