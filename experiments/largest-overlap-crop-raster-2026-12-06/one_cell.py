"""Small, dependency-light version of a center sample missing the largest polygon."""
import numpy as np
from shapely.geometry import box,mapping
from rasterio.features import rasterize
from rasterio.transform import from_origin
from exactextract import exact_extract
from exactextract.feature import JSONFeatureSource
from exactextract.raster import NumPyRasterSource

geoms=[box(0,0,4.4,10),box(4.4,0,5.4,10),box(5.4,0,10,10)]
features=[{'type':'Feature','properties':{'ordinal':k},'geometry':mapping(g)}
          for k,g in enumerate(geoms,1)]
out = exact_extract(NumPyRasterSource(np.ones((1,1),np.uint8),0,0,10,10),
                    JSONFeatureSource(features),['cell_id','coverage'],include_cols=['ordinal'])
fractions={v['properties']['ordinal']:float(v['properties']['coverage'][0]) for v in out}
center = rasterize([(g,i) for i,g in enumerate(geoms,1)],out_shape=(1,1),
                    transform=from_origin(0,10,10,10))[0,0]
winner = max(fractions,key=fractions.get)
assert center==2 and winner==3
assert np.allclose([fractions[k] for k in (1,2,3)],[.44,.10,.46],rtol=0,atol=3e-8)
print('center:',center,'largest:',winner,'fractions:',fractions)
