"""Load a small stock-source correction without editing installed sklearn."""
from pathlib import Path
import hashlib, importlib.util, sys
from sklearn.metrics import pairwise

HERE=Path(__file__).resolve().parent
release=Path(pairwise.__file__).read_text()
pat='''        if (X is Y or Y is None) and PAIRWISE_DISTANCE_FUNCTIONS.get(
            metric, None
        ) is euclidean_distances:
            # zeroing diagonal, taking care of aliases of "euclidean",
            # i.e. "l2"'''
repl='''        if (X is Y or Y is None) and PAIRWISE_DISTANCE_FUNCTIONS.get(
            metric, None
        ) in (euclidean_distances, cosine_distances):
            # Restore the self-distance diagonal on unary comparisons.
            # A chunk is not X itself, so the metric cannot infer this.'''
assert release.count(pat)==1
new=release.replace(pat,repl)

def build():
    d=HERE/'test-source';d.mkdir(exist_ok=True)
    (d/'pairwise.stock.py').write_text(release)
    f=d/'pairwise.py';f.write_text(new)
    return f

def load():
    name='sklearn.metrics._local_pairwise_fix'
    spec=importlib.util.spec_from_file_location(name,build())
    module=importlib.util.module_from_spec(spec);sys.modules[name]=module
    spec.loader.exec_module(module)
    return module

if __name__=='__main__':
    build()
    print('pairwise source sha256',hashlib.sha256(release.encode()).hexdigest())
