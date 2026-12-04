from pathlib import Path
from setuptools import setup
from Cython.Build import cythonize
import numpy as np
src=Path("source.pyx").read_text()
needle="if sqrt(c) > .001 * rng:"
assert src.count(needle)==1
fields="    cdef public long full_means, full_lines\n    cdef public bint local_guard\n"
src=src.replace("    cdef object endog",fields+"    cdef object endog")
src=src.replace(needle,"""if sqrt(c) > .001 * ((nright - nleft) if self.local_guard and n == self.nobs else rng):
                if n == self.nobs:
                    self.full_lines += 1""")
at="        ys = 0.0\n"
assert src.count(at)==1
src=src.replace(at,"            elif n == self.nobs:\n                self.full_means += 1\n"+at)
point="    cdef void _ess"
src=src.replace(point,"""    def probe(self, double[::1] y, int span):
        cdef double[::1] w = np.zeros(y.shape[0])
        return self._est(y, y.shape[0], span, 1, 1, 1, span, w, False, w)

"""+point)
Path("diagnostic.pyx").write_text(src)
setup(ext_modules=cythonize("diagnostic.pyx"),include_dirs=[np.get_include()])
