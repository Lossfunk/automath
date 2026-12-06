"""Exercise the pinned Python generator with Pandas 3.1.2 binary deps."""
import ast
import __future__
from pathlib import Path
import sys
from pandas.core.arrays import datetimes as dt
p=Path(sys.argv[1] if len(sys.argv)>1 else "pinned")/"pandas/core/arrays"
ns={}
ns.update(vars(dt))
exec(compile((p/"_ranges.py").read_text(),"pinned/_ranges.py","exec"),ns)
source=(p/"datetimes.py").read_text()
tree=ast.parse(source)
cls=next(n for n in tree.body if isinstance(n,ast.ClassDef) and n.name=="DatetimeArray")
f=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=="_generate_range")
code=ast.Module(body=[f],type_ignores=[])
exec(compile(code,"pinned/datetimes.py","exec",flags=__future__.annotations.compiler_flag),ns)
dt.DatetimeArray._generate_range=ns["_generate_range"]
import native
