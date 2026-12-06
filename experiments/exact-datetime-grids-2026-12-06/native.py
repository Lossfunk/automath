import warnings
import numpy as np
import pandas as pd
print("pandas",pd.__version__,"numpy",np.__version__)
def ts(t):return pd.Timestamp(t).as_unit("ns")
def run(name, fn):
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        try:
            z=fn()
            print(name, len(z),z.asi8.tolist() if hasattr(z,"asi8") else z, [str(u.message) for u in w])
        except Exception as exc:
            print(name,type(exc).__name__,str(exc),[str(u.message) for u in w])
a=ts("2020-01-01T00:00:00.000000001")
b=ts("2021-01-01T00:00:00.000000003")
print('exact year endpoint',b.value)
for incl in ("both","left","right","neither"):
    run("year "+incl,lambda: pd.date_range(a,b,periods=3,unit="ns",inclusive=incl))
run("small 30",lambda:pd.date_range(ts(0),ts(30),periods=23,unit="ns"))
run("wide dates",lambda:pd.date_range(ts("1700-01-01"),ts("2100-01-01"),periods=3,unit="ns"))
run("actual bounds",lambda:pd.date_range(pd.Timestamp.min,pd.Timestamp.max,periods=3,unit="ns"))
run("wide descending",lambda:pd.date_range(ts("2100-01-01"),ts("1700-01-01"),periods=3,unit="ns"))
run("timedelta compatibility",lambda:pd.timedelta_range(pd.Timedelta(-2,"ns"),pd.Timedelta(1,"ns"),periods=3,unit="ns"))
idx=pd.interval_range(a,b,periods=2)
print("interval second right",idx.right[-1], "events",list(pd.cut(pd.DatetimeIndex([b-pd.Timedelta(2,"ns"),b-pd.Timedelta(1,"ns"),b]),idx).codes))
