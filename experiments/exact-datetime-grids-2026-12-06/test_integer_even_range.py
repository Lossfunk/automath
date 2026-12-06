"""Regression cases for exact fixed-count datetime grids."""
import pytest
import pandas as pd

@pytest.mark.parametrize(
    "inclusive, positions", [("both", [0, 1, 2]), ("left", [0, 1]),
                              ("right", [1, 2]), ("neither", [1])]
)
def test_year_endpoints(inclusive, positions):
    a = pd.Timestamp("2020-01-01T00:00:00.000000001")
    b = pd.Timestamp("2021-01-01T00:00:00.000000003")
    want = [a.value, (a.value + b.value)//2, b.value]
    assert pd.date_range(a, b, periods=3, unit="ns", inclusive=inclusive).asi8.tolist() == [
        want[i] for i in positions
    ]

@pytest.mark.parametrize("reverse", [False, True])
@pytest.mark.parametrize("full", [False, True])
def test_wide_span(reverse, full):
    if full:
        a, b = pd.Timestamp.min, pd.Timestamp.max
    else:
        a = pd.Timestamp("1700-01-01").as_unit("ns")
        b = pd.Timestamp("2100-01-01").as_unit("ns")
    median = (a.value + b.value)//2
    want = [a.value, median, b.value]
    if reverse:
        a, b = b, a
        want.reverse()
    assert pd.date_range(a, b, periods=3, unit="ns").asi8.tolist() == want

@pytest.mark.parametrize("unit", ["s", "ms", "us", "ns"])
def test_interior_floor(unit):
    a, b = pd.Timestamp(0, unit=unit), pd.Timestamp(30, unit=unit)
    assert pd.date_range(a, b, periods=23, unit=unit).asi8.tolist() == [
        30*i//22 for i in range(23)
    ]

def test_interval_range_retains_edge_events():
    a = pd.Timestamp("2020-01-01T00:00:00.000000001")
    b = pd.Timestamp("2021-01-01T00:00:00.000000003")
    idx = pd.interval_range(a, b, periods=2)
    values = pd.DatetimeIndex([b - pd.Timedelta(2, "ns"), b - pd.Timedelta(1, "ns"), b])
    assert pd.cut(values, idx).codes.tolist() == [1, 1, 1]
