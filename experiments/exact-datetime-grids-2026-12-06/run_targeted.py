import pathlib
import pytest
import pandas
from exact import install_local_replay
install_local_replay()
root = pathlib.Path(pandas.__file__).parent
suites = [
    str(root/"tests/indexes/datetimes/test_date_range.py"),
    str(root/"tests/indexes/interval/test_interval_range.py"),
    "test_integer_even_range.py",
]
raise SystemExit(pytest.main(["-q", *suites]))
