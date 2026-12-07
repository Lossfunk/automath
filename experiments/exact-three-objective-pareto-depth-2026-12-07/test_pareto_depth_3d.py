import moocore
import numpy as np

def test_pareto_rank_many_3d_fronts_with_duplicates():
    """Deep residual, inclusive coordinate ties, both orientations, shuffled rows."""
    column = np.repeat(np.arange(800), 2)
    points = np.c_[column, column // 3, column // 7].astype(np.float64)
    order = np.random.default_rng(6093).permutation(len(points))
    points = points[order]
    np.testing.assert_array_equal(moocore.pareto_rank(points), column[order])
    np.testing.assert_array_equal(moocore.pareto_rank(points, maximise=True), 799 - column[order])
