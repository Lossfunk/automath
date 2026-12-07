#include "nondominated.h"

void f_rank(int *out, const double *data, size_t n, int d)
{
    pareto_rank(out, data, n, d);
}
