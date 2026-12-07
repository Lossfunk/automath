/* Deep residual of the 3D nondominated sort. Duplicates are grouped before
   ranking. The largest predecessor rank is propagated on a 2D cross-half
   sweep; no coordinate arithmetic is applied to the input doubles. */
typedef struct {
    double y;
    int z, rank;
} DepthRow;

typedef struct {
    double y;
    int index;
} DepthOrder;

typedef struct {
    DepthRow *a;
    DepthOrder *order;
    int *value, *stamp;
    int zsize, epoch;
} DepthSweep;

static int
depth_cmp_real(const void *lhs, const void *rhs)
{
    double l = *(const double *) lhs, r = *(const double *) rhs;
    return (l > r) - (l < r);
}

static int
depth_cmp_point(const void *lhs, const void *rhs)
{
    const double *l = *(const double * const *) lhs;
    const double *r = *(const double * const *) rhs;
    for (int d = 0; d < 3; ++d) {
        if (l[d] < r[d]) return -1;
        if (l[d] > r[d]) return 1;
    }
    return 0;
}

static int
depth_cmp_y(const void *lhs, const void *rhs)
{
    const DepthOrder *l = lhs, *r = rhs;
    return (l->y > r->y) - (l->y < r->y);
}

static void
depth_add(DepthSweep *s, int z, int rank)
{
    for (; z <= s->zsize; z += z & -z) {
        if (s->stamp[z] != s->epoch || rank > s->value[z]) {
            s->stamp[z] = s->epoch;
            s->value[z] = rank;
        }
    }
}

static int
depth_get(const DepthSweep *s, int z)
{
    int r = 0;
    for (; z > 0; z -= z & -z) {
        if (s->stamp[z] == s->epoch && s->value[z] > r)
            r = s->value[z];
    }
    return r;
}

static void
depth_solve(DepthSweep *s, int lo, int hi)
{
    DepthRow *a = s->a;
    if (hi - lo <= 32) {
        for (int i = lo; i < hi; ++i)
            for (int j = lo; j < i; ++j)
                if (a[j].y <= a[i].y && a[j].z <= a[i].z
                    && a[j].rank >= a[i].rank)
                    a[i].rank = a[j].rank + 1;
        return;
    }
    int mid = lo + (hi - lo) / 2;
    depth_solve(s, lo, mid);
    DepthOrder *o = s->order;
    for (int id = lo; id < hi; ++id)
        o[id] = (DepthOrder) { a[id].y, id };
    qsort(o + lo, (size_t)(mid - lo), sizeof(*o), depth_cmp_y);
    qsort(o + mid, (size_t)(hi - mid), sizeof(*o), depth_cmp_y);
    ++s->epoch;
    for (int j = lo, i = mid; i < hi; ++i) {
        while (j < mid && o[j].y <= o[i].y) {
            DepthRow ord = a[o[j++].index];
            depth_add(s, ord.z, ord.rank);
        }
        DepthRow *row = &a[o[i].index];
        int rank = depth_get(s, row->z) + 1;
        if (rank > row->rank)
            row->rank = rank;
    }
    depth_solve(s, mid, hi);
}

static bool
pareto_rank_3d_deep(int *rank, const double *points,
                    const double **p, size_t size, int offset)
{
    if (size > INT_MAX / 4 || size + (size_t)offset > INT_MAX
        || size > SIZE_MAX / sizeof(DepthOrder) || size > SIZE_MAX / sizeof(DepthRow))
        return false;
    for (size_t i = 0; i < size; ++i)
        for (int d = 0; d < 3; ++d)
            if (!isfinite(p[i][d]))
                return false;
    const int n = (int)size;
    DepthSweep s = {0};
    double *z = malloc(size * sizeof(*z));
    int *groups = malloc(size * sizeof(*groups));
    s.a = malloc(size * sizeof(*s.a));
    s.order = malloc(size * sizeof(*s.order));
    s.value = malloc((size + 1) * sizeof(*s.value));
    s.stamp = calloc(size + 1, sizeof(*s.stamp));
    bool ok = z && groups && s.a && s.order && s.value && s.stamp;
    if (!ok)
        goto finish;
    qsort(p, size, sizeof(*p), depth_cmp_point);
    int m = 0;
    for (int i = 0; i < n; ++i) {
        if (i == 0 || p[i][0] != p[i-1][0] || p[i][1] != p[i-1][1]
            || p[i][2] != p[i-1][2])
            z[m++] = p[i][2];
        groups[i] = m-1;
    }
    qsort(z, (size_t)m, sizeof(*z), depth_cmp_real);
    int nz = 0;
    for (int i = 0; i < m; ++i)
        if (i == 0 || z[i] != z[nz-1])
            z[nz++] = z[i];
    s.zsize = nz;
    s.epoch = 1;
    for (int i = 0; i < n; ++i) {
        if (i && groups[i] == groups[i-1]) continue;
        int lo = 0, hi = nz;
        while (lo < hi) {
            int mid = lo + (hi - lo) / 2;
            if (z[mid] < p[i][2]) lo = mid + 1;
            else hi = mid;
        }
        s.a[groups[i]] = (DepthRow) { p[i][1], lo+1, 1 };
    }
    depth_solve(&s, 0, m);
    for (int i = 0; i < n; ++i)
        rank[row_index_from_ptr(points, p[i], 3)] = offset + s.a[groups[i]].rank - 1;
finish:
    free(z); free(groups); free(s.a); free(s.order);
    free(s.value); free(s.stamp);
    return ok;
}
