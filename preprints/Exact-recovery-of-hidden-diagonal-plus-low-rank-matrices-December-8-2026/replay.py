"""Independent exact finite-field replay. Requires NumPy.

No real workload or timing comparison. Fixed validation gate: every entry
must match coordinate probes of the same oracle, using exactly 2*r+1 calls.
"""
import numpy as np

P = 65537
BETA = 3
assert pow(BETA, (P-1)//2, P) == P-1


def mv_product(q, t):
    # Outer products of explicitly binary factors, indexed by binary code.
    out = np.ones(1, dtype=np.int64)
    for k in range(q):
        out = np.r_[out, (pow(t, 1 << k, P) * out) % P]
    return out


def pivot_cols(a):
    a = a.copy()
    n, m = a.shape
    cols, k = [], 0
    for j in range(m):
        nz = np.flatnonzero(a[k:, j])
        if not len(nz):
            continue
        z = k + int(nz[0])
        a[[k, z]] = a[[z, k]]
        a[k] = a[k] * pow(int(a[k, j]), -1, P) % P
        a[k+1:] = (a[k+1:] - a[k+1:, j, None] * a[k]) % P
        cols.append(j)
        k += 1
    return cols


def inverse(a):
    n = a.shape[0]
    z = np.c_[a.copy(), np.eye(n, dtype=np.int64)]
    for j in range(n):
        nz = np.flatnonzero(z[j:, j])
        if not len(nz):
            raise ArithmeticError("singular core")
        k = j + int(nz[0])
        z[[j, k]] = z[[k, j]]
        z[j] = z[j] * pow(int(z[j, j]), -1, P) % P
        factors = z[:, j].copy()
        factors[j] = 0
        z = (z - factors[:, None] * z[j]) % P
    return z[:, n:]


def reconstruct(q, r, seed, query):
    n = 1 << q
    s = mv_product(q, BETA)
    assert len(set(s.tolist())) == n
    x = np.stack([mv_product(q, seed * pow(BETA, j, P) % P)
                  for j in range(2*r+1)], axis=1)
    z = np.stack([query(x[:,j]) for j in range(2*r+1)], axis=1)
    y_all = (z[:,1:] - s[:,None] * z[:,:-1]) % P
    idx = pivot_cols(y_all)
    y, bx = y_all[:,idx], x[:,idx]
    c = bx.T @ y % P
    invc = inverse(c)
    kf = -(y @ invc) % P
    left = x[:,0]
    il = np.array([pow(int(v),-1,P) for v in left], dtype=np.int64)
    modular_inverse = np.r_[0, np.fromiter((pow(i,-1,P) for i in range(1,P)), np.int64)]
    diag = np.empty(n, dtype=np.int64)
    for i in range(0,n,32):
        e = min(i+32,n)
        k = kf[i:e,:] @ y.T % P
        off = k * modular_inverse[(s[None,:] - s[i:e,None]) % P] % P
        diagonal = (z[i:e,0] - off @ left) * il[i:e] % P
        diag[i:e] = diagonal
        off[np.arange(e-i),np.arange(i,e)] = diagonal
        yield (i,e,off)


def fixture(q, r, active, rng, kind):
    n=1 << q
    d=rng.integers(0,P,size=n,dtype=np.int64)
    u=rng.integers(0,P,size=(n,active),dtype=np.int64)
    if kind == "localized":
        u[n//4:] = 0
    if kind == "repeated" and active > 1:
        u[:,-1] = u[:,0]
    signs = np.where(np.arange(active)%2,-1,1)
    calls, basecalls = 0,0

    def bare(x):
        return (d*x + (u*signs) @ (u.T @ x % P)) % P
    def alg(x):
        nonlocal calls
        calls += 1
        return bare(x)
    oracle_cols = []
    for j in range(n):
        x = np.zeros(n,dtype=np.int64)
        x[j] = 1
        oracle_cols.append(bare(x))
        basecalls += 1
    expected = np.stack(oracle_cols,axis=1)
    seed=int(rng.integers(1,P))
    tr=0
    for i,e,rows in reconstruct(q,r,seed,alg):
        assert np.array_equal(rows,expected[i:e]), (q,r,active,kind,seed)
        tr = (tr + rows[np.arange(e-i), np.arange(i,e)].sum()) % P
    assert tr == np.trace(expected)%P
    assert calls == 2*r+1 and basecalls == n
    return calls, basecalls


def bad_seed_control():
    # With N=4, choose a nonzero u annihilating x(1), x(beta), x(beta**2).
    s = mv_product(2, BETA)
    mat = np.stack([mv_product(2,pow(BETA,j,P)) for j in range(3)], axis=0)
    u = np.r_[-(inverse(mat[:,:3]) @ mat[:,3]) % P, 1]
    assert not np.any(mat @ u % P)
    a = u[:,None] * u[None,:] % P
    assert np.any(a)
    assert not np.any(a @ mat.T % P)
    # Deterministic seed 1 cannot distinguish this nonzero rank-one matrix from zero.
    return int(np.trace(a)%P)


if __name__ == "__main__":
    rng = np.random.default_rng(20261208)
    count=0
    for q in range(1,8):
        for r in range(5):
            for kind in ("dense","localized","repeated"):
                fixture(q,r,int(rng.integers(0,min(1<<q,r)+1)),rng,kind)
                count+=1
    print("exact fixtures:", count)
    for q,r,active in [(10,3,3),(12,2,2)]:
        alg,base=fixture(q,r,active,rng,"dense")
        print(f"N={1<<q}, r={r}: {alg} queries, {base} coordinate queries, {(1<<q)**2} entries match")
    print("bad-seed control nonzero trace:", bad_seed_control())
