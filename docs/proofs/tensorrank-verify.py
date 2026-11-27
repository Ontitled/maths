"""Computational sanity checks for TensorRank batch 2. Not proofs."""
import numpy as np

rng = np.random.default_rng(20261127)

print("== 1. Generic matrix rank ==")
for (m, n) in [(1, 5), (3, 3), (4, 7), (6, 2)]:
    A = rng.standard_normal((m, n)) + 1j * rng.standard_normal((m, n))
    r = np.linalg.matrix_rank(A)
    print(f"random {m}x{n}: rank={r}, min={min(m,n)}, match={r == min(m,n)}")
# density sanity: rank-deficient matrix perturbed generically becomes full rank
A = np.outer(rng.standard_normal(5), rng.standard_normal(5))
for eps in [1e-6, 1e-3]:
    B = A + eps * (rng.standard_normal((5, 5)) + 1j * rng.standard_normal((5, 5)))
    print(f"rank-1 5x5 + eps={eps}: rank={np.linalg.matrix_rank(B)}")

print("\n== 2. Max rank 2 x m x n formula m + min(m, floor(n/2)) ==")
known = {(2, 2): 3, (2, 3): 3, (3, 3): 4, (3, 4): 5, (3, 5): 5, (4, 4): 6}
for (m, n), v in sorted(known.items()):
    f = m + min(m, n // 2)
    print(f"2x{m}x{n}: formula={f}, known={v}, match={f == v}")

def cp_als(T, R, iters=2000, restarts=8):
    """Alternating least squares CP decomposition; returns best relative residual."""
    dims = T.shape
    best = np.inf
    for _ in range(restarts):
        facs = [rng.standard_normal((d, R)) + 1j * rng.standard_normal((d, R)) for d in dims]
        for _ in range(iters):
            for mode in range(len(dims)):
                others = [facs[i] for i in range(len(dims)) if i != mode]
                # Khatri-Rao of others (order matches unfolding with mode moved first)
                KR = others[0]
                for o in others[1:]:
                    KR = np.einsum('ir,jr->ijr', KR, o).reshape(-1, R)
                Tm = np.moveaxis(T, mode, 0).reshape(dims[mode], -1)
                # unfolding columns ordered by remaining modes in original order;
                # rebuild KR in that order
                rem = [i for i in range(len(dims)) if i != mode]
                KR = facs[rem[0]]
                for i in rem[1:]:
                    KR = np.einsum('ir,jr->ijr', KR, facs[i]).reshape(-1, R)
                sol, *_ = np.linalg.lstsq(KR.conj().T @ KR + 1e-12 * np.eye(R),
                                          KR.conj().T @ Tm.T, rcond=None)
                facs[mode] = sol.T
        rec = np.einsum('ir,jr,kr->ijk', *facs)
        best = min(best, np.linalg.norm(T - rec) / np.linalg.norm(T))
    return best

# W tensor 2x2x2: rank 3 (max), R=2 must fail, R=3 must succeed
W = np.zeros((2, 2, 2), dtype=complex)
W[1, 0, 0] = W[0, 1, 0] = W[0, 0, 1] = 1.0
print(f"W tensor ALS R=2 residual={cp_als(W, 2):.4f} (expect > 0)")
print(f"W tensor ALS R=3 residual={cp_als(W, 3):.2e} (expect ~0)")

print("\n== 3. n x n x 3 rank <= 2n-1 (ALS sanity, generic tensors) ==")
for n in [2, 3, 4]:
    T = rng.standard_normal((n, n, 3)) + 1j * rng.standard_normal((n, n, 3))
    R = 2 * n - 1
    print(f"n={n}: ALS R={R} residual={cp_als(T, R):.2e}")
