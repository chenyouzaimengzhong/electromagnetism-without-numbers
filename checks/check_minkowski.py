"""數值檢查（第 14 節：閔考斯基時空表示定理，仿射版）
 (1) 引理 M2：光錐決定二次形式到一個倍數——
     對大量光錐上的向量，10 個二次單項式組成的矩陣秩為 9（零空間 1 維 = c·Q）
     反例：超橢圓錐 |x|⁴+|y|⁴+|z|⁴ = t⁴ 上的向量，秩為 10（沒有任何二次形式在它上面為零）
 (2) 引理 M1（Braikenridge–Maclaurin / Pascal）：光錐被 3 維平坦切出的曲面，
     再被平面切出的曲線上，任取 6 點，Pascal 三點共線；超橢圓錐的截線則不共線
 (3) 定理 R′ 的唯一性：勞侖茲變換 × 伸縮保持光錐關係；一般線性變換不保持
"""
import itertools
import numpy as np
rng = np.random.default_rng(37)
Q = np.diag([-1.0, 1, 1, 1])

def null_vectors(n, shape="quadric"):
    out = []
    for _ in range(n):
        d = rng.normal(size=3); d /= np.linalg.norm(d) if shape == "quadric" else np.sum(np.abs(d)**4)**0.25
        t = rng.choice([-1, 1]) * rng.uniform(0.5, 2)
        out.append(np.concatenate([[t], t * d]))
    return np.array(out)

def monomials(v):
    return [v[i] * v[j] for i in range(4) for j in range(i, 4)]

print("== (1) 光錐上的向量：二次單項式矩陣的秩 ==")
for shape in ("quadric", "superellipse"):
    M = np.array([monomials(v) for v in null_vectors(200, shape)])
    s = np.linalg.svd(M, compute_uv=False)
    rank = int(np.sum(s > 1e-9 * s[0]))
    print(f"{'光錐（二次錐）' if shape=='quadric' else '反例：超橢圓錐'}：秩 = {rank}/10，最小奇異值 = {s[-1]:.1e}")

print("\n== (2) 截線上的 Pascal 性質 ==")
def line_intersect(p1, p2, p3, p4):
    A = np.array([p2 - p1, p3 - p4]).T
    s = np.linalg.solve(A, p3 - p1)
    return p1 + s[0] * (p2 - p1)

def section_points(shape, k=6):
    # 先用 3 維平坦 t = 1 切光錐，得到單位球面（或超橢圓面）；再用平面 z = 0.3 切
    pts = []
    for th in np.sort(rng.uniform(0, 2 * np.pi, k)):
        c, s = np.cos(th), np.sin(th)
        if shape == "quadric":
            r = np.sqrt(1 - 0.3**2)
        else:
            r = ((1 - 0.3**4) / (abs(c)**4 + abs(s)**4))**0.25
        pts.append(np.array([r * c, r * s]))
    return pts

for shape in ("quadric", "superellipse"):
    worst = 0.0
    for _ in range(200):
        A, B, C, D, E, F = section_points(shape)
        X = line_intersect(A, B, D, E); Y = line_intersect(B, C, E, F); Z = line_intersect(C, D, F, A)
        u, w = Y - X, Z - X
        worst = max(worst, abs(u[0]*w[1] - u[1]*w[0]) / (np.linalg.norm(u)*np.linalg.norm(w) + 1e-300))
    print(f"{'光錐截線（圓）' if shape=='quadric' else '反例：超橢圓截線'}：Pascal 三點不共線度最大 = {worst:.1e}")

print("\n== (3) 保持光錐關係的線性變換 ==")
def boost(beta, axis):
    g = 1 / np.sqrt(1 - beta**2); L = np.eye(4)
    L[0, 0] = L[axis, axis] = g; L[0, axis] = L[axis, 0] = -g * beta
    return L
Lz = 2.3 * boost(0.6, 1) @ boost(-0.4, 3)
G = rng.normal(size=(4, 4))
for name, L in [("勞侖茲推進 × 伸縮 2.3", Lz), ("反例：一般線性變換", G)]:
    vs = null_vectors(1000)
    err = max(abs((L @ v) @ Q @ (L @ v)) / np.linalg.norm(L @ v)**2 for v in vs)
    print(f"{name}：光錐向量的像離開光錐的最大程度 = {err:.1e}")
