"""數值檢查（構成關係 E3 與勞侖茲力 E4）
E3：對任何非退化的小平行四邊形 P(u,v)，取它的「Hodge 夥伴」——
    只用正交、同點面積比較、定向就能作出——則
    G 通量(夥伴) : F 通量(P) = +λ（P 類空）或 −λ（P 類時），與點、平面都無關；
    而且把度規乘上共形因子 Ω²(x)，結果不變（只需要因果結構）。
E4：帶電測試粒子的偏離線段（等固有時三點）投影比例 = F 通量比例，比值 κ 沿世界線恆定。
各附反例。
"""
import itertools
import numpy as np
from scipy.integrate import solve_ivp

rng = np.random.default_rng(5)
eta = np.diag([-1.0, 1, 1, 1])
EPS = np.zeros((4,) * 4)
for p in itertools.permutations(range(4)):
    EPS[p] = np.linalg.det(np.eye(4)[list(p)])


def hodge(F, g):
    gi = np.linalg.inv(g)
    return 0.5 * np.sqrt(abs(np.linalg.det(g))) * np.einsum('abcd,cd->ab', EPS, gi @ F @ gi)


def gram(u, v, g):
    return (u @ g @ u) * (v @ g @ v) - (u @ g @ v) ** 2


def partner(u, v, g):
    _, _, Vt = np.linalg.svd(np.vstack([u @ g, v @ g]))
    a, b = Vt[2], Vt[3]
    a = a * np.sqrt(abs(gram(u, v, g)) / abs(gram(a, b, g)))
    if np.linalg.det(np.vstack([u, v, a, b])) < 0:
        b = -b
    return a, b


def field(x):
    """隨點變化的電磁場 F_{μν}(x)（反對稱）。"""
    k = np.array([[0.3, -0.2, 0.5, 0.1], [0.1, 0.4, -0.3, 0.2]])
    base = np.array([[0, 1.0, 0.2, -0.5], [0, 0, 0.7, 0.3], [0, 0, 0, -0.4], [0, 0, 0, 0]])
    M = base * (1 + 0.5 * np.sin(k[0] @ x)) + base.T[::-1, ::-1] * 0.3 * np.cos(k[1] @ x)
    return M - M.T


lam = 0.37
print("== E3：Hodge 夥伴比例 ==")
for label, conf in [("平直度規", lambda x: 1.0), ("共形度規 Ω²(x) = 2 + sin(x₀+x₂)", lambda x: 2 + np.sin(x[0] + x[2]))]:
    rs = {"類空": [], "類時": []}
    bad = []
    for _ in range(200):
        x = rng.normal(size=4) * 3
        g = conf(x) * eta
        F = field(x)
        G = lam * hodge(F, eta)  # 定義 G 時用的是平直度規
        u, v = rng.normal(size=4), rng.normal(size=4)
        a, b = partner(u, v, g)  # 作夥伴時用的是（共形）度規
        rs["類空" if gram(u, v, g) > 0 else "類時"].append((a @ G @ b) / (u @ F @ v))
        Gb = G + 0.05 * np.outer(np.ones(4), rng.normal(size=4)); Gb = Gb - Gb.T
        bad.append(abs((a @ Gb @ b) / (u @ F @ v)) - lam)
    for t, r in rs.items():
        r = np.array(r)
        print(f"[{label}] {t}平面 {len(r):3d} 個：比值 = {r.mean():+.6f}，最大偏差 = {np.abs(r - r.mean()).max():.1e}")
    print(f"[{label}] 反例 G ≠ λ⋆F：| |比值| − λ | 最大 = {max(bad):.2e}")

print("\n== E4：勞侖茲力 ==")
kappa = 0.8


def rhs(tau, y, extra):
    x, u = y[:4], y[4:]
    a = kappa * np.linalg.inv(eta) @ field(x) @ u
    if extra:
        w = np.array([0, 0, 0, 1.0])
        a = a + 0.3 * (w + (w @ eta @ u) / (-(u @ eta @ u)) * u)  # 另一種推力（投影到與 u 正交）
    return np.concatenate([u, a])


u0 = np.array([np.sqrt(1 + 0.25 + 0.09), 0.5, -0.3, 0.0])
for extra in (False, True):
    sol = solve_ivp(rhs, (0, 1.5), np.concatenate([np.zeros(4), u0]), args=(extra,),
                    dense_output=True, rtol=1e-12, atol=1e-13)
    h = 1e-2
    ks, orth = [], []
    for tau in np.linspace(0.2, 1.3, 40):
        xm, x0, xp = (sol.sol(t)[:4] for t in (tau - h, tau, tau + h))
        dev = x0 - 0.5 * (xm + xp)            # 偏離線段 ≈ −½ a h²
        u = sol.sol(tau)[4:]
        F = field(x0)
        n = 0
        while n < 3:
            v = rng.normal(size=4)
            if abs(v @ F @ u) < 0.3 * np.linalg.norm(F) * np.linalg.norm(u) * np.linalg.norm(v):
                continue  # 避開 F(v,u) 幾乎為零的方向，免得比值被放大
            ga = -(2 / h**2) * (dev @ eta @ v)  # g(a, v)
            ks.append(ga / (v @ F @ u))         # g(a,v) : F(v,u)
            n += 1
        orth.append(abs(dev @ eta @ u) / np.linalg.norm(dev))
    ks = np.array(ks)
    tag = "加了別的推力（反例）" if extra else "只有勞侖茲力"
    print(f"[{tag}] g(a,v):F(v,u) 平均 = {ks.mean():+.6f}，相對變動 = {np.ptp(ks)/abs(ks.mean()):.1e}；"
          f"偏離線段與 u 正交度 ≤ {max(orth):.1e}")
print(f"（設定的荷質比 κ = {kappa}）")
