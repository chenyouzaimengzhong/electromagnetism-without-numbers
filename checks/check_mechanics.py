"""數值檢查（力學部分）：
1. 兩體孤立交互作用：加速度反平行、大小比值恆定（公理 M1、M2）
2. Mach 循環一致性 r(b,c)·r(c,d) = r(b,d)（公理 M3）
3. 推論 B：孤立系統質心世界線是時空中的直線（純「之間」關係的敘述）
4. 反例：違反第三定律的力 → M2 與推論 B 都失敗
力的形式故意用不是平方反比的奇怪力律，顯示結論與力律無關。
"""
import numpy as np
from scipy.integrate import solve_ivp

rng = np.random.default_rng(7)
MASS = {"b": 1.0, "c": 2.7, "d": 0.45}


def pair_force(xi, xj):
    """作用在 i 上、來自 j 的力；奇怪的中心力律，滿足第三定律。"""
    r = xj - xi
    d = np.linalg.norm(r)
    mag = 1.3 / d**3 - 0.2 / d**2 + 0.05 * np.sin(d)
    return mag * r / d


def run(names, x0, v0, T=6.0, bad=False):
    n = len(names)
    m = np.array([MASS[k] for k in names])

    def rhs(t, y):
        x = y[: 3 * n].reshape(n, 3)
        v = y[3 * n :].reshape(n, 3)
        a = np.zeros_like(x)
        for i in range(n):
            for j in range(n):
                if i != j:
                    f = pair_force(x[i], x[j])
                    if bad and i > j:  # 反作用力被扭曲：大小隨距離改變
                        f = f * (1 + 0.5 * np.linalg.norm(x[i] - x[j]))
                    a[i] += f / m[i]
        return np.concatenate([v.ravel(), a.ravel()])

    ts = np.linspace(0, T, 400)
    sol = solve_ivp(rhs, (0, T), np.concatenate([x0.ravel(), v0.ravel()]),
                    t_eval=ts, rtol=1e-11, atol=1e-12)
    X = sol.y[: 3 * n].T.reshape(-1, n, 3)
    A = np.array([rhs(t, y)[3 * n :].reshape(n, 3) for t, y in zip(sol.t, sol.y.T)])
    return sol.t, X, A, m


def two_body_ratio(p, q, bad=False):
    x0 = np.array([[0, 0, 0], [2.0, 0.3, -0.1]])
    v0 = np.array([[0.1, 0.4, 0], [-0.2, 0.1, 0.3]])
    t, X, A, m = run([p, q], x0, v0, bad=bad)
    ap, aq = A[:, 0], A[:, 1]
    cos = np.sum(ap * aq, 1) / (np.linalg.norm(ap, axis=1) * np.linalg.norm(aq, axis=1))
    ratio = np.linalg.norm(aq, axis=1) / np.linalg.norm(ap, axis=1)
    return cos, ratio


def collinearity(t, P):
    """時空中三點 (t,P) 的「不共線程度」：最大的 2×2 子式（0 表示共線）。"""
    worst = 0.0
    for _ in range(300):
        i, j, k = sorted(rng.choice(len(t), 3, replace=False))
        u = np.concatenate([[t[j] - t[i]], P[j] - P[i]])
        w = np.concatenate([[t[k] - t[i]], P[k] - P[i]])
        M = np.outer(u, w) - np.outer(w, u)
        worst = max(worst, np.abs(M).max() / (np.linalg.norm(u) * np.linalg.norm(w)))
    return worst


print("== M1/M2：兩體交互作用 ==")
r = {}
for p, q in [("b", "c"), ("c", "d"), ("b", "d")]:
    cos, ratio = two_body_ratio(p, q)
    r[(p, q)] = ratio.mean()
    print(f"{p}-{q}: cos 夾角最大偏離 -1 = {np.abs(cos + 1).max():.2e}, "
          f"比值 = {ratio.mean():.10f}, 相對變動 = {np.ptp(ratio) / ratio.mean():.2e}")

print("\n== M3：Mach 循環一致性 ==")
lhs = r[("b", "c")] * r[("c", "d")]
print(f"r(b,c)·r(c,d) = {lhs:.12f}, r(b,d) = {r[('b', 'd')]:.12f}, 差 = {abs(lhs - r[('b', 'd')]):.2e}")
# r(p,q) = |a_q|/|a_p| = m_p/m_q，所以以 b 為參考物體：m_x = r(x,b) = 1/r(b,x)
print(f"由比值重建的質量（以 b 為 1）：m_c = {1/r[('b','c')]:.10f}（真值 {MASS['c']/MASS['b']}），"
      f"m_d = {1/r[('b','d')]:.10f}（真值 {MASS['d']/MASS['b']}）")

print("\n== 推論 B：三體系統質心世界線是直線 ==")
x0 = rng.normal(size=(3, 3)) * 1.5
v0 = rng.normal(size=(3, 3)) * 0.3
for bad in (False, True):
    t, X, A, m = run(["b", "c", "d"], x0, v0, bad=bad)
    cm = (X * m[None, :, None]).sum(1) / m.sum()
    single = X[:, 0]
    tag = "違反第三定律的力" if bad else "滿足第三定律的力"
    print(f"[{tag}] 質心不共線度 = {collinearity(t, cm):.2e}；單一物體 b 不共線度 = {collinearity(t, single):.2e}")

print("\n== 反例：違反第三定律時 M2 失敗 ==")
cos, ratio = two_body_ratio("b", "c", bad=True)
print(f"b-c: 比值相對變動 = {np.ptp(ratio) / ratio.mean():.2e}（不再恆定）")
