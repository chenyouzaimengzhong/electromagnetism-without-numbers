"""數值檢查（第 10 節：場的動量）
1. 反例：兩個運動電荷（低速，必歐–沙伐場）之間的力不是大小相等、方向相反 → 定理 A 的 M1 失效
2. 定理 M 的核心恆等式：對任何 F = dA（E1 自動成立），令 J 由 E2 定義（∂_μ F^{μν} = −J^ν），
   則麥克斯威應力–能量張量 T 滿足 ∂_μ T^{μν} = −F^ν_α J^α（＝ −勞侖茲力密度）
3. 積分版：4 維方塊邊界上 T 的「動量通量」＝ −方塊內的總勞侖茲力（對每個方向 ν）
4. 反例：若 F 不滿足 E1（dF ≠ 0），恆等式失效
"""
import itertools
import numpy as np

rng = np.random.default_rng(17)
eta = np.diag([-1.0, 1, 1, 1])

# ---------- 1. 運動電荷之間的力 ----------
print("== 1. 兩個運動電荷：力不是大小相等、方向相反 ==")
q1, q2 = 1.0, 1.0
x1, v1 = np.array([0.0, 0, 0]), np.array([0.3, 0, 0])
x2, v2 = np.array([0.0, 1.0, 0]), np.array([0, 0.3, 0])


def fields_of(q, x, v, at):
    r = at - x
    d = np.linalg.norm(r)
    E = q * r / d**3
    B = np.cross(v, E)  # 低速必歐–沙伐（c = 1 的高斯單位）
    return E, B


E, B = fields_of(q1, x1, v1, x2); F_on_2 = q2 * (E + np.cross(v2, B))
E, B = fields_of(q2, x2, v2, x1); F_on_1 = q1 * (E + np.cross(v1, B))
print(f"作用在 1 上的力 = {F_on_1}")
print(f"作用在 2 上的力 = {F_on_2}")
print(f"兩者相加 = {F_on_1 + F_on_2}（不為零 → 第三定律的 M1 失效，差額由場的動量吸收）")

# ---------- 2. 局部恆等式 ----------
K = rng.normal(size=(6, 4)); C = rng.normal(size=(6, 4)); PH = rng.uniform(0, 6, size=(6, 4))


def A(x):
    return np.array([sum(C[t, m] * np.sin(K[t] @ x + PH[t, m]) for t in range(6)) for m in range(4)])


def F_lower(x, h=1e-5):
    dA = np.zeros((4, 4))  # dA[mu, nu] = ∂_mu A_nu
    for mu in range(4):
        e = np.zeros(4); e[mu] = h
        dA[mu] = (A(x + e) - A(x - e)) / (2 * h)
    return dA - dA.T


def F_bad(x):
    M = np.outer(np.sin(x), np.cos(x[::-1])) + np.diag(x) * 0.0
    return M - M.T  # 一般的反對稱場，dF ≠ 0


def T_up(F):
    Fu = eta @ F @ eta          # F^{μν}
    Fmix = eta @ F               # F^μ_ν
    inv = np.einsum('ab,ab->', F, Fu)
    return Fu @ Fmix.T - 0.25 * eta * inv   # T^{μν} = F^{μα} F^ν_α − ¼ η^{μν} F_{αβ}F^{αβ}


def div_and_force(Ffun, x, h=1e-3):
    divT = np.zeros(4); divF = np.zeros(4)
    for mu in range(4):
        e = np.zeros(4); e[mu] = h
        Tp, Tm = T_up(Ffun(x + e)), T_up(Ffun(x - e))
        divT += (Tp[mu] - Tm[mu]) / (2 * h)
        Fp, Fm = eta @ Ffun(x + e) @ eta, eta @ Ffun(x - e) @ eta
        divF += (Fp[mu] - Fm[mu]) / (2 * h)     # ∂_μ F^{μα}
    J = -divF                                     # E2 的定義
    force = (eta @ Ffun(x)) @ J                   # f^ν = F^ν_α J^α
    return divT, force


print("\n== 2. 局部恆等式 ∂_μT^{μν} = −F^ν_α J^α ==")
for name, Ff in [("F = dA（滿足 E1）", F_lower), ("反例 dF ≠ 0", F_bad)]:
    worst, scale = 0.0, 0.0
    for _ in range(20):
        x = rng.normal(size=4)
        divT, f = div_and_force(Ff, x)
        worst = max(worst, np.abs(divT + f).max())
        scale = max(scale, np.abs(f).max())
    print(f"[{name}] |∂T + f| 最大 = {worst:.2e}（力密度的大小約 {scale:.2f}）")

# ---------- 3. 積分版 ----------
print("\n== 3. 積分版：4 維方塊邊界的動量通量 = −方塊內總勞侖茲力 ==")
GL_X, GL_W = np.polynomial.legendre.leggauss(6)
GL_X, GL_W = (GL_X + 1) / 2, GL_W / 2
p0 = rng.normal(size=4) * 0.5
L = np.array([0.6, 0.5, 0.7, 0.4])
flux = np.zeros(4)
for mu in range(4):  # 垂直於 μ 軸的兩個面
    others = [i for i in range(4) if i != mu]
    for side, sgn in ((1, +1), (0, -1)):
        for idx in itertools.product(range(6), repeat=3):
            x = p0.copy(); x[mu] += side * L[mu]
            w = 1.0
            for o, i in zip(others, idx):
                x[o] += GL_X[i] * L[o]; w *= GL_W[i] * L[o]
            flux += sgn * w * T_up(F_lower(x))[mu]
inside = np.zeros(4)
for idx in itertools.product(range(5), repeat=4):
    xs = np.polynomial.legendre.leggauss(5)
    xx, ww = (xs[0] + 1) / 2, xs[1] / 2
    x = p0 + xx[list(idx)] * L
    w = np.prod(ww[list(idx)] * L)
    _, f = div_and_force(F_lower, x)
    inside += w * f
print(f"邊界動量通量 = {np.round(flux, 6)}")
print(f"−內部總力    = {np.round(-inside, 6)}")
print(f"差 = {np.abs(flux + inside).max():.2e}")
