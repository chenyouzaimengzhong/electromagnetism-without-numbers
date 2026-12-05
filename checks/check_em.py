"""數值檢查（電磁學部分），在 4 維時空中：
1. 定理 C：F = dA 時，任何 3 維平行六面體邊界（封閉曲面）的通量為 0
   （包含純空間型方塊 → 磁高斯定律，含時間方向的方塊 → 法拉第定律）
2. 反例：dF ≠ 0 的 2-形式，封閉曲面通量不為 0，且等於 ∫_V dF（Stokes）
3. 推論 E：J := dG 時，任何 4 維區塊邊界（封閉 3 維超曲面）的電荷流通量為 0（電荷守恆）
形式用「點 + 向量 → 數」的函數表示；外微分用方向導數的中心差分計算。
"""
import itertools
import numpy as np

rng = np.random.default_rng(11)
D = 4
GL_X, GL_W = np.polynomial.legendre.leggauss(10)
GL_X, GL_W = (GL_X + 1) / 2, GL_W / 2


def smooth_coeffs(nterms=6):
    return [(rng.normal(size=D), rng.normal(), rng.uniform(0, 6)) for _ in range(nterms)]


def scalar_field(coeffs):
    return lambda x: sum(a * np.sin(k @ x + ph) for k, a, ph in coeffs)


def random_form(k):
    """隨機光滑 k-形式：每個分量 ω_{i1..ik}(x) 是一組正弦和，取反對稱。"""
    comps = {I: scalar_field(smooth_coeffs()) for I in itertools.combinations(range(D), k)}

    def omega(x, vs):
        V = np.array(vs)  # k × D
        total = 0.0
        for I, f in comps.items():
            total += f(x) * np.linalg.det(V[:, I])
        return total
    return omega


def d(omega, h=1e-4):
    """外微分：dω(v0..vk) = Σ (-1)^i ∂_{vi} ω(v0..^vi..vk)（常向量場）。"""
    def domega(x, vs):
        s = 0.0
        for i, v in enumerate(vs):
            rest = vs[:i] + vs[i + 1:]
            v = np.asarray(v, float)
            s += (-1) ** i * (omega(x + h * v, rest) - omega(x - h * v, rest)) / (2 * h)
        return s
    return domega


def integrate(omega, p, vs):
    """∫ 於平行多面體 P(p; v1..vk) 上的 k-形式。"""
    k = len(vs)
    total = 0.0
    for idx in itertools.product(range(len(GL_X)), repeat=k):
        s = GL_X[list(idx)]
        w = np.prod(GL_W[list(idx)])
        x = p + sum(si * np.asarray(v) for si, v in zip(s, vs))
        total += w * omega(x, vs)
    return total


def boundary_integral(omega, p, vs):
    """∫_{∂P} ω，∂P = Σ_i (-1)^(i+1) [P(p+v_i; 其他) − P(p; 其他)]（i 從 1 起算）。"""
    total = 0.0
    for i, v in enumerate(vs):
        rest = vs[:i] + vs[i + 1:]
        sign = (-1) ** i  # i 從 0 起算 ⇒ (-1)^((i+1)+1)
        total += sign * (integrate(omega, p + np.asarray(v), rest) - integrate(omega, p, rest))
    return total


def random_box(k, kind):
    p = rng.normal(size=D)
    if kind == "空間型":
        vs = [np.concatenate([[0.0], rng.normal(size=3)]) * 0.7 for _ in range(k)]
    elif kind == "含時間方向":
        vs = [np.array([0.6, 0, 0, 0])] + [np.concatenate([[0.0], rng.normal(size=3)]) * 0.7 for _ in range(k - 1)]
    else:
        vs = [rng.normal(size=D) * 0.7 for _ in range(k)]
    return p, vs


# 1-形式勢 A（只用來產生 F，名目理論本身不需要它）
A_comps = [scalar_field(smooth_coeffs()) for _ in range(D)]
A = lambda x, vs: sum(A_comps[m](x) * vs[0][m] for m in range(D))
F_exact = d(A)
F_bad = random_form(2)

print("== 定理 C：F = dA，封閉曲面通量 ==")
for kind in ["空間型", "含時間方向", "一般"]:
    worst = 0.0
    for _ in range(4):
        p, vs = random_box(3, kind)
        worst = max(worst, abs(boundary_integral(F_exact, p, vs)))
    print(f"{kind} 3 維方塊：|∫_∂V F| 最大 = {worst:.2e}")

print("\n== 反例：dF ≠ 0 ==")
for _ in range(3):
    p, vs = random_box(3, "一般")
    lhs = boundary_integral(F_bad, p, vs)
    rhs = integrate(d(F_bad), p, vs)
    print(f"∫_∂V F = {lhs:+.6f}   ∫_V dF = {rhs:+.6f}   差 = {abs(lhs - rhs):.1e}")

print("\n== 推論 E：J = dG ⇒ 封閉 3 維超曲面電荷流通量為 0 ==")
GL_X, GL_W = np.polynomial.legendre.leggauss(8)
GL_X, GL_W = (GL_X + 1) / 2, GL_W / 2
G = random_form(2)
J = d(G)
for _ in range(2):
    p, vs = random_box(4, "一般")
    print(f"|∫_∂W J| = {abs(boundary_integral(J, p, vs)):.2e}   （對照：|∫ 單一面| ≈ "
          f"{abs(integrate(J, p, vs[1:])):.3f}）")
