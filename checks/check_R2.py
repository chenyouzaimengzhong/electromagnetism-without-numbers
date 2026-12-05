"""數值檢查（第 11 節：定理 R2 的完整證明）
在 ℝ³ 中比較兩種「通量」：
  線性：Φ(Δ) = ∫_Δ F，F 是常數 2-形式（對應向量 b：F(u,v) = b·(u×v)）
  非線性反例：Φ(Δ) = ∫_Δ (n₃)³ dA（奇函數、可加、連續，但不是 2-形式）
檢查：
 (1) 封閉四面體的總通量 / ε²：線性 → 0；反例 → 非零常數（違反 Cauchy 條件 C）
 (2) 第 3 步的關鍵等式  φ(v∧p) + φ(v∧q) = φ(v∧(p+q))：線性成立；反例不成立
 (3) 第 2 步：同一平面內，通量只跟有號面積成正比（兩者都成立——反例也通過第 2 步，
     顯示是第 3 步、也就是條件 C，把反例排除）
"""
import numpy as np

rng = np.random.default_rng(23)
b = rng.normal(size=3)


def phi_lin(u, v):  # 三角形 Δ(u,v) 的通量（常數場，面積 = ½|u×v|）
    return 0.5 * b @ np.cross(u, v)


def phi_cub(u, v):
    w = 0.5 * np.cross(u, v)          # 有號面積向量
    A = np.linalg.norm(w)
    return 0.0 if A == 0 else A * (w[2] / A) ** 3


def closed_tetra(phi, O, V, P, Q):
    # ∂[O,V,P,Q] = [V,P,Q] − [O,P,Q] + [O,V,Q] − [O,V,P]
    return phi(P - V, Q - V) - phi(P - O, Q - O) + phi(V - O, Q - O) - phi(V - O, P - O)


print("== (1) 封閉四面體通量 / ε² ==")
O, V, P, Q = np.zeros(3), *rng.normal(size=(3, 3))
for name, phi in [("線性 2-形式", phi_lin), ("反例 (n₃)³", phi_cub)]:
    vals = [closed_tetra(phi, O, e * V, e * P, e * Q) / e**2 for e in (1, 0.1, 0.01)]
    print(f"{name}: ε = 1, 0.1, 0.01 → {np.round(vals, 6)}")

print("\n== (2) φ(v∧p) + φ(v∧q) 與 φ(v∧(p+q)) ==")
for name, phi in [("線性 2-形式", phi_lin), ("反例 (n₃)³", phi_cub)]:
    worst = 0.0
    for _ in range(100):
        v, p, q = rng.normal(size=(3, 3))
        worst = max(worst, abs(phi(v, p) + phi(v, q) - phi(v, p + q)))
    print(f"{name}: 最大差 = {worst:.2e}")

print("\n== 第 3 步的極限論證：λ[φ(v∧p)+φ(v∧q)] − φ(p∧q) = φ(−p∧q + λ v∧(p+q))，除以 λ 後 λ→∞ ==")
v, p, q = rng.normal(size=(3, 3))
for name, phi in [("線性 2-形式", phi_lin), ("反例 (n₃)³", phi_cub)]:
    lhs = phi(v, p) + phi(v, q)
    for lam in (1, 10, 1000):
        # 四面體 O=0, V=λv, P=p, Q=−q 的封閉通量為零 ⇒ 下式應為 0（只對線性成立）
        c = closed_tetra(phi, np.zeros(3), lam * v, p, -q)
        print(f"{name}: λ={lam:5d} 封閉通量 = {c:+.4f}")
    print(f"{name}: φ(v∧p)+φ(v∧q) = {lhs:+.6f}，φ(v∧(p+q)) = {phi(v, p + q):+.6f}")

print("\n== (3) 同一平面內只看有號面積（第 2 步） ==")
for name, phi in [("線性 2-形式", phi_lin), ("反例 (n₃)³", phi_cub)]:
    e1, e2 = rng.normal(size=(2, 3))
    worst = 0.0
    for _ in range(100):
        M = rng.normal(size=(2, 2))
        u2, v2 = M[0, 0] * e1 + M[0, 1] * e2, M[1, 0] * e1 + M[1, 1] * e2
        ratio_area = np.linalg.det(M)  # 有號面積比
        worst = max(worst, abs(phi(u2, v2) - ratio_area * phi(e1, e2)))
    print(f"{name}: |φ(u′,v′) − (面積比)·φ(u,v)| 最大 = {worst:.2e}")
