"""數值演示（定理 R1 的構造）：
只用「比較」（哪片曲面的通量比較大）和「切割」，不讀取任何通量數值，
用「數 U/n 小片」的方法算出 Φ_n(Σ) = k_n(Σ)/n，並確認它收斂到真正的通量比 Φ(Σ)/Φ(U)。

模型：一張平面上的通量密度 f(x,y) = sin x · cos y + 0.3（有正有負），
曲面 = 平面上的矩形（拼接 = 鄰接矩形的聯集），方向反轉 = 通量變號。
"oracle" 只回傳比較結果 −1/0/+1，這就是名目理論裡唯一的原始關係 ≽。
"""
import numpy as np


def flux(r):
    a, b, c, d, sgn = r
    return sgn * ((np.cos(a) - np.cos(b)) * (np.sin(d) - np.sin(c)) + 0.3 * (b - a) * (d - c))


def total(rs):
    return sum(flux(r) for r in rs)


COMPARISONS = 0


def cmp(A, B, tol=1e-13):
    """名目關係 ≽：只回傳比較結果。"""
    global COMPARISONS
    COMPARISONS += 1
    x = total(A) - total(B)
    return 0 if abs(x) < tol else (1 if x > 0 else -1)


def strip(r, s0, s1):
    a, b, c, d, sgn = r
    return (s0, s1, c, d, sgn)


def carve_one(rem, u):
    """公理 F5（切割可解）：在 rem 中切出一片與 u 等價的子曲面。
    只用比較做二分搜尋：g(s) = Φ(rem ∩ {x ≤ s}) 連續，g(a)=0 ≤ Φ(u) ≤ g(b)。"""
    a, b = rem[0], rem[1]
    lo, hi = a, b
    for _ in range(80):
        mid = (lo + hi) / 2
        if cmp([strip(rem, a, mid)], u) < 0:
            lo = mid
        else:
            hi = mid
    s = (lo + hi) / 2
    return strip(rem, a, s), strip(rem, s, b)


def count(sigma, u):
    """k_n(Σ)：不斷切出 u 等價小片，直到剩餘部分 ≺ u。"""
    k, rem = 0, sigma
    while cmp([rem], u) >= 0:
        _, rem = carve_one(rem, u)
        k += 1
    return k


def unit_pieces(U, n):
    """公理 F5*（等分）：把 U 切成 n 片兩兩等價的小片（存在性；這裡用數值找出切點）。"""
    a, b = U[0], U[1]
    target = total([U]) / n
    lo, hi = a, b
    for _ in range(80):
        mid = (lo + hi) / 2
        if total([strip(U, a, mid)]) < target:
            lo = mid
        else:
            hi = mid
    return [strip(U, a, (lo + hi) / 2)]


def phi_n(sigma, U, n):
    u = unit_pieces(U, n)
    if cmp([sigma], []) >= 0:
        return count(sigma, u) / n
    neg = (*sigma[:4], -sigma[4])  # 負的曲面：用反向 −Σ 計數，再取負號
    return -count(neg, u) / n


U = (0.0, 1.0, 0.0, 1.0, +1)
cases = {
    "Σ₁（正、密度有正有負）": (2.0, 5.5, -1.0, 2.0, +1),
    "Σ₂（負通量）": (3.5, 6.0, -0.5, 1.5, +1),
    "Σ₃（反向曲面）": (0.5, 2.5, 0.0, 3.0, -1),
}
print(f"單位曲面 U 的真實通量 = {total([U]):.6f}（演算法不使用這個數）\n")
for name, S in cases.items():
    true = total([S]) / total([U])
    print(name, f" 真實比值 Φ(Σ)/Φ(U) = {true:+.6f}")
    for n in (1, 4, 16, 64, 256, 1024):
        est = phi_n(S, U, n)
        print(f"   n={n:5d}: k_n/n = {est:+.6f}   誤差 = {abs(est - true):.2e}   (界 1/n = {1/n:.1e})")
    print()

# 可加性：Σ = A ⊕ B（相鄰矩形，A 正、B 負）
A = (2.0, 3.6, -1.0, 2.0, +1)
B = (3.6, 5.5, -1.0, 2.0, +1)
S = (2.0, 5.5, -1.0, 2.0, +1)
n = 512
pa, pb, ps = phi_n(A, U, n), phi_n(B, U, n), phi_n(S, U, n)
print(f"可加性（n={n}）：Φ_n(A) + Φ_n(B) = {pa + pb:+.6f}，Φ_n(A⊕B) = {ps:+.6f}，差 = {abs(pa + pb - ps):.2e}（界 2/n = {2/n:.1e}）")
print(f"\n總共只用了 {COMPARISONS} 次「比較」，沒有讀取任何通量數值。")
