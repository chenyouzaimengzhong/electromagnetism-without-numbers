"""數值檢查（第 15 節）
(A⁺) 質量可加性：b、c 以硬彈簧綁成複合體 e（位置 = b、c 的質心），e 與 d 孤立交互作用。
     由 Mach 比值 |a_d| / |a_e| 讀出的 m_e / m_d 應等於 (m_b + m_c) / m_d，儘管 b、c 在內部振動。
(G) 等效原理：每個物體有三種質量：慣性 m、被動重力 P、主動重力 A。
     (i) 自由落體普適性：同一點、同速度的兩個測試物體加速度相同 ⟺ P/m 相同
     (ii) 重力交互作用的 Mach 質量 = m·(A/P)·常數 ⟹ 與碰撞得到的 Mach 質量一致 ⟺ A/P 相同
"""
import numpy as np
from scipy.integrate import solve_ivp
rng = np.random.default_rng(41)

print("== (A⁺) 質量可加性 ==")
mb, mc, md = 1.3, 0.7, 2.1
k_spring, L0 = 400.0, 0.3

def pair(xi, xj):          # 作用在 i 上、來自 j 的弱中心力（滿足第三定律）
    r = xj - xi; d = np.linalg.norm(r)
    return (0.8 / d**2) * r / d

def rhs(t, y):
    xb, xc, xd = y[0:3], y[3:6], y[6:9]
    vb, vc, vd = y[9:12], y[12:15], y[15:18]
    r = xc - xb; d = np.linalg.norm(r)
    fs = k_spring * (d - L0) * r / d            # 內力（彈簧）
    fb = fs + pair(xb, xd); fc = -fs + pair(xc, xd); fd = pair(xd, xb) + pair(xd, xc)
    return np.concatenate([vb, vc, vd, fb / mb, fc / mc, fd / md])

y0 = np.concatenate([[0, 0, 0], [0.35, 0.05, 0], [3, 1, 0.5],
                     [0, 0.2, 0.1], [0.1, -0.3, 0], [-0.1, 0, 0.05]])
sol = solve_ivp(rhs, (0, 4), y0, rtol=1e-11, atol=1e-12, dense_output=True)
ratios, wobble = [], []
for t in np.linspace(0.2, 3.8, 60):
    a = rhs(t, sol.sol(t))
    ab, ac, ad = a[9:12], a[12:15], a[15:18]
    ae = (mb * ab + mc * ac) / (mb + mc)        # 複合體 e 的加速度（質心）
    ratios.append(np.linalg.norm(ad) / np.linalg.norm(ae))
    wobble.append(np.linalg.norm(ab) / np.linalg.norm(ae))
    cosang = ae @ ad / (np.linalg.norm(ae) * np.linalg.norm(ad))
print(f"|a_d|/|a_e| 平均 = {np.mean(ratios):.10f}，相對變動 = {np.ptp(ratios)/np.mean(ratios):.1e}")
print(f"(m_b+m_c)/m_d = {(mb+mc)/md:.10f}")
print(f"對照：單看 b 的加速度與 e 的比值變動很大（內部振動）：{min(wobble):.1f} 到 {max(wobble):.1f}")

print("\n== (G) 等效原理 ==")
G = 1.0
def accel(i_P, i_m, j_A, r_vec):            # i 在 j 的重力場中的加速度
    d = np.linalg.norm(r_vec)
    return G * j_A * (i_P / i_m) * r_vec / d**3   # r_vec 指向 j

source_A, src = 5.0, np.array([0.0, 0, 0])
print("(i) 自由落體普適性：同一點、同速度的兩個測試物體")
for name, (P1, m1, P2, m2) in [("P/m 相同", (2.0, 1.0, 3.0, 1.5)), ("P/m 不同", (2.0, 1.0, 3.0, 1.0))]:
    x = np.array([1.0, 2.0, -0.5])
    a1 = accel(P1, m1, source_A, src - x); a2 = accel(P2, m2, source_A, src - x)
    print(f"  [{name}] 兩者加速度差 = {np.linalg.norm(a1 - a2):.2e}")

print("(ii) 重力 Mach 質量 vs 碰撞 Mach 質量（四個物體，P/m 皆相同以滿足 (i)）")
m = np.array([1.0, 2.0, 0.5, 3.0]); P = 1.7 * m
for name, A in [("A/P 相同", 0.9 * P), ("A/P 不同", P * np.array([0.9, 0.9, 1.4, 0.9]))]:
    grav_mass = []
    for j in range(4):   # 以物體 0 為參考：比值 |a_0| / |a_j| = m̃_j / m̃_0
        r = np.array([1.0, 0, 0])
        a0 = accel(P[0], m[0], A[j], r); aj = accel(P[j], m[j], A[0], -r)
        grav_mass.append(np.linalg.norm(a0) / np.linalg.norm(aj) if j else 1.0)
    grav_mass = np.array(grav_mass); coll_mass = m / m[0]
    print(f"  [{name}] 重力 Mach 質量 = {np.round(grav_mass, 4)}，碰撞 Mach 質量 = {np.round(coll_mass, 4)}，"
          f"最大比值偏差 = {np.ptp(grav_mass / coll_mass):.2e}")
