"""數值檢查（第 12 節：電磁對偶）
真空中，把 (F, G) 換成 (G, −F)：
 (1) ⋆⋆ = −1（在 4 維閔考斯基空間的 2-形式上）
 (2) 若 G = λ⋆F，則 −F = (1/λ)⋆G：Hodge 夥伴比例（定理 H）變成 s(P)·(1/λ)
 (3) 真空平面波解：F 與 G 都是閉形式（dF = 0 且 dG = 0），所以互換後 E1、E2（J=0）仍成立
"""
import itertools
import numpy as np
exec(open('check_e3e4.py').read().split('def field')[0])   # 借用 hodge、gram、partner、eta
rng = np.random.default_rng(29)
lam = 0.37

print("== (1) ⋆⋆F = −F ==")
F = rng.normal(size=(4, 4)); F = F - F.T
print("最大偏差 =", f"{np.abs(hodge(hodge(F, eta), eta) + F).max():.1e}")

print("\n== (2) 互換後的夥伴比例 ==")
G = lam * hodge(F, eta)
Fp, Gp = G, -F
rs = {"類空": [], "類時": []}
for _ in range(200):
    u, v = rng.normal(size=(2, 4))
    a, b = partner(u, v, eta)
    rs["類空" if gram(u, v, eta) > 0 else "類時"].append((a @ Gp @ b) / (u @ Fp @ v))
for t, r in rs.items():
    print(f"{t}：比值 = {np.mean(r):+.6f}（預期 {'+' if t=='類空' else '−'}1/λ = {1/lam:.6f}），偏差 {np.ptp(r):.1e}")

print("\n== (3) 真空平面波：dF = 0 且 d⋆F = 0 ==")
waves = []
for _ in range(5):
    n = rng.normal(size=3); n /= np.linalg.norm(n)
    k = np.concatenate([[1.0], n]) * rng.uniform(0.5, 2)      # 類光波向量 k^μ（上指標）
    eps_ = np.concatenate([[0.0], np.cross(n, rng.normal(size=3))])  # 橫向極化
    waves.append((eta @ k, eps_, rng.uniform(0, 6)))           # 存下指標 k_μ

def Ffield(x):
    M = np.zeros((4, 4))
    for kl, e, ph in waves:
        c = np.cos(kl @ x + ph)
        el = eta @ e
        M += c * (np.outer(kl, el) - np.outer(el, kl))       # F = dA，A = e sin(k·x)
    return M

def dform(Ff, x, h=1e-4):
    out = 0.0
    for (i, j, k) in itertools.combinations(range(4), 3):
        s = 0.0
        for (a, b, c), sg in [((i, j, k), 1), ((j, k, i), 1), ((k, i, j), 1)]:
            e = np.zeros(4); e[a] = h
            s += (Ff(x + e)[b, c] - Ff(x - e)[b, c]) / (2 * h)
        out = max(out, abs(s))
    return out

worst_F = max(dform(Ffield, rng.normal(size=4)) for _ in range(10))
worst_G = max(dform(lambda x: lam * hodge(Ffield(x), eta), rng.normal(size=4)) for _ in range(10))
print(f"|dF| 最大 = {worst_F:.1e}；|dG| = |d(λ⋆F)| 最大 = {worst_G:.1e}（兩者都是閉形式，可以互換）")
