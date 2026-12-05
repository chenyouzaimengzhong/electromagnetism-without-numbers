"""數值檢查（第 13 節：伽利略時空表示定理）
原始關係：Bet（之間）、Simul（同時）、SCong（同時點對的等距）。
 (1) 定理 T 的唯一性：伽利略變換（含伸縮、推進 v）保持三個關係
 (2) 反例：一般仿射變換（空間被斜向拉伸）保持 Bet 與 Simul，但破壞 SCong
 (3) 引理 T2：時間間隔相等可以只用 Bet + Simul 定義（平行四邊形作圖）
 (4) 推論 T′：「同一地點」關係在推進下不保持 → 不可定義（沒有絕對靜止）
"""
import numpy as np
rng = np.random.default_rng(31)

def bet(x, y, z, tol=1e-9):
    a, b = y - x, z - x
    t = (a @ b) / (b @ b)
    return np.linalg.norm(a - t * b) < tol * (1 + np.linalg.norm(b)) and -tol <= t <= 1 + tol

simul = lambda x, y: abs(x[0] - y[0]) < 1e-9
scong = lambda x, y, z, w: abs(np.linalg.norm(x[1:] - y[1:]) - np.linalg.norm(z[1:] - w[1:])) < 1e-9

def random_rotation():
    Q, R = np.linalg.qr(rng.normal(size=(3, 3)))
    return Q * np.sign(np.diag(R))

def galilean():
    a, b, c = rng.uniform(0.5, 2), rng.normal(), rng.uniform(0.5, 2)
    R, v, d = random_rotation(), rng.normal(size=3), rng.normal(size=3)
    return lambda p: np.concatenate([[a * p[0] + b], c * R @ p[1:] + v * p[0] + d])

def skew_affine():
    M = np.eye(4); M[1:, 1:] = rng.normal(size=(3, 3))
    return lambda p: M @ p + 0.3

def test(T, n=2000):
    ok = {"Bet": 0, "Simul": 0, "SCong": 0}; tot = {"Bet": 0, "Simul": 0, "SCong": 0}
    for _ in range(n):
        x, z = rng.normal(size=(2, 4)); y = x + rng.uniform() * (z - x)
        tot["Bet"] += 1; ok["Bet"] += bet(T(x), T(y), T(z))
        t = rng.normal(); p, q, r, s = rng.normal(size=(4, 4)); p[0] = q[0] = t
        t2 = rng.normal(); r[0] = s[0] = t2
        tot["Simul"] += 1; ok["Simul"] += simul(T(p), T(q))
        # 造一組等距的同時點對
        dvec = q[1:] - p[1:]; s[1:] = r[1:] + random_rotation() @ dvec
        tot["SCong"] += 1; ok["SCong"] += scong(T(p), T(q), T(r), T(s))
    return {k: f"{ok[k]}/{tot[k]}" for k in ok}

print("(1) 伽利略變換（含伸縮與推進）：", test(galilean()))
print("(2) 反例：空間斜向拉伸的仿射變換：", test(skew_affine()))

print("\n(3) 引理 T2：Δt(x,y) = Δt(z,w) ⟺ Simul(z + (y−x), w)")
errs = 0
for _ in range(1000):
    x, y, z = rng.normal(size=(3, 4)); w = rng.normal(size=4)
    if rng.uniform() < 0.5: w[0] = z[0] + (y[0] - x[0])
    yprime = z + (y - x)                         # 平行四邊形作圖，只用 Bet 可定義
    errs += (simul(yprime, w)) != (abs((y[0]-x[0]) - (w[0]-z[0])) < 1e-9)
print("不一致次數 =", errs)

print("\n(4) 推論 T′：「同一地點」在推進下不保持")
boost = lambda p: np.concatenate([[p[0]], p[1:] + np.array([0.5, 0, 0]) * p[0]])
x = np.array([0.0, 1, 2, 3]); y = np.array([5.0, 1, 2, 3])   # 同一地點、不同時間
print("推進前空間座標差 =", y[1:] - x[1:], "；推進後 =", boost(y)[1:] - boost(x)[1:])
