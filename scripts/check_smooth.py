import numpy as np

def max_violation(f, seed=123, n_rand=200000):
    xs = np.concatenate([
        np.linspace(-10, 10, 201),
        np.linspace(-1, 1, 101),
        np.array([-1000, -100, -20, -10, -2, -1, 0, 1, 2, 10, 20, 100, 1000]),
    ])
    X, Y = np.meshgrid(xs, xs, indexing='ij')
    diff = f(X)*f(Y) - f(X*Y) - (f(X) + f(Y) - f(X+Y))
    idx = np.unravel_index(np.argmax(diff), diff.shape)
    best_v = float(diff[idx])
    best_xy = (float(X[idx]), float(Y[idx]))
    rng = np.random.default_rng(seed)
    rx = rng.normal(0, 3.0, n_rand)
    ry = rng.normal(0, 3.0, n_rand)
    d2 = f(rx)*f(ry) - f(rx*ry) - (f(rx) + f(ry) - f(rx+ry))
    j = int(np.argmax(d2))
    if d2[j] > best_v:
        best_v = float(d2[j])
        best_xy = (float(rx[j]), float(ry[j]))
    return best_v, best_xy

tests = [
    ("2 - 1/(1+x^2)", lambda x: 2.0 - 1.0 / (1.0 + x**2)),
    ("2 - exp(-x^2)", lambda x: 2.0 - np.exp(-x**2)),
    ("2 - exp(-abs(x))", lambda x: 2.0 - np.exp(-np.abs(x))),
    ("2 - 1/(1+abs(x))", lambda x: 2.0 - 1.0 / (1.0 + np.abs(x))),
    ("1 + x^2/(1+x^2)", lambda x: 1.0 + x**2 / (1.0 + x**2)),
    ("1 + x^4/(1+x^4)", lambda x: 1.0 + x**4 / (1.0 + x**4)),
    ("1 + tanh(x^2)", lambda x: 1.0 + np.tanh(x**2)),
    ("2 - 2/(1+x^2)", lambda x: 2.0 - 2.0 / (1.0 + x**2)),
    ("min(2, max(0, x))", lambda x: np.clip(x, 0.0, 2.0)),
    ("min(2, abs(x))", lambda x: np.minimum(np.abs(x), 2.0)),
    ("c*(|x|^0.5), c=1", lambda x: np.sqrt(np.abs(x))),
    ("c*(|x|^0.5), c=1.01", lambda x: 1.01 * np.sqrt(np.abs(x))),
    ("max(0, x)^0.5", lambda x: np.sqrt(np.maximum(0.0, x))),
    ("min(2, 2*abs(x))", lambda x: np.minimum(2.0, 2.0 * np.abs(x))),
    ("min(2, 1.5*abs(x))", lambda x: np.minimum(2.0, 1.5 * np.abs(x))),
    ("min(2, 0.5*abs(x))", lambda x: np.minimum(2.0, 0.5 * np.abs(x))),
]

for name, f in tests:
    mv, xy = max_violation(f)
    status = "PASS" if mv <= 1e-12 else "FAIL"
    print(f"[{status}] {name:24s} max_viol={mv:+.6e} at ({xy[0]:.3f}, {xy[1]:.3f})")
