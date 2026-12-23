import numpy as np

def max_violation(f, seed=42, n_rand=50000):
    xs = np.concatenate([
        np.linspace(-6, 6, 121),
        np.linspace(-0.5, 0.5, 101),
        np.array([-1000, -100, -20, -10, -3, -2, -1, 0, 1, 2, 3, 10, 20, 100, 1000]),
    ])
    X, Y = np.meshgrid(xs, xs, indexing='ij')
    diff = f(X)*f(Y) - f(X*Y) - (f(X) + f(Y) - f(X+Y))
    idx = np.unravel_index(np.argmax(diff), diff.shape)
    best_v = float(diff[idx])
    best_xy = (float(X[idx]), float(Y[idx]))
    # random search including negative/positive near 0 and large
    rng = np.random.default_rng(seed)
    rx = rng.normal(0, 2.0, n_rand)
    ry = rng.normal(0, 2.0, n_rand)
    d2 = f(rx)*f(ry) - f(rx*ry) - (f(rx) + f(ry) - f(rx+ry))
    j = int(np.argmax(d2))
    if d2[j] > best_v:
        best_v = float(d2[j])
        best_xy = (float(rx[j]), float(ry[j]))
    return best_v, best_xy

tests = [
    ("2 - exp(-x^2)", lambda x: 2 - np.exp(-x**2)),
    ("2 - exp(-abs(x))", lambda x: 2 - np.exp(-np.abs(x))),
    ("2 - 2*exp(-x^2)", lambda x: 2 - 2*np.exp(-x**2)),
    ("1 + 0.5*exp(-x^2)", lambda x: 1 + 0.5*np.exp(-x**2)),
    ("1 + 0.618*exp(-x^2)", lambda x: 1 + 0.618*np.exp(-x**2)),
    ("1 + 0.7*exp(-x^2)", lambda x: 1 + 0.7*np.exp(-x**2)),
    ("1 + 0.8*exp(-x^2)", lambda x: 1 + 0.8*np.exp(-x**2)),
    ("1 + 0.9*exp(-x^2)", lambda x: 1 + 0.9*np.exp(-x**2)),
    ("1 + 1.0*exp(-x^2)", lambda x: 1 + 1.0*np.exp(-x**2)),
    ("1 - 0.9*exp(-x^2)", lambda x: 1 - 0.9*np.exp(-x**2)),
    ("1 - 1.0*exp(-x^2)", lambda x: 1 - 1.0*np.exp(-x**2)),
    ("1 - 1.5*exp(-x^2)", lambda x: 1 - 1.5*np.exp(-x**2)),
    ("1 - 2.0*exp(-x^2)", lambda x: 1 - 2.0*np.exp(-x**2)),
    ("1 - 3.0*exp(-x^2)", lambda x: 1 - 3.0*np.exp(-x**2)),
    ("1 - 0.5/(1+x^2)", lambda x: 1 - 0.5/(1+x**2)),
    ("1 + 0.5/(1+x^2)", lambda x: 1 + 0.5/(1+x**2)),
    ("min(max(x, 0), 2)", lambda x: np.clip(x, 0, 2)),
    ("min(max(x, 0), 2.1)", lambda x: np.clip(x, 0, 2.1)),
    ("min(abs(x), 2)", lambda x: np.minimum(np.abs(x), 2)),
    ("min(abs(x), 2.1)", lambda x: np.minimum(np.abs(x), 2.1)),
    ("abs(x)^0.5", lambda x: np.sqrt(np.abs(x))),
    ("max(x,0)^0.5", lambda x: np.sqrt(np.maximum(x, 0))),
    ("min(max(x,0)^0.5, 2)", lambda x: np.minimum(np.sqrt(np.maximum(x, 0)), 2)),
    ("ln(1 + abs(x))", lambda x: np.log1p(np.abs(x))),
    ("ln(1 + x^2)", lambda x: np.log1p(x**2)),
    ("1 + 0.5*cos(x)", lambda x: 1 + 0.5*np.cos(x)),
    ("1 + 0.414*cos(x)", lambda x: 1 + 0.414*np.cos(x)),
    ("0.5*x + 0.5*abs(x)", lambda x: 0.5*x + 0.5*np.abs(x)),
    ("1.5*abs(x)", lambda x: 1.5*np.abs(x)),
    ("2 - 1/(1+x^2)", lambda x: 2 - 1/(1+x**2)),
    ("1 + (sqrt(2)-1)*sin(x)", lambda x: 1 + (np.sqrt(2)-1)*np.sin(x)),
    ("2 - 2/(1+x^2)", lambda x: 2 - 2/(1+x^2)),
    ("max(0, x) - 0.5*max(0, -x)", lambda x: np.maximum(0, x) - 0.5*np.maximum(0, -x)),
    ("2*max(0, x) - x", lambda x: 2*np.maximum(0, x) - x),
    ("x^2/(1+x^2)", lambda x: x**2/(1+x**2)),
    ("2*x^2/(1+x^2)", lambda x: 2*x**2/(1+x**2)),
]

for name, f in tests:
    mv, xy = max_violation(f)
    status = "PASS" if mv <= 1e-10 else "FAIL"
    print(f"[{status}] {name:28s} max_viol={mv:+.6e} at ({xy[0]:.3f}, {xy[1]:.3f})")
