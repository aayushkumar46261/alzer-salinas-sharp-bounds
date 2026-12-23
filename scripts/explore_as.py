import numpy as np

def check_as(f, xs=None, tol=1e-9):
    """Return (ok, max_violation, worst_pair) for f(x)f(y)-f(xy) <= f(x)+f(y)-f(x+y)."""
    if xs is None:
        xs = np.concatenate([
            np.linspace(-5, 5, 101),
            np.array([-100, -10, -2, -1, -0.5, -0.1, -1e-4, 0, 1e-4, 0.1, 0.5, 1, 2, 10, 100])
        ])
    X, Y = np.meshgrid(xs, xs, indexing='ij')
    lhs = f(X) * f(Y) - f(X * Y)
    rhs = f(X) + f(Y) - f(X + Y)
    diff = lhs - rhs
    idx = np.unravel_index(np.argmax(diff), diff.shape)
    max_v = float(diff[idx])
    return max_v <= tol, max_v, (float(X[idx]), float(Y[idx]))

candidates = {
    "0": lambda x: np.zeros_like(x),
    "x": lambda x: x,
    "const_1": lambda x: np.ones_like(x),
    "const_2": lambda x: 2 * np.ones_like(x),
    "0.5*(1 - cos(x))": lambda x: 0.5 * (1 - np.cos(x)),
    "min(max(x, 0), 1)": lambda x: np.clip(x, 0, 1),
    "min(max(x, -1), 1)": lambda x: np.clip(x, -1, 1),
    "min(max(x, 0), 2)": lambda x: np.clip(x, 0, 2),
    "1 + exp(-x^2)": lambda x: 1 + np.exp(-x**2),
    "exp(-x^2)": lambda x: np.exp(-x**2),
    "2*exp(-x^2)": lambda x: 2 * np.exp(-x**2),
    "1/(1+x^2)": lambda x: 1 / (1 + x**2),
    "2/(1+x^2)": lambda x: 2 / (1 + x**2),
    "1 - 1/(1+x^2)": lambda x: 1 - 1 / (1 + x**2),
    "1 + tanh(x)": lambda x: 1 + np.tanh(x),
    "tanh(x)": lambda x: np.tanh(x),
    "arctan(x)": lambda x: np.arctan(x),
    "sin(x)": lambda x: np.sin(x),
    "1 + sin(x)": lambda x: 1 + np.sin(x),
    "1 + 0.5*sin(x)": lambda x: 1 + 0.5 * np.sin(x),
    "1 + 0.1*exp(-x^2)": lambda x: 1 + 0.1 * np.exp(-x**2),
    "1 - 0.1*exp(-x^2)": lambda x: 1 - 0.1 * np.exp(-x**2),
    "1 + 0.5*exp(-x^2)": lambda x: 1 + 0.5 * np.exp(-x**2),
    "1 - 0.5*exp(-x^2)": lambda x: 1 - 0.5 * np.exp(-x**2),
    "2 - exp(-x^2)": lambda x: 2 - np.exp(-x**2),
    "1 + (1 - x^2)/(1 + x^2)^2": lambda x: 1 + (1 - x**2) / (1 + x**2)**2,
    "indicator_{0}": lambda x: np.where(x == 0, 1.0, 0.0),
    "indicator_{0}*2": lambda x: np.where(x == 0, 2.0, 0.0),
    "1 + indicator_{0}": lambda x: 1.0 + np.where(x == 0, 1.0, 0.0),
    "1 - indicator_{0}": lambda x: 1.0 - np.where(x == 0, 1.0, 0.0),
    "1 + indicator_{x>0}": lambda x: 1.0 + np.where(x > 0, 1.0, 0.0),
    "0.5 + 0.5*indicator_{x>=0}": lambda x: 0.5 + 0.5 * np.where(x >= 0, 1.0, 0.0),
    "1 + 0.5*indicator_{x!=0}": lambda x: 1.0 + 0.5 * np.where(x != 0, 1.0, 0.0),
    "2*(x==0) + 1*(x!=0)": lambda x: np.where(x == 0, 2.0, 1.0),
    "1*(x==0) + 0*(x!=0)": lambda x: np.where(x == 0, 1.0, 0.0),
    "1*(x==0) + 2*(x!=0)": lambda x: np.where(x == 0, 1.0, 2.0),
    "0*(x==0) + 1*(x!=0)": lambda x: np.where(x == 0, 0.0, 1.0),
    "x*(x>=0)": lambda x: np.maximum(x, 0.0),
    "x*(x<=0)": lambda x: np.minimum(x, 0.0),
    "abs(x)": lambda x: np.abs(x),
    "-abs(x)": lambda x: -np.abs(x),
    "x/(1+abs(x))": lambda x: x / (1 + np.abs(x)),
    "c*x (c=0.5)": lambda x: 0.5 * x,
    "c*x (c=2.0)": lambda x: 2.0 * x,
    "c*x (c=-1.0)": lambda x: -1.0 * x,
    "x + 1": lambda x: x + 1,
    "1 - x": lambda x: 1 - x,
}

for name, f in candidates.items():
    ok, mv, wp = check_as(f)
    mark = "PASS" if ok else "FAIL"
    print(f"[{mark}] {name:30s} max_viol={mv:+.6e} at {wp}")
