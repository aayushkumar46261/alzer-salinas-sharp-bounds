import numpy as np

# 1. Test step functions on (0, inf): e.g. f(x) = c for x in S, d otherwise
def test_fn(name, f, xs=None):
    if xs is None:
        xs = np.concatenate([
            np.linspace(-5, 5, 101),
            np.linspace(-0.5, 0.5, 101),
            np.array([-100, -10, -2, -1, 0, 1, 2, 10, 100])
        ])
    X, Y = np.meshgrid(xs, xs, indexing='ij')
    d = f(X)*f(Y) - f(X*Y) - (f(X) + f(Y) - f(X+Y))
    i = np.unravel_index(np.argmax(d), d.shape)
    mv = float(d[i])
    ok = "PASS" if mv <= 1e-10 else "FAIL"
    print(f"[{ok}] {name:42s} max_viol={mv:+.3e} at ({X[i]:.3g}, {Y[i]:.3g})")

# Test negative values on (0, inf) with f(0) = 2:
test_fn("f(x) = -1 if x in (0, 1) else 2", lambda x: np.where((x > 0) & (x < 1), -1.0, 2.0))
test_fn("f(x) = -0.5 if x in (0, 1) else 2", lambda x: np.where((x > 0) & (x < 1), -0.5, 2.0))
test_fn("f(x) = 0 if x in (0, 1) else 2", lambda x: np.where((x > 0) & (x < 1), 0.0, 2.0))
test_fn("f(x) = -1 if x in (2, inf) else 2", lambda x: np.where(x > 2, -1.0, 2.0))
test_fn("f(x) = -1 if x in (1, 2) else 2", lambda x: np.where((x > 1) & (x < 2), -1.0, 2.0))
test_fn("f(x) = 0 if x < 0 else 2", lambda x: np.where(x < 0, 0.0, 2.0))
test_fn("f(x) = -1 if x < 0 else 2", lambda x: np.where(x < 0, -1.0, 2.0))
test_fn("f(x) = -1 if x < -1 else 2", lambda x: np.where(x < -1, -1.0, 2.0))
test_fn("f(x) = -0.5 if x < -1 else 2", lambda x: np.where(x < -1, -0.5, 2.0))
test_fn("f(x) = 0 if x < -1 else 2", lambda x: np.where(x < -1, 0.0, 2.0))
test_fn("f(x) = -1 if x == -1 else 2", lambda x: np.where(x == -1, -1.0, 2.0))
test_fn("f(x) = 1 - 1.5*exp(-1/x^2)*(x<0)", lambda x: np.where(x < 0, 1 - 1.5*np.exp(-1/np.maximum(x*x, 1e-12)), 1.0))
test_fn("f(x) = 2 - 3*x^2/(1+x^2)*(x<0)", lambda x: np.where(x < 0, 2 - 3*x*x/(1+x*x), 2.0))
test_fn("f(x) = 2 - 2*x^2/(1+x^2)*(x<0)", lambda x: np.where(x < 0, 2 - 2*x*x/(1+x*x), 2.0))
test_fn("f(x) = 2 - 1.5*x^2/(1+x^2)*(x<0)", lambda x: np.where(x < 0, 2 - 1.5*x*x/(1+x*x), 2.0))
test_fn("f(x) = 2 - x^2/(1+x^2)*(x<0)", lambda x: np.where(x < 0, 2 - x*x/(1+x*x), 2.0))
# Continuous function going negative on (-inf, 0) with f(0) = 1:
test_fn("f(x) = 1 - 2*x^2/(1+x^2)*(x<0)", lambda x: np.where(x < 0, 1 - 2*x*x/(1+x*x), 1.0))
test_fn("f(x) = 1 - 1.5*x^2/(1+x^2)*(x<0)", lambda x: np.where(x < 0, 1 - 1.5*x*x/(1+x*x), 1.0))
test_fn("f(x) = 1 - 1.2*x^2/(1+x^2)*(x<0)", lambda x: np.where(x < 0, 1 - 1.2*x*x/(1+x*x), 1.0))
test_fn("f(x) = 1 - 1.0*x^2/(1+x^2)*(x<0)", lambda x: np.where(x < 0, 1 - 1.0*x*x/(1+x*x), 1.0))
# Continuous function going negative on ALL of R with f(0) = 1?
test_fn("f(x) = 1 - 1.5*x^2/(1+x^2)", lambda x: 1 - 1.5*x*x/(1+x*x))
test_fn("f(x) = 1 - 1.2*x^2/(1+x^2)", lambda x: 1 - 1.2*x*x/(1+x*x))
# Continuous function going negative on (0, inf) with f(0) = 1?
test_fn("f(x) = 1 - 1.0*x^2/(1+x^2)*(x>0)", lambda x: np.where(x > 0, 1 - 1.0*x*x/(1+x*x), 1.0))
test_fn("f(x) = 1 - 1.1*x^2/(1+x^2)*(x>0)", lambda x: np.where(x > 0, 1 - 1.1*x*x/(1+x*x), 1.0))
# Asymmetric smooth function with f(x) = 1 + x/(1+|x|) in (0, 2):
test_fn("f(x) = 1 + x/(1+|x|)", lambda x: 1 + x/(1+np.abs(x)))
test_fn("f(x) = 1 + tanh(x)", lambda x: 1 + np.tanh(x))
test_fn("f(x) = 1 + 0.5*x/(1+x^2)", lambda x: 1 + 0.5*x/(1+x**2))
# Check f(x) = 2 - c*x^2/(1+x^2) for x < 0 and 1 + d*x^2/(1+x^2) for x >= 0!
for c in [2.0, 2.5, 3.0]:
    test_fn(f"neg_quad c={c}", lambda x, c=c: np.where(x < 0, 2 - c*x*x/(1+x*x), 2.0))
# Check f(x) = a on x < 0, 2 on x == 0, b on x > 0!
for a in [-1.0, 0.0, 1.0]:
    for b in [0.0, 1.0, 2.0]:
        test_fn(f"step a={a}, 2, b={b}", lambda x, a=a, b=b: np.where(x < 0, a, np.where(x == 0, 2.0, b)))
