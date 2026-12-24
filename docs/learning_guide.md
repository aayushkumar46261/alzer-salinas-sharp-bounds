# Learning Guide: The Alzer–Salinas Functional Inequality

## 1. The Exact Problem

We study real-valued functions $f : \mathbb{R} \to \mathbb{R}$ satisfying the **Alzer–Salinas functional inequality (AS)**:

$$
f(x)f(y) - f(xy) \le f(x) + f(y) - f(x+y) \qquad \text{for all } x, y \in \mathbb{R}.
$$

## 2. Plain-English Interpretation

Think of two ways to combine two real numbers $x$ and $y$: **addition** ($x + y$) and **multiplication** ($xy$).

- How much does $f$ fail to be **additive**? By $f(x) + f(y) - f(x + y)$.
- How much does $f$ fail to be **multiplicative**? By $f(x)f(y) - f(xy)$.

The Alzer–Salinas inequality says:

> **For every pair of real numbers $x$ and $y$, the "multiplicative error" is always less than or equal to the "additive error."**

Notice how clean the **equivalent shifted form (AS')** is. Define $g(x) := f(x) - 1$, so $f(x) = g(x) + 1$. Substituting into $\text{(AS)}$ and canceling $g(x) + g(y) + 1$ from both sides gives:

$$
\begin{aligned}
\bigl(g(x) + 1\bigr)\bigl(g(y) + 1\bigr) - \bigl(g(xy) + 1\bigr)
  &\le \bigl(g(x) + 1\bigr) + \bigl(g(y) + 1\bigr) - \bigl(g(x + y) + 1\bigr) \\
g(x)g(y) + g(x + y) - g(xy) &\le 1 \qquad \text{for all } x, y \in \mathbb{R}.
\end{aligned}
$$

## 3. Simple Examples

1. **The zero function** $f(x) \equiv 0$: $\text{LHS} = 0 - 0 = 0$ and $\text{RHS} = 0 + 0 - 0 = 0$. Always holds with equality.
2. **The identity function** $f(x) = x$: $\text{LHS} = xy - xy = 0$ and $\text{RHS} = x + y - (x + y) = 0$. Always holds with equality.
3. **Any constant function** $f(x) \equiv c$ with $0 \le c \le 2$: $\text{LHS} = c^2 - c$ and $\text{RHS} = c$. The inequality holds if and only if

   $$
   c^2 - c \le c \iff c(c - 2) \le 0 \iff 0 \le c \le 2.
   $$

## 4. What Is Already Established

- **Alzer & Salinas (2020):** Assuming $f$ is **differentiable at $0$** and **convex or concave** on $\mathbb{R}$, the only solutions are $f(x) = x$ and $f(x) \equiv c$ with $c \in [0, 2]$.
- **Fechner (2022/2023):**
  1. If $f(0) = 0$ and $f$ is **differentiable at $0$**, then **without any convexity, concavity, or even continuity assumption**, $f(x) \equiv 0$ or $f(x) = x$ for all $x \in \mathbb{R}$.
  2. If $f(0) \neq 0$ and $f$ satisfies mild regularity, then $f$ is **globally bounded**.

## 5. What Remains Open (and What We Investigate)

1. **Unrestricted algebraic solutions (no regularity at all):** What can be proved for *arbitrary* $f : \mathbb{R} \to \mathbb{R}$ satisfying $\text{(AS)}$? Especially:
   - What is the exact global upper bound and lower bound when $f(0) \neq 0$?
   - Does there exist a **non-constant** (even **continuous**) solution with $f(0) \neq 0$?
2. **Case $f(0) = 0$ without differentiability at $0$:** Can a **continuous** (or arbitrary) function $f : \mathbb{R} \to \mathbb{R}$ with $f(0) = 0$ satisfy $\text{(AS)}$ without being $0$ or $\mathrm{id}$?
3. **Sharp constants & complete classification:** Can we find **explicit non-trivial solutions** (counterexamples to rigidity when regularity is dropped), or prove new **sharp global bounds** and **rigidity theorems**?
