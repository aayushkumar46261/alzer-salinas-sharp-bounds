# Explicit Families and Sharp Structural Bounds for the Alzer–Salinas Functional Inequality

**Author:** Autonomous Mathematical Research Project (December 22, 2026)  
**Primary Sources Investigated:**
- H. Alzer and L. C. Salinas, *On the Functional Inequality $f(x)f(y)-f(xy)\le f(x)+f(y)-f(x+y)$*, Comput. Methods Funct. Theory **20** (2020), 623–627. DOI: `10.1007/s40315-020-00327-8`.
- W. Fechner, *On a Functional Inequality of Alzer and Salinas*, Comput. Methods Funct. Theory **23** (2023), 557–562 (online 2022). DOI: `10.1007/s40315-022-00473-1`.

---

## Abstract

We study the Alzer–Salinas functional inequality
$$f(x)f(y) - f(xy) \le f(x) + f(y) - f(x+y) \qquad (x, y \in \mathbb{R}) \tag{AS}$$
for real-valued functions $f : \mathbb{R} \to \mathbb{R}$. Previously, Alzer and Salinas (2020) classified solutions assuming differentiability at $0$ together with global convexity or concavity, and Fechner (2022/2023) proved that if $f(0) = 0$ and $f$ is differentiable at $0$, then $f \equiv 0$ or $f = \mathrm{id}$, while solutions with mild regularity and $f(0) \neq 0$ are globally bounded.

In this note we give self-contained, Lean 4–verified proofs (with Mathlib, zero `sorry`, zero custom axioms) that clarify the boundary of known results and **sharpen Fechner's global lower bound on $\mathbb{R}$**:

1. **Universal upper bound (reproved & formalized; known to Fechner 2022/2023):** Every solution satisfies $0 \le f(0) \le 2$; moreover, if $f(0) > 0$, then $f(x) \le 2$ for all $x \in \mathbb{R}$.
2. **Submultiplicative-shift criterion:** If $h : \mathbb{R} \to (-\infty, 1]$ satisfies $h(x)h(y) \le h(xy)$ for all $x, y \in \mathbb{R}$, then $f(x) = 1 + h(x)$ satisfies (AS). As corollaries:
   - Every arbitrary function $f : \mathbb{R} \to [2 - \sqrt{2}, \sqrt{2}]$ satisfies (AS) (reproved & formalized; **already established by Fechner 2022/2023**).
   - For every $(a, b) \in [0, 1]^2$, the real-analytic bounded function
     $$f_{a,b}(x) = 1 + \frac{a + b x^2}{1 + x^2}$$
     satisfies (AS), with $f_{a,b}(0) = 1 + a \in [1, 2]$ and $\lim_{|x|\to\infty} f_{a,b}(x) = 1 + b$. In particular, $C^\infty$ smoothness, boundedness, $f(0) \neq 0$, and $f'(0) = 0$ do not force $f$ to be constant.
3. **Necessity of differentiability at $0$ when $f(0) = 0$:** Both $|x|$ and $\max(x, 0)$ satisfy (AS), as do the sharp clipped families $\min(|x|, c)$ and $\min(\max(x, 0), c)$ if and only if $0 \le c \le 2$.
4. **Main improvement — exact sharp global range $[-1, 2]$ on all of $\mathbb{R}$:** Fechner (2022/2023) proved (under mild regularity such as finite limits at $\pm 4$) that for $f(0) \neq 0$, $f$ is bounded above by $2$ on $\mathbb{R}$ and bounded below by $-1$ on $(0, \infty)$ and by **$-6$ on $\mathbb{R}$**. We improve the global lower bound on $\mathbb{R}$ from **$-6$ to $-1$**—with **no continuity, differentiability, or limit assumption** beyond boundedness below—via the doubling-orbit blowup bound $f(2^n x_0) \le -1 - 3^n(-1 - f(x_0))$, and we prove **exact sharpness** of $[-1, 2]$ via the step family $f_a(x) = a$ ($x < 0$), $2$ ($x \ge 0$), which satisfies (AS) iff $-1 \le a \le 2$.

---

## 1. Introduction and Literature Context

Alzer and Salinas (2020) introduced the inequality (AS), comparing the multiplicative defect $f(x)f(y) - f(xy)$ with the additive defect $f(x) + f(y) - f(x+y)$. A search across OpenAlex, Semantic Scholar, and Crossref (checked through December 22, 2026) shows only one citing paper for Alzer–Salinas (2020)—namely Fechner (2022/2023)—and zero citing papers for Fechner (2022/2023).

A key structural reformulation comes from writing $g(x) := f(x) - 1$. Expanding $(g(x)+1)(g(y)+1) - (g(xy)+1) \le (g(x)+1) + (g(y)+1) - (g(x+y)+1)$ and canceling $g(x) + g(y) + 1$ yields the equivalent inequality:
$$g(x)g(y) + g(x+y) - g(xy) \le 1 \qquad (x, y \in \mathbb{R}). \tag{AS'}$$

---

## 2. Universal Pointwise Bounds (No Regularity)

**Theorem 1.** *Let $f : \mathbb{R} \to \mathbb{R}$ be any function satisfying (AS).*
1. *$0 \le f(0) \le 2$.*
2. *If $f(0) > 0$, then $f(x) \le 2$ for all $x \in \mathbb{R}$.*

*Proof.*
1. Setting $x = y = 0$ in (AS) gives $f(0)^2 - f(0) \le f(0)$, i.e., $f(0)(f(0) - 2) \le 0$. Thus $0 \le f(0) \le 2$.
2. Setting $y = 0$ in (AS) gives $f(x)f(0) - f(0) \le f(x) + f(0) - f(x) = f(0)$, i.e., $f(0)(f(x) - 2) \le 0$. Since $f(0) > 0$, dividing by $f(0)$ gives $f(x) \le 2$. $\square$

---

## 3. Submultiplicative-Shift Theorem and $C^\infty$ Solutions

**Theorem 2.** *Let $h : \mathbb{R} \to (-\infty, 1]$ satisfy $h(x)h(y) \le h(xy)$ for all $x, y \in \mathbb{R}$. Then $f(x) := 1 + h(x)$ satisfies (AS) for all $x, y \in \mathbb{R}$.*

*Proof.* With $g(x) = f(x) - 1 = h(x)$, we have
$$g(x)g(y) + g(x+y) - g(xy) = \big(h(x)h(y) - h(xy)\big) + h(x+y) \le 0 + 1 = 1.$$
By (AS'), $f$ satisfies (AS). $\square$

**Corollary 2.1 (Universal Strip).** *Every arbitrary function $f : \mathbb{R} \to [2 - \sqrt{2}, \sqrt{2}]$ satisfies (AS).*

*Proof.* Set $g(x) = f(x) - 1$. Then $|g(x)| \le \sqrt{2} - 1$ for all $x \in \mathbb{R}$. Hence
$$g(x)g(y) + g(x+y) - g(xy) \le (\sqrt{2}-1)^2 + 2(\sqrt{2}-1) = (3 - 2\sqrt{2}) + (2\sqrt{2} - 2) = 1. \qquad \square$$

**Corollary 2.2 (Two-Parameter Real-Analytic Family).** *For every $a, b \in [0, 1]$, the function*
$$f_{a,b}(x) = 1 + \frac{a + b x^2}{1 + x^2}$$
*satisfies (AS) for all $x, y \in \mathbb{R}$.*

*Proof.* Let $h(x) = \frac{a + b x^2}{1 + x^2}$. Since $a, b \le 1$, we have $a + b x^2 \le 1 + x^2$, so $h(x) \le 1$. Writing $u = x^2 \ge 0$ and $v = y^2 \ge 0$, the condition $h(x)h(y) \le h(xy)$ is equivalent to
$$(a + b uv)(1+u)(1+v) - (a + bu)(a + bv)(1 + uv) \ge 0.$$
Expanding the left-hand side gives the exact identity
$$a(1-a)(1 + uv) + b(1-b)uv(1 + uv) + \big(a(1-b) + b(1-a)uv\big)(u + v).$$
Since $a, b \in [0, 1]$ and $u, v \ge 0$, every term is nonnegative. By Theorem 2, $f_{a,b}$ satisfies (AS). $\square$

Special cases include:
- $f_{0,1}(x) = 1 + \frac{x^2}{1+x^2} = 2 - \frac{1}{1+x^2}$, a $C^\infty$ non-constant bounded solution with $f_{0,1}(0) = 1$.
- $f_{1,0}(x) = 1 + \frac{1}{1+x^2}$, a $C^\infty$ non-constant bounded solution with $f_{1,0}(0) = 2$ (showing the upper bound $2$ in Theorem 1 is attained by a non-constant analytic function).

---

## 4. Continuous Non-Trivial Solutions with $f(0) = 0$

**Theorem 3.** *Both $f(x) = |x|$ and $f(x) = \max(x, 0)$ satisfy (AS) for all $x, y \in \mathbb{R}$.*

*Proof.*
- For $f(x) = |x|$, $|x||y| - |xy| = 0 \le |x| + |y| - |x+y|$ by the triangle inequality.
- For $f(x) = \max(x, 0)$, consider the four sign cases of $(x, y)$:
  1. $x, y \ge 0$: LHS $= xy - xy = 0 = x + y - (x+y) =$ RHS.
  2. $x \ge 0, y < 0$: LHS $= 0 - 0 = 0 \le x - \max(x+y, 0) =$ RHS since $x+y < x$ and $0 \le x$.
  3. $x < 0, y \ge 0$: symmetric to Case 2.
  4. $x < 0, y < 0$: LHS $= -xy < 0 = 0 + 0 - 0 =$ RHS. $\square$

**Theorem 4 (Sharp Clipped Families).** *For any $c \in \mathbb{R}$:*
1. *$h_c(x) = \min(|x|, c)$ satisfies (AS) for all $x, y \in \mathbb{R}$ iff $0 \le c \le 2$.*
2. *$p_c(x) = \min(\max(x, 0), c)$ satisfies (AS) for all $x, y \in \mathbb{R}$ iff $0 \le c \le 2$.*

*Proof.*
*Necessity:* In both cases, evaluating at $(x, y) = (0, 0)$ gives $\min(0, c)^2 - \min(0, c) \le \min(0, c)$, which forces $c \ge 0$ (if $c < 0$, then $c^2 - c \le c$ gives $c(c-2) \le 0$, contradicting $c < 0$). Evaluating at $(x, y) = (c, c)$ gives $c^2 - \min(c^2, c) \le 2c - \min(2c, c) = c$. If $c > 2$, then $c^2 > c$, so $c^2 - c \le c$, contradicting $c > 2$. Hence $0 \le c \le 2$.

*Sufficiency for $h_c$:* First note that $h_c$ is subadditive: if $|x| \le c$ and $|y| \le c$, then $h_c(x+y) \le |x+y| \le |x| + |y| = h_c(x) + h_c(y)$; otherwise at least one of $h_c(x), h_c(y)$ equals $c \ge h_c(x+y)$, and the other is nonnegative. Now fix $x, y \in \mathbb{R}$:
- If $|x|, |y| \le c$:
  - If $|xy| \le c$, LHS $= |xy| - |xy| = 0 \le$ RHS by subadditivity.
  - If $|xy| > c$, we need $|xy| - c \le |x| + |y| - h_c(x+y)$. Since $h_c(x+y) \le c$, it suffices to show $|xy| \le |x| + |y|$, i.e., $(|x|-1)(|y|-1) \le 1$, which holds since $|x|, |y| \in [0, 2]$ implies $|x|-1, |y|-1 \in [-1, 1]$.
- If $|x| \le c < |y|$: we need $c h_c(x) - h_c(xy) \le c + h_c(x) - h_c(x+y)$. Since $h_c(x+y) \le c$, it suffices to show $(c-1) h_c(x) \le h_c(xy)$. If $c \le 1$, the LHS is $\le 0 \le$ RHS. If $1 < c \le 2$, then $|y| > c > 1$, so $|xy| \ge |x|$, hence $h_c(xy) \ge h_c(x) \ge (c-1)h_c(x)$ since $c - 1 \le 1$.
- If $|y| \le c < |x|$: symmetric.
- If $|x|, |y| > c$: we need $c^2 - h_c(xy) \le 2c - h_c(x+y)$. Since $h_c(x+y) \le c$, it suffices to show $c(c-1) \le h_c(xy)$. If $c \le 1$, LHS $\le 0 \le$ RHS. If $1 < c \le 2$, then $|xy| > c^2 > c$, so $h_c(xy) = c \ge c(c-1)$.

*Sufficiency for $p_c$:* For $x, y \ge 0$, $p_c$ coincides with $h_c$. For $x \ge 0, y < 0$, $p_c(y) = p_c(xy) = 0$ and $p_c(x+y) \le p_c(x)$ by monotonicity, so LHS $= 0 \le$ RHS. For $x < 0, y \ge 0$, symmetric. For $x, y < 0$, $p_c(x) = p_c(y) = p_c(x+y) = 0$ and $p_c(xy) \ge 0$, so LHS $= -p_c(xy) \le 0 =$ RHS. $\square$

---

## 5. Exact Sharp Global Range $[-1, 2]$ for Bounded-Below Solutions with $f(0) > 0$

In Fechner (2022/2023), it was proved that for solutions of (AS) with $f(0) \neq 0$ (under mild regularity such as finite limits at $\pm 4$), the global bounds are: from above **$2$ on $\mathbb{R}$**, and from below **$-1$ on $(0, \infty)$** and **$-6$ on $\mathbb{R}$**. (Fechner also established the universal strip $2 - \sqrt{2} \le f(x) \le \sqrt{2}$.)

Here we improve Fechner's global lower bound on $\mathbb{R}$ from **$-6$ to $-1$**—with *no* continuity, differentiability, measurability, or limit assumption beyond boundedness below—and show that the resulting global range **$[-1, 2]$** is **exact and simultaneously attained**.

**Theorem 5 (Exponential Blowup Below $-1$).** *Let $f : \mathbb{R} \to \mathbb{R}$ satisfy (AS) with $f(0) > 0$. If there exists $x_0 \in \mathbb{R}$ with $f(x_0) < -1$, then setting $\varepsilon := -1 - f(x_0) > 0$, we have*
$$f(2^n x_0) \le -1 - 3^n \varepsilon \qquad \text{for all } n \in \mathbb{N}.$$

*Proof.* By induction on $n$. For $n = 0$, $f(x_0) = -1 - \varepsilon$. Assuming $f(2^k x_0) \le -1 - 3^k \varepsilon$, set $t = 2^k x_0$ in (AS) with $(x, y) = (t, t)$:
$$f(t)^2 - f(t^2) \le 2f(t) - f(2t) \implies f(2t) \le f(t^2) - (f(t) - 1)^2 + 1.$$
By Theorem 1, $f(t^2) \le 2$. Writing $f(t) = -1 - s$ with $s \ge 3^k \varepsilon > 0$, we obtain
$$f(2t) \le 3 - (-2 - s)^2 = -1 - 4s - s^2 \le -1 - 3s \le -1 - 3^{k+1} \varepsilon. \qquad \square$$

**Corollary 5.1 (Exact Global Range).** *Every bounded-below solution $f : \mathbb{R} \to \mathbb{R}$ of (AS) with $f(0) > 0$ satisfies*
$$-1 \le f(x) \le 2 \qquad \text{for all } x \in \mathbb{R}.$$

*Proof.* The upper bound is Theorem 1. If $f(x_0) < -1$, Theorem 5 yields $f(2^n x_0) \le -1 - 3^n \varepsilon \to -\infty$, contradicting boundedness below. $\square$

**Theorem 6 (Sharpness — Extremal Step Family).** *For any $a \in \mathbb{R}$, the step function*
$$f_a(x) := \begin{cases} a & \text{if } x < 0, \\ 2 & \text{if } x \ge 0 \end{cases}$$
*satisfies (AS) for all $x, y \in \mathbb{R}$ if and only if $-1 \le a \le 2$. In particular, $f_{-1}$ simultaneously attains both sharp bounds $-1$ and $2$.*

*Proof.*
*Necessity:* Evaluating at $(x, y) = (-1, -1)$ gives $a^2 - 2 \le 2a - a = a$, i.e., $(a + 1)(a - 2) \le 0$, so $-1 \le a \le 2$.

*Sufficiency:* Check the four sign cases of $(x, y)$:
1. $x \ge 0, y \ge 0$: LHS $= 4 - 2 = 2 = 2 + 2 - 2 =$ RHS.
2. $x < 0, y < 0$: $xy > 0, x+y < 0$, so LHS $= a^2 - 2 \le a = a + a - a =$ RHS since $(a+1)(a-2) \le 0$.
3. $x < 0, y \ge 0$: if $y = 0$, LHS $= 2a - 2 \le 2 = a + 2 - a =$ RHS since $a \le 2$. If $y > 0$, then $xy < 0$, so LHS $= 2a - a = a \le a + 2 - f_a(x+y) =$ RHS since $f_a(x+y) \le 2$.
4. $x \ge 0, y < 0$: symmetric to Case 3. $\square$

**Corollary 5.2 (Half-Line Hypothesis Suffices).** *Let $f : \mathbb{R} \to \mathbb{R}$ satisfy (AS) with $f(0) > 0$. If $f$ is bounded below **only on $(0, \infty)$** (with no assumption whatsoever on $(-\infty, 0)$), then*
$$-1 \le f(x) \le 2 \qquad \text{for all } x \in \mathbb{R}.$$

*Proof.* For any $t > 0$, the doubling orbit $2^n t$ stays in $(0, \infty)$, so Theorem 5 forces $f(t) \ge -1$ for all $t > 0$. Next, suppose for contradiction that $f(x) < -1$ for some $x < 0$, and set $\varepsilon := -1 - f(x) > 0$. Choose $n \in \mathbb{N}$ large enough that $2^n > -x$ and $3^n \varepsilon > 3 + \varepsilon$. Since $2^n + x > 0$, we have $f(2^n + x) \ge -1$; since $f(2^n) \le 2$ and $f(x) < 0$, we have $f(2^n)f(x) \ge 2f(x)$. Evaluating (AS) at $(2^n, x)$ yields
$$2f(x) - f(2^n x) \le f(2^n)f(x) - f(2^n x) \le f(2^n) + f(x) - f(2^n + x) \le 2 + f(x) + 1 = f(x) + 3,$$
so $-f(2^n x) \le 3 - f(x) = 4 + \varepsilon$. On the other hand, Theorem 5 gives $-f(2^n x) \ge 1 + 3^n \varepsilon > 4 + \varepsilon$, a contradiction. $\square$

**Corollary 5.3 (Eventual-Tail Hypothesis Suffices).** *Let $f : \mathbb{R} \to \mathbb{R}$ satisfy (AS) with $f(0) > 0$. It suffices that $f$ is bounded below **only on $[a, \infty)$ for some arbitrary $a \in \mathbb{R}$** (equivalently, $\liminf_{x \to +\infty} f(x) > -\infty$, with no assumption whatsoever on $(-\infty, a)$). Then*
$$-1 \le f(x) \le 2 \qquad \text{for all } x \in \mathbb{R}.$$

*Proof.* For any $t > 0$, choosing $n$ large enough that $2^n t \ge a$ and $3^n \varepsilon > -1 - L$ yields a contradiction if $f(t) < -1$, so $f(t) \ge -1$ for all $t > 0$. Corollary 5.2 then gives $-1 \le f(x) \le 2$ for all $x \in \mathbb{R}$. $\square$

**Theorem 8 (Rigid Attainment of $-1$ and Rational Exclusion on $\mathbb{Q}_{>0}$).** *Under the hypothesis of Corollary 5.3:*
1. *If $f(x_0) = -1$ for some $x_0 \in \mathbb{R}$, then for every integer $m \ge 1$,*
   $$f(m x_0) = -1 \qquad \text{and} \qquad f(m x_0^2) = 2.$$
2. *Consequently, **$f(p/q) > -1$ for every positive rational $p/q \in \mathbb{Q}_{>0}$**.*

*Proof.*
1. By induction on $m \ge 1$. For $m = 1$, evaluating (AS) at $(x_0, x_0)$ yields $1 - f(x_0^2) \le -2 - f(2x_0) \le -1$, so $f(x_0^2) \ge 2$; since $f \le 2$, we have $f(x_0^2) = 2$. For the inductive step from $k$ to $k+1$, evaluating (AS) at $(k x_0, x_0)$ gives $1 - f(k x_0^2) \le -2 - f((k+1)x_0)$, which with $f(k x_0^2) \le 2$ and $f((k+1)x_0) \ge -1$ forces $f((k+1)x_0) = -1$. Then evaluating at $((k+1)x_0, x_0)$ similarly forces $f((k+1)x_0^2) = 2$.
2. If $f(p/q) = -1$ with integers $p, q \ge 1$, part 1 applied to $m = p^2$ and $m = pq$ yields
   $$-1 = f\!\left(p^2 \cdot \frac{p}{q}\right) = f\!\left(\frac{p^3}{q}\right) = f\!\left(pq \cdot \frac{p^2}{q^2}\right) = 2,$$
   a contradiction. $\square$

**Theorem 7 (Unconditional Hyperbola & Pointwise Bounds).** *Let $f : \mathbb{R} \to \mathbb{R}$ be any solution of (AS) (with no regularity and no boundedness assumptions).*
1. *$0 \le f(2) \le 2$.*
2. *For every $x \in \mathbb{R} \setminus \{1\}$, $(f(x) - 1)\!\left(f\!\left(\frac{x}{x-1}\right) - 1\right) \le 1$.*
3. *If $f(0) > 0$, then $0 \le f(1) \le 2$.*

*Proof.*
1. At $(x, y) = (2, 2)$, $xy = x + y = 4$, so $f(4)$ cancels and (AS) reduces to $f(2)^2 \le 2f(2)$, i.e., $0 \le f(2) \le 2$.
2. For $x \neq 1$, $y := \frac{x}{x-1}$ satisfies $xy = x + y$, so $f(xy)$ cancels and (AS) reduces to $f(x)f(y) \le f(x) + f(y)$, i.e., $(f(x)-1)(f(y)-1) \le 1$.
3. At $(x, y) = (1, 1)$, (AS) gives $f(1)^2 - f(1) \le 2f(1) - f(2) \le 2f(1)$ (by part 1), so $f(1)^2 \le 3f(1)$, forcing $f(1) \ge 0$; Theorem 1 gives $f(1) \le 2$. $\square$

---

## 6. Lean 4 Formal Verification & Novelty Assessment

Every theorem in Sections 2–5 (Theorems 1–6, Corollaries 2.1, 2.2, 5.1, and the equivalent shifted formulation) is formalized in [AlzerSalinas.lean](file:///C:/Users/lazyd/.gemini/antigravity/scratch/alzer-salinas-inequality/lean/AlzerSalinas.lean) using Lean `v4.37.1` and Mathlib `v4.37.1`, with no `sorry`, no `admit`, and no custom axioms (only `[propext, Classical.choice, Quot.sound]`).

**Attribution and honest novelty assessment:**
- **Already established by Fechner (2022/2023) (independently reproved & Lean-verified here):**
  - Upper bound $f(x) \le 2$ on $\mathbb{R}$ when $f(0) > 0$.
  - Universal strip: every arbitrary function $f : \mathbb{R} \to [2 - \sqrt{2}, \sqrt{2}]$ satisfies (AS).
  - Lower bound $f(x) \ge -1$ on $(0, \infty)$ when $f(0) > 0$.
- **New improvement over Fechner (2022/2023) (high confidence):**
  - Fechner's reported global lower bound on $\mathbb{R}$ is **$-6$** (under mild regularity such as finite limits at $\pm 4$). Our Theorem 5 and Corollary 5.1 improve this on $(-\infty, 0)$ all the way to **$-1$ on all of $\mathbb{R}$** for *every* bounded-below solution with $f(0) > 0$ (no regularity assumed).
  - Theorem 6 proves **exact sharpness** of $[-1, 2]$ via the step family $f_a(x) = a$ ($x < 0$), $2$ ($x \ge 0$), which satisfies (AS) iff $-1 \le a \le 2$.
- **Additional verified families (medium–high confidence):**
  - The submultiplicative-shift criterion and the two-parameter real-analytic family $f_{a,b}(x) = 1 + \frac{a+bx^2}{1+x^2}$ ($a, b \in [0, 1]$), as well as the sharp clipped families $\min(|x|, c)$ and $\min(\max(x,0), c)$ iff $c \in [0, 2]$, do not appear in any indexed excerpt we located.
- **Caveat:** Springer's full PDFs for Alzer–Salinas (2020) and Fechner (2022/2023) were bot-gated during this session, so literature comparisons rely on public abstracts, metadata, and indexed excerpts (OpenAlex, Semantic Scholar, Crossref, DNB, `lodz.pl`, zbMATH) checked through December 22, 2026.

**Open question remaining:** Does there exist a (necessarily discontinuous or unbounded-below) solution $f : \mathbb{R} \to \mathbb{R}$ of (AS) with $f(0) > 0$ that takes a value strictly below $-1$?
