# Sharp Global Bounds and Rational Exclusion for the Alzer–Salinas Functional Inequality

**Author:** Aayush Kumar  
**Date:** December 23, 2026  
**Formal Verification:** Lean `v4.37.1` with Mathlib `v4.37.1` (zero `sorry`, zero custom axioms)  

**Primary Sources:**
- H. Alzer and L. C. Salinas, *On the Functional Inequality $f(x)f(y)-f(xy)\le f(x)+f(y)-f(x+y)$*, Comput. Methods Funct. Theory **20** (2020), 623–627. DOI: `10.1007/s40315-020-00327-8`.
- W. Fechner, *On a Functional Inequality of Alzer and Salinas*, Comput. Methods Funct. Theory **23** (2023), 557–562 (online 2022). DOI: `10.1007/s40315-022-00473-1`.

---

## Abstract

We investigate the Alzer–Salinas functional inequality
$$f(x)f(y) - f(xy) \le f(x) + f(y) - f(x+y) \qquad (x, y \in \mathbb{R}) \tag{AS}$$
for real-valued functions $f : \mathbb{R} \to \mathbb{R}$. Alzer and Salinas (2020) classified solutions assuming differentiability at $0$ together with global convexity or concavity. Fechner (2022/2023) proved that when $f(0) = 0$ and $f$ is differentiable at $0$, either $f \equiv 0$ or $f = \mathrm{id}$; and when $f(0) \neq 0$ (under mild regularity such as finite limits at $\pm 4$), $f$ is bounded above by $2$ on $\mathbb{R}$, bounded below by $-1$ on $(0, \infty)$, and bounded below by **$-6$ on $\mathbb{R}$**. Fechner also established the universal strip $2 - \sqrt{2} \le f(x) \le \sqrt{2}$.

Our main contribution improves Fechner's global lower bound on $\mathbb{R}$ from **$-6$ to the exact sharp constant $-1$**, under a strictly weaker hypothesis requiring **no continuity, differentiability, or limit assumption** beyond boundedness below on some right half-line $[a, \infty)$:

1. **Doubling-Orbit Blowup Lemma:** If $f(0) > 0$ and $f(x_0) < -1$, then $f(2^n x_0) \le -1 - 3^n(-1 - f(x_0))$ for all $n \in \mathbb{N}$.
2. **Eventual-Tail Sharp Global Range (Theorem 1):** If $f(0) > 0$ and $f$ is bounded below on $[a, \infty)$ for some arbitrary $a \in \mathbb{R}$, then $-1 \le f(x) \le 2$ for all $x \in \mathbb{R}$.
3. **Sharpness (Theorem 2):** The step family $f_a(x) = a$ ($x < 0$), $2$ ($x \ge 0$) satisfies (AS) on $\mathbb{R}$ if and only if $-1 \le a \le 2$. In particular, $f_{-1}$ simultaneously attains both $-1$ and $2$.
4. **Rigid Attainment and Rational Exclusion (Theorem 3):** Under the same tail-boundedness hypothesis, $f(x_0) = -1$ forces $f(m x_0) = -1$ and $f(m x_0^2) = 2$ for every integer $m \ge 1$. Consequently, $f(p/q) > -1$ for every positive rational $p/q \in \mathbb{Q}_{>0}$.

We also record concise, self-contained unconditional bounds ($0 \le f(2) \le 2$, the hyperbola inequality $(f(x)-1)(f(\frac{x}{x-1})-1) \le 1$, and $0 \le f(1) \le 2$ when $f(0) > 0$) and explicit solution families illustrating the necessity of differentiability at $0$ and the richness of bounded real-analytic solutions. Every theorem in this note is formally verified in Lean 4 + Mathlib.

---

## 1. Introduction and Reformulation

The inequality (AS) compares the multiplicative defect $f(x)f(y) - f(xy)$ with the additive defect $f(x) + f(y) - f(x+y)$. A search across OpenAlex, Semantic Scholar, and Crossref through December 22, 2026 shows only one citing paper for Alzer–Salinas (2020)—namely Fechner (2022/2023)—and zero citing papers for Fechner (2022/2023).

Writing $g(x) := f(x) - 1$, expanding (AS), and canceling $g(x) + g(y) + 1$ yields the equivalent shifted form:
$$g(x)g(y) + g(x+y) - g(xy) \le 1 \qquad (x, y \in \mathbb{R}). \tag{AS'}$$

---

## 2. Preliminaries and Unconditional Bounds

The upper bound $f(x) \le 2$ when $f(0) > 0$ is already established in Fechner (2022/2023); we include the two-line proof for completeness.

**Proposition 1 (Bounds at $0$ and Upper Bound).** *Let $f : \mathbb{R} \to \mathbb{R}$ satisfy (AS).*
1. *$0 \le f(0) \le 2$.*
2. *If $f(0) > 0$, then $f(x) \le 2$ for all $x \in \mathbb{R}$.*

*Proof.* Setting $x = y = 0$ gives $f(0)(f(0) - 2) \le 0$, so $0 \le f(0) \le 2$. Setting $y = 0$ gives $f(0)(f(x) - 2) \le 0$; if $f(0) > 0$, dividing by $f(0)$ gives $f(x) \le 2$. $\square$

**Proposition 2 (Unconditional Hyperbola and Pointwise Bounds).** *Let $f : \mathbb{R} \to \mathbb{R}$ be any solution of (AS).*
1. *$0 \le f(2) \le 2$.*
2. *For every $x \in \mathbb{R} \setminus \{1\}$, $(f(x) - 1)\!\left(f\!\left(\frac{x}{x-1}\right) - 1\right) \le 1$.*
3. *If $f(0) > 0$, then $0 \le f(1) \le 2$.*

*Proof.*
1. At $(x, y) = (2, 2)$, $xy = x + y = 4$, so $f(4)$ cancels and (AS) reduces to $f(2)^2 \le 2f(2)$.
2. For $x \neq 1$, $y := \frac{x}{x-1}$ satisfies $xy = x + y$, so $f(xy)$ cancels and (AS) reduces to $(f(x)-1)(f(y)-1) \le 1$.
3. At $(x, y) = (1, 1)$, (AS) gives $f(1)^2 - f(1) \le 2f(1) - f(2) \le 2f(1)$ by part 1, forcing $f(1) \ge 0$; Proposition 1 gives $f(1) \le 2$. $\square$

---

## 3. Main Results: Sharp Global Range `[-1, 2]` and Rational Exclusion

**Lemma 1 (Doubling-Orbit Blowup).** *Let $f : \mathbb{R} \to \mathbb{R}$ satisfy (AS) with $f(0) > 0$. If $f(x_0) < -1$ for some $x_0 \in \mathbb{R}$, then setting $\varepsilon := -1 - f(x_0) > 0$,*
$$f(2^n x_0) \le -1 - 3^n \varepsilon \qquad \text{for all } n \in \mathbb{N}.$$

*Proof.* By induction on $n$. The base case $n = 0$ holds with equality. Assuming $f(t) \le -1 - 3^k \varepsilon$ for $t = 2^k x_0$, write $f(t) = -1 - s$ with $s \ge 3^k \varepsilon > 0$. Evaluating (AS) at $(t, t)$ and using $f(t^2) \le 2$ (Proposition 1) gives
$$f(2t) \le f(t^2) - f(t)^2 + 2f(t) \le 2 - (1 + s)^2 - 2(1 + s) = -1 - 4s - s^2 \le -1 - 3s \le -1 - 3^{k+1}\varepsilon. \qquad \square$$

**Theorem 1 (Eventual-Tail Sharp Global Range).** *Let $f : \mathbb{R} \to \mathbb{R}$ satisfy (AS) with $f(0) > 0$. If there exist $a, L \in \mathbb{R}$ such that $f(x) \ge L$ for all $x \ge a$ (equivalently $\liminf_{x \to +\infty} f(x) > -\infty$, with no assumption whatsoever on $(-\infty, a)$), then*
$$-1 \le f(x) \le 2 \qquad \text{for all } x \in \mathbb{R}.$$

*Proof.* The upper bound is Proposition 1.

*Step 1 ($x > 0$):* Suppose $f(t) < -1$ for some $t > 0$, and set $\varepsilon := -1 - f(t) > 0$. Choose $n \in \mathbb{N}$ large enough that $2^n t \ge a$ and $3^n \varepsilon > -1 - L$ (using $n \le 2^n$ and $n \le 3^n$). Then Lemma 1 gives $L \le f(2^n t) \le -1 - 3^n \varepsilon < L$, a contradiction. Thus $f(t) \ge -1$ for all $t > 0$.

*Step 2 ($x \le 0$):* For $x = 0$, $f(0) > 0 > -1$. For $x < 0$, suppose $f(x) < -1$ and set $\varepsilon := -1 - f(x) > 0$. Choose $n \in \mathbb{N}$ such that $2^n > -x$ and $3^n \varepsilon > 3 + \varepsilon$. Since $2^n + x > 0$, Step 1 gives $f(2^n + x) \ge -1$. Since $f(2^n) \le 2$ and $f(x) < 0$, we have $f(2^n)f(x) \ge 2f(x)$. Evaluating (AS) at $(2^n, x)$ yields
$$2f(x) - f(2^n x) \le f(2^n)f(x) - f(2^n x) \le f(2^n) + f(x) - f(2^n + x) \le 2 + f(x) + 1 = f(x) + 3,$$
so $-f(2^n x) \le 3 - f(x) = 4 + \varepsilon$. By Lemma 1, $-f(2^n x) \ge 1 + 3^n \varepsilon > 4 + \varepsilon$, a contradiction. $\square$

**Theorem 2 (Exact Sharpness — Extremal Step Family).** *For any $a \in \mathbb{R}$, the step function*
$$f_a(x) := \begin{cases} a & \text{if } x < 0, \\ 2 & \text{if } x \ge 0 \end{cases}$$
*satisfies (AS) for all $x, y \in \mathbb{R}$ if and only if $-1 \le a \le 2$. In particular, $f_{-1}$ simultaneously attains both sharp bounds $-1$ and $2$.*

*Proof.* At $(x, y) = (-1, -1)$, (AS) yields $a^2 - 2 \le 2a - a = a$, i.e., $(a + 1)(a - 2) \le 0$, so $-1 \le a \le 2$. Conversely, assume $-1 \le a \le 2$ and check the four sign cases of $(x, y)$:
1. $x \ge 0, y \ge 0$: LHS $= 4 - 2 = 2 = 2 + 2 - 2 =$ RHS.
2. $x < 0, y < 0$: $xy > 0$ and $x + y < 0$, so LHS $= a^2 - 2 \le a = a + a - a =$ RHS.
3. $x < 0, y \ge 0$: if $y = 0$, LHS $= 2a - 2 \le 2 = a + 2 - a =$ RHS; if $y > 0$, $xy < 0$, so LHS $= 2a - a = a \le a + 2 - f_a(x+y) =$ RHS since $f_a(x+y) \le 2$.
4. $x \ge 0, y < 0$: symmetric to Case 3. $\square$

**Theorem 3 (Rigid Attainment of $-1$ and Rational Exclusion on $\mathbb{Q}_{>0}$).** *Assume $f$ satisfies (AS) with $f(0) > 0$ and is bounded below on some $[a, \infty)$.*
1. *If $f(x_0) = -1$ for some $x_0 \in \mathbb{R}$, then for every integer $m \ge 1$,*
   $$f(m x_0) = -1 \qquad \text{and} \qquad f(m x_0^2) = 2.$$
2. *Consequently, $f(p/q) > -1$ for all positive integers $p, q \ge 1$.*

*Proof.* By Theorem 1, $-1 \le f(t) \le 2$ for all $t \in \mathbb{R}$.
1. Induct on $m \ge 1$. For $m = 1$, evaluating (AS) at $(x_0, x_0)$ yields $1 - f(x_0^2) \le -2 - f(2x_0) \le -1$, so $f(x_0^2) = 2$. Assuming $f(k x_0) = -1$, evaluating (AS) at $(k x_0, x_0)$ gives $1 - f(k x_0^2) \le -2 - f((k+1)x_0)$, which with $f(k x_0^2) \le 2$ and $f((k+1)x_0) \ge -1$ forces $f((k+1)x_0) = -1$. Evaluating next at $((k+1)x_0, x_0)$ similarly forces $f((k+1)x_0^2) = 2$.
2. If $f(p/q) = -1$ with $p, q \ge 1$, applying part 1 with $m = p^2$ and $m = pq$ yields
   $$-1 = f\!\left(p^2 \cdot \frac{p}{q}\right) = f\!\left(\frac{p^3}{q}\right) = f\!\left(pq \cdot \frac{p^2}{q^2}\right) = 2,$$
   a contradiction. $\square$

---

## 4. Explicit Solution Families

**Proposition 3 (Submultiplicative-Shift Criterion and Real-Analytic Family).** *If $h : \mathbb{R} \to (-\infty, 1]$ satisfies $h(x)h(y) \le h(xy)$ for all $x, y \in \mathbb{R}$, then $f(x) = 1 + h(x)$ satisfies (AS). In particular:*
1. *(Fechner 2022/2023) Every arbitrary function $f : \mathbb{R} \to [1 - M, 1 + M]$ with $M \ge 0$ and $M^2 + 2M \le 1$ (e.g., $M = \sqrt{2} - 1$) satisfies (AS).*
2. *For all $a, b \in [0, 1]$, the bounded real-analytic function*
   $$f_{a,b}(x) = 1 + \frac{a + b x^2}{1 + x^2}$$
   *satisfies (AS) on $\mathbb{R}$, with $f_{a,b}(0) = 1 + a \in [1, 2]$ and $\lim_{|x|\to\infty} f_{a,b}(x) = 1 + b$. In particular, $f_{1,0}(x) = 1 + \frac{1}{1+x^2}$ is non-constant, real-analytic, and attains the sharp upper bound $2$ at $x = 0$.*

*Proof.* Under (AS'), $h(x)h(y) + h(x+y) - h(xy) \le 0 + 1 = 1$. For (1), $|f(t) - 1| \le M$ yields $(f(x)-1)(f(y)-1) + (f(x+y)-1) - (f(xy)-1) \le M^2 + 2M \le 1$. For (2), $h(x) = \frac{a+bx^2}{1+x^2} \le 1$ satisfies $h(x)h(y) \le h(xy)$ because, writing $u = x^2 \ge 0$ and $v = y^2 \ge 0$,
$$(a+buv)(1+u)(1+v) - (a+bu)(a+bv)(1+uv) = a(1-a)(1+uv) + b(1-b)uv(1+uv) + \bigl(a(1-b)+b(1-a)uv\bigr)(u+v) \ge 0. \qquad \square$$

**Proposition 4 (Continuous Non-Trivial Solutions with $f(0) = 0$).**
1. *Both $|x|$ and $\max(x, 0)$ satisfy (AS), showing differentiability at $0$ is indispensable in Alzer–Salinas (2020) and Fechner (2022/2023).*
2. *For any $c \in \mathbb{R}$, both $\min(|x|, c)$ and $\min(\max(x, 0), c)$ satisfy (AS) on $\mathbb{R}$ if and only if $0 \le c \le 2$.*

*(Complete case-by-case proofs are formalized in [`lean/AlzerSalinas/Families.lean`](../lean/AlzerSalinas/Families.lean).)*

---

## 5. Formal Verification, Attribution, and Open Questions

All definitions, lemmas, propositions, and theorems above are formalized across three modular Lean 4 files (`Defs.lean`, `GlobalBounds.lean`, `Families.lean`) targeting Lean `v4.37.1` and Mathlib `v4.37.1`, with zero `sorry`, zero `admit`, and only the three standard axioms `[propext, Classical.choice, Quot.sound]`.

**Attribution caveat:** Because Springer's full PDFs for Alzer–Salinas (2020) and Fechner (2022/2023) were bot-gated during this research session, comparisons with prior work rely on public abstracts, metadata, and indexed excerpts (OpenAlex, Semantic Scholar, Crossref, DNB, `lodz.pl`, zbMATH) checked through December 22, 2026. The upper bound $2$, the universal strip $[2-\sqrt{2}, \sqrt{2}]$, and the lower bound $-1$ on $(0, \infty)$ (along with $-6$ on $\mathbb{R}$ under mild regularity) are explicitly credited to Fechner (2022/2023).

**Open questions for future work:**
1. Can the eventual-tail boundedness assumption in Theorem 1 be removed completely, or does there exist a (necessarily discontinuous and unbounded-below) solution of (AS) with $f(0) > 0$ taking a value below $-1$?
2. Under the hypotheses of Theorem 1, can $f(x_0) = -1$ occur at any *irrational* $x_0 > 0$, or is $f(x) > -1$ on all of $(0, \infty)$?
