# An Elementary Proof of Erdős Problem #1101 (Part 2): Sub-Exponential Good Sequences

[![Palomar Registry](https://img.shields.io/badge/Palomar-PALOMAR--2026--12--05--000020-brightgreen)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000020&version=1)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24852844.svg)](https://doi.org/10.5281/zenodo.24852844)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](LICENSE)

## Abstract & Main Theorem

Let $`u = (u_0 < u_1 < u_2 < \cdots)`$ be a strictly increasing sequence of pairwise coprime positive integers with convergent reciprocal sum $`\sum_{n=0}^{\infty} 1/u_n < \infty`$, and let $`A_u = (a_0 < a_1 < a_2 < \cdots)`$ be the strictly increasing sequence of all natural numbers divisible by no $`u_i`$. For each integer $`x`$, define the product threshold

```math
t_u(x) := \sup\Bigl\{k \in \mathbb{N} : \prod_{i=0}^{k-1} u_i \le x\Bigr\}.
```

Following Erdős ([erdosproblems.com/1101](https://www.erdosproblems.com/1101)), we say that $`u`$ is **good** (`IsGood u`) if for every $`\varepsilon > 0`$ and all sufficiently large $`x`$, every gap between consecutive elements of $`A_u`$ below $`x`$ satisfies

```math
a_k < x \implies a_{k+1} - a_k < (1 + \varepsilon)\, t_u(x) \prod_{i=0}^{\infty} \left(1 - \frac{1}{u_i}\right)^{-1}.
```

Erdős Problem #1101 asks how slowly a good sequence can grow: Part 1 conjectures that no good sequence has polynomial growth, while **Part 2** asks whether there exists a good sequence with **sub-exponential growth**, i.e., $`\log u_n = o(n)`$ as $`n \to \infty`$.

We give an **independent, completely elementary, unconditional proof of Erdős Problem #1101, Part 2**, constructing a good sequence of primes satisfying the stronger growth bound

```math
\log u_n \le \bigl(\sqrt{2n} + 5\bigr)\log 16 = O\bigl(\sqrt{n}\bigr) = o(n).
```

The proof requires **no Prime Number Theorem**, **no analytic number theory beyond elementary Chebyshev bounds**, and **no measure theory or infinite product spaces**. It combines:

1. Elementary Chebyshev prime counting bounds in base-$`16`$ blocks $`[16^{b+4}, 16^{b+5})`$, where all $`\log 2`$ factors cancel algebraically;
2. A deterministic prefix truncation with exact modular periodicity mod $`P_s = \prod_{i < s} u_i`$ via Euler's totient function;
3. A single-block falling-factorial hit probability bound combined with an exact finite inductive generating-function identity and saddle-point evaluation;
4. A purely finitary **Method of Conditional Expectations** over finite-horizon cylinder events to extract a deterministic sequence avoiding every bad event simultaneously.

Every step of the proof is formally verified in **Lean 4 (`v4.36.0`)** with **Mathlib (`v4.36.0`)**, with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero compiler warnings** (`lake --wfail build`), no heartbeat or recursion-depth overrides, and strictly the three standard axioms `[propext, Classical.choice, Quot.sound]`.

### Headline Formalized Theorems

| Theorem | Module | Mathematical Statement |
| :--- | :--- | :--- |
| `Erdos1101.erdos_1101.parts.ii` | [`Main.lean`](Erdos1101/Main.lean) | **Erdős Problem #1101, Part 2 (verbatim target):** `∃ u, IsGood u ∧ (fun n => Real.log (u n : ℝ)) =o[atTop] (fun n => (n : ℝ))`. |
| `Erdos1101.chebyshev_block_prime_bound` | [`ChebyshevPrimes.lean`](Erdos1101/ChebyshevPrimes.lean) | For every $`b \in \mathbb{N}`$, the prime pool $`\mathcal{P}_b = \{p \text{ prime} : 16^{b+4} \le p < 16^{b+5}\}`$ satisfies $`16^{b+4} \le (b + 4)\,\lvert\mathcal{P}_b\rvert`$. |
| `Erdos1101.exists_avoiding_all` | [`ConditionalExpectation.lean`](Erdos1101/ConditionalExpectation.lean) | Finite-dependency Method of Conditional Expectations: any family of finite-horizon events with unconditional union bound $`< 1`$ is avoided by a deterministic infinite configuration. |
| `Erdos1101.single_block_hit_prob_le` | [`GeneratingFunction.lean`](Erdos1101/GeneratingFunction.lean) | Uniform single-block hitting probability bound via falling factorials and the Chebyshev prime-pool estimate. |
| `Erdos1101.sum_cVal_mul_pow` | [`GeneratingFunction.lean`](Erdos1101/GeneratingFunction.lean) | Exact finite generating-function identity for fiber-weighted sums over all assignments $`f : Z \to I`$. |
| `Erdos1101.prod_genfun_le` | [`GeneratingFunction.lean`](Erdos1101/GeneratingFunction.lean) | Saddle-point evaluation at $`\zeta = 16^{k(R-1)}`$ matching $`(\prod_{i < R} B_i)^{-1}`$. |
| `Erdos1101.exists_uncovered_card_ge` | [`GapBound.lean`](Erdos1101/GapBound.lean) | Deterministic prefix truncation guaranteeing at least $`R = t + \lfloor t / (4(m+1)) \rfloor + 1`$ uncovered integers in $`[y+1, y+L]`$. |
| `Erdos1101.exists_condProb_BadEvent_le` | [`GapBound.lean`](Erdos1101/GapBound.lean) | Uniform conditional bad-event bound $`\Pr[B_{m,t} \mid \text{prefix}] \le 2^{-t}`$ for all $`t \ge t_0(m)`$. |

---

## Context of Erdős Problem #1101

Given a pairwise coprime sequence $`u = (u_0 < u_1 < \cdots)`$ with $`\sum_i 1/u_i < \infty`$, the sifted set

```math
A_u := \{a \in \mathbb{N} : \forall i \in \mathbb{N},\; u_i \nmid a\}
```

has positive natural density equal to the convergent Euler-type product

```math
D(u) := \prod_{i=0}^{\infty} \left(1 - \frac{1}{u_i}\right) > 0.
```

An interval of length $`L`$ therefore contains approximately $`L \cdot D(u)`$ elements of $`A_u`$ on average. On the other hand, near $`x`$, the Chinese Remainder Theorem allows any $`t_u(x)`$ distinct moduli $`u_0, \dots, u_{t_u(x)-1}`$ to cover $`t_u(x)`$ consecutive elements that survive the smaller moduli—roughly $`t_u(x) / D(u)`$ consecutive integers in total. Thus $`t_u(x) D(u)^{-1}`$ is the natural threshold for maximal gaps in $`A_u \cap [1, x]`$.

Erdős asked for the slowest possible growth rate of a good sequence $`u`$:
- **Part 1 (Polynomial growth):** Does there exist a good sequence with $`u_n = O(n^k)`$ for some $`k`$? (Conjectured **no**.)
- **Part 2 (Sub-exponential growth):** Does there exist a good sequence with $`\log u_n = o(n)`$? (Conjectured **yes**; an earlier informal resolution with $`u_n = \exp((1 + o(1))\sqrt{n})`$ was posted on the [Erdős Problems #1101 discussion thread](https://www.erdosproblems.com/forum/thread/1101) in April 2026, and this repository provides an independent elementary proof and full Lean 4 formalization.)

### Why Base-16 Prime Blocks Work

To beat exponential growth $`u_n \approx c^n`$ down to $`\log u_n = O(\sqrt{n})`$, we place $`M_b = b + 4`$ primes in each exponential shell $`[16^{b+4}, 16^{b+5})`$. Because block $`b`$ starts at index $`\text{blockStart}(b) = \sum_{j < b}(j + 4) = b(b+7)/2`$, the block index $`b(i)`$ of the $`i`$-th term satisfies $`b(i) \approx \sqrt{2i}`$, immediately giving

```math
B_i := 16^{b(i) + 4} \le u_i < 16 B_i, \qquad \log u_i = O(\sqrt{i}).
```

Simultaneously, this block geometry gives two decisive advantages in the gap analysis:
- Every index $`i`$ has a **deterministic** magnitude envelope $`[B_i, 16 B_i)`$ independent of the random prime choices, so $`x < X_t := \prod_{i=0}^{t} (16 B_i)`$ whenever $`t_u(x) = t`$.
- In a window of length $`L \approx (1 + \varepsilon/2) t / D_0`$, the primes from blocks $`b < b_{\text{cut}}(t) = \lfloor \log_{16}(3t) \rfloor`$ leave at least $`R \approx (1 + \varepsilon/4) t`$ uncovered elements $`Z(y)`$. Because every prime in blocks $`b \ge b_{\text{cut}}(t)`$ exceeds $`3t \ge L`$, each such prime can divide **at most one** element of $`Z(y)`$. Covering all $`R`$ elements of $`Z(y)`$ therefore requires $`R`$ distinct prime hits from blocks $`b \ge b_{\text{cut}}(t)`$, whose joint probability decays like $`(\prod_{i=0}^{R-1} B_i)^{-1}`$. After union-bounding over $`y \in [1, X_t)`$, the prefix product $`\prod_{i=0}^{t} B_i`$ cancels, leaving a residual denominator

```math
\prod_{i=t+1}^{R-1} B_i \ge 16^{\Omega(\varepsilon t^{3/2})},
```

which overwhelms the factorial and logarithmic factors $`R!\, (4 H_t)^R = 16^{O(t \log t)}`$ by an exponential margin.

---

## Complete Elementary Proof

We follow the exact conventions and inequalities formalized in the Lean 4 codebase.

### Step 1. Elementary Chebyshev Prime Count in Base-16 Blocks

For each $`b \in \mathbb{N}`$, set $`k := b + 4 \ge 4`$ and define the prime pool

```math
\mathcal{P}_b := \{p \in \mathbb{N} : p \text{ is prime and } 16^k \le p < 16^{k+1}\}.
```

Since neither $`16^k`$ nor $`16^{k+1}`$ is prime, $`N_b := |\mathcal{P}_b| = \pi(16^{k+1}) - \pi(16^k)`$. From Chebyshev's elementary binomial-coefficient bounds on the prime counting function (available in Mathlib's `Mathlib.NumberTheory.Chebyshev`),

```math
\pi(n) \ge \frac{n \log 2}{\log n} \quad (n \ge 4), \qquad \pi(x) \le \frac{\log 4 \cdot x}{\log \sqrt{x}} + \sqrt{x} \quad (x > 1).
```

Evaluating at $`n = 16^{k+1}`$ and $`x = 16^k`$, every factor of $`\log 2`$ cancels identically because $`\log(16^{k+1}) = 4(k+1)\log 2`$, $`\log 4 = 2\log 2`$, and $`\log(\sqrt{16^k}) = \log(4^k) = 2k\log 2`$:

```math
\pi(16^{k+1}) \ge \frac{4 \cdot 16^k}{k + 1}, \qquad \pi(16^k) \le \frac{16^k}{k} + 4^k.
```

Subtracting the two bounds yields

```math
N_b \ge \frac{4 \cdot 16^k}{k + 1} - \frac{16^k}{k} - 4^k = \frac{16^k}{k} + \frac{2(k - 1) \cdot 16^k - k(k + 1) \cdot 4^k}{k(k + 1)}.
```

An immediate induction on $`k \ge 2`$ gives $`k(k + 1) \le 2(k - 1) 4^k`$, so the second term is nonnegative and

```math
16^{b + 4} \le (b + 4)\, N_b \qquad (\forall b \in \mathbb{N}).
```

Furthermore, induction on $`k \ge 1`$ gives $`2k^2 \le 16^k`$, whence

```math
N_b \ge 2(b + 4) \ge b + 4 \qquad (\forall b \in \mathbb{N}).
```

In particular, the family of $`(b + 4)`$-element subsets $`\mathcal{C}_b := \binom{\mathcal{P}_b}{b + 4}`$ (`BlockChoice b`) is finite and nonempty for every $`b \in \mathbb{N}`$.

### Step 2. Block Configuration Space and Deterministic Properties

For each $`b \in \mathbb{N}`$, define the cumulative block start index

```math
\text{blockStart}(b) := \sum_{j=0}^{b-1} (j + 4) = \frac{b(b + 7)}{2}.
```

Every index $`i \in \mathbb{N}`$ falls into a unique block $`b(i) \in \mathbb{N}`$ satisfying $`\text{blockStart}(b(i)) \le i < \text{blockStart}(b(i) + 1)`$, with within-block position $`r(i) := i - \text{blockStart}(b(i)) < b(i) + 4`$. Define the level $`k(i) := b(i) + 4`$ and lower envelope $`B_i := 16^{k(i)}`$. From $`2\,\text{blockStart}(b) = b(b + 7)`$ we immediately obtain, for every $`i \in \mathbb{N}`$:

```math
b(i)^2 \le 2i, \qquad i < k(i)^2.
```

Given any configuration $`U = (U_b)_{b \in \mathbb{N}} \in \prod_{b=0}^{\infty} \mathcal{C}_b`$, define $`u = u(U) : \mathbb{N} \to \mathbb{N}`$ by placing the $`b + 4`$ elements of $`U_b`$ in increasing order across the indices $`[\text{blockStart}(b), \text{blockStart}(b + 1))`$. Every configuration $`U`$ automatically satisfies:

1. **Envelope, strict monotonicity, and pairwise coprimality:** $`B_i \le u_i < 16 B_i`$ for all $`i`$. Because the intervals $`[16^{b+4}, 16^{b+5})`$ are strictly separated and each $`U_b`$ consists of $`b + 4`$ distinct primes, $`u`$ is strictly increasing and pairwise coprime.
2. **Convergent reciprocal sum and uniform Euler product lower bound:** Using $`j + 4 \le 2^{j+4}`$,

```math
\sum_{i=0}^{\infty} \frac{1}{u_i} \le \sum_{i=0}^{\infty} \frac{1}{B_i} = \sum_{j=0}^{\infty} \frac{j + 4}{16^{j + 4}} \le \sum_{j=0}^{\infty} \frac{1}{8^{j + 4}} = \frac{1}{4096} \cdot \frac{8}{7} < \frac{1}{2}.
```

By induction on $`n`$, $`1 - \sum_{i < n} 1/u_i \le \prod_{i < n} (1 - 1/u_i)`$. Passing to the limit yields

```math
\frac{1}{2} \le D(u) := \prod_{i=0}^{\infty} \left(1 - \frac{1}{u_i}\right) \le \prod_{i=0}^{s-1} \left(1 - \frac{1}{u_i}\right) \qquad (\forall s \in \mathbb{N}).
```

3. **Infinitude of $`A_u`$:** Every $`u_i \ge 16^4`$ is an odd prime, so $`2^r \in A_u`$ for every $`r \in \mathbb{N}`$, while $`0 \notin A_u`$ since $`u_0 \mid 0`$. Hence $`A_u`$ is infinite and $`a_k \ge 1`$ for all $`k \in \mathbb{N}`$.
4. **Sub-exponential growth:** Since $`u_n \le 16^{k(n) + 1}`$ and $`b(n) \le \sqrt{2n}`$,

```math
\log u_n \le \bigl(b(n) + 5\bigr)\log 16 \le \bigl(\sqrt{2n} + 5\bigr)\log 16 = o(n).
```

### Step 3. Deterministic Truncation and Uncovered Elements

For each scale $`t \in \mathbb{N}`$ and accuracy index $`m \in \mathbb{N}`$ (corresponding to $`\varepsilon_m := 1/(m + 1)`$), define the deterministic parameters

```math
X_t := \prod_{i=0}^{t} (16 B_i), \qquad b_{\text{cut}}(t) := \lfloor \log_{16}(3t) \rfloor, \qquad b_{\max}(t) := \lfloor \log_{16}(2 X_t) \rfloor,
```

```math
s(m, t) := \sup\Bigl\{s \in \mathbb{N} : \prod_{i=0}^{s-1} (16 B_i) \le \Bigl\lfloor \frac{t}{10(m + 1)} \Bigr\rfloor\Bigr\}, \qquad R(m, t) := t + \Bigl\lfloor \frac{t}{4(m + 1)} \Bigr\rfloor + 1.
```

Observe that $`3t < X_t`$, so $`b_{\text{cut}}(t) \le b_{\max}(t)`$, and for every $`i < s(m, t)`$ we have $`16^{b(i) + 5} = 16 B_i \le t < 3t`$, which forces $`b(i) < b_{\text{cut}}(t)`$. Consequently, any finite prefix $`\text{pref} = (U_b)_{b < b_{\text{cut}}(t)}`$ deterministically specifies the first $`s = s(m, t)`$ primes $`u_0, \dots, u_{s-1}`$, their product $`P_s := \prod_{i < s} u_i`$, their density factor $`D_0 := \prod_{i < s}(1 - 1/u_i) \in [1/2, 1]`$, and the window length

```math
L := \left\lfloor \left(1 + \frac{1}{2(m + 1)}\right) \frac{t}{D_0} \right\rfloor \le 3t.
```

Moreover, since $`D(u) \le D_0`$, for every $`t \ge 1`$ the window length satisfies

```math
L \le \left(1 + \frac{1}{2(m + 1)}\right)\frac{t}{D(u)} < \left(1 + \frac{1}{m + 1}\right)\frac{t}{D(u)}.
```

Fix any $`y \in \mathbb{N}`$ and consider the integers in $`[y + 1, y + L]`$ divisible by no prime in blocks $`b < b_{\text{cut}}(t)`$:
- **Small moduli ($`i < s`$):** In every interval of $`P_s`$ consecutive integers, exactly $`\varphi(P_s) = P_s D_0`$ elements are coprime to $`P_s`$. Partitioning $`[y + 1, y + L]`$ into $`\lfloor L / P_s \rfloor`$ full periods gives at least $`\lfloor L / P_s \rfloor \varphi(P_s) \ge (L - P_s) D_0`$ integers coprime to $`u_0, \dots, u_{s-1}`$. For $`t \ge 10(m+1)`$, $`P_s \le t / (10(m+1))`$, so

```math
(L - P_s) D_0 > \left(1 + \frac{1}{2(m + 1)}\right) t - 1 - \frac{t}{10(m + 1)}.
```

- **Medium moduli ($`s \le i < N := \text{blockStart}(b_{\text{cut}}(t))`$):** Each modulus $`u_i`$ divides at most $`\lfloor L / u_i \rfloor + 1 \le 3t / B_i + 1`$ integers in $`[y + 1, y + L]`$. Summing over $`s \le i < N`$ removes at most

```math
3t \sum_{i = s}^{\infty} \frac{1}{B_i} + \text{blockStart}\bigl(b_{\text{cut}}(t)\bigr)
```

elements. As $`t \to \infty`$, $`s(m, t) \to \infty`$ so the tail sum drops below $`1 / (60(m + 1))`$, while $`\text{blockStart}(b_{\text{cut}}(t)) = O((\log t)^2)`$ drops below $`t / (10(m+1)) - 2`$. Because

```math
\frac{1}{2(m + 1)} - \frac{1}{10(m + 1)} - \frac{1}{20(m + 1)} - \frac{1}{10(m + 1)} = \frac{1}{4(m + 1)},
```

there exists $`t_1(m) \ge 10(m + 1)`$ such that for all $`t \ge t_1(m)`$, every prefix $`\text{pref}`$ of length $`b_{\text{cut}}(t)`$, and every $`y \in \mathbb{N}`$, the uncovered set contains at least $`R(m, t)`$ elements. Taking its first $`R(m, t)`$ elements in increasing order yields a prefix-determined set $`Z(y) \subset [y + 1, y + L]`$ of exact size $`R := R(m, t)`$.

Define the horizon-$`b_{\max}(t)`$ bad event $`B_{m, t}`$ to hold when there exists $`y \in [1, X_t)`$ such that every $`z \in Z(y)`$ is divisible by some prime in $`\bigcup_{b_{\text{cut}}(t) \le b < b_{\max}(t)} U_b`$. Since every prime in blocks $`b \ge b_{\max}(t)`$ exceeds $`2 X_t > y + L \ge z`$, whenever $`B_{m, t}`$ fails every $`y \in [1, X_t)`$ has an element $`z \in A_u \cap [y + 1, y + L]`$.

### Step 4. Single-Block Hit Bound, Generating Function, and Uniform Tail Decay

Condition on any prefix $`\text{pref}`$ up to $`b_{\text{cut}}(t)`$, and average uniformly over the remaining independent blocks $`U_b \in \mathcal{C}_b`$ for $`b \in I := [b_{\text{cut}}(t), b_{\max}(t))`$. Fix $`y \in [1, X_t)`$ and write $`Z := Z(y)`$ ($`|Z| = R`$). For each $`b \in I`$ and $`z \in Z`$, define the divisor pool $`P_{b, z} := \{p \in \mathcal{P}_b : p \mid z\}`$.

1. **Disjointness and pool size:** For $`b \ge b_{\text{cut}}(t)`$, every $`p \in \mathcal{P}_b`$ satisfies $`p \ge 16^{b+4} > 3t \ge L > |z_1 - z_2|`$, so the pools $`P_{b, z}`$ ($`z \in Z`$) are **pairwise disjoint**. Setting $`H_t := b_{\max}(t) + 1`$, we have $`16^{(b+4)|P_{b,z}|} \le \prod_{p \in P_{b,z}} p \le z < 2 X_t < 16^{H_t}`$, so $`(b + 4)|P_{b, z}| \le H_t`$.
2. **Single-block hit probability:** Fix $`b \in I`$ and $`J \subseteq Z`$ with $`r := |J|`$. If $`r > M_b := b + 4`$, the event $`\forall z \in J,\; U_b \cap P_{b,z} \neq \emptyset`$ is impossible by disjointness. If $`r \le M_b`$, picking one witness in each $`P_{b, z}`$ and completing to an $`M_b`$-subset of $`\mathcal{P}_b`$ gives at most $`(\prod_{z \in J} |P_{b,z}|)\binom{N_b - r}{M_b - r}`$ hitting choices. Using the falling-factorial identity $`\binom{N_b - r}{M_b - r} / \binom{N_b}{M_b} = M_b^{\underline{r}} / N_b^{\underline{r}}`$, the bound $`N_b^r \le 2^r N_b^{\underline{r}}`$ (from $`N_b \ge 2 M_b`$), and the Chebyshev bound $`16^{M_b} \le M_b N_b`$:

```math
\Pr_{U_b \in \mathcal{C}_b}\bigl[\forall z \in J,\; U_b \cap P_{b, z} \neq \emptyset\bigr] \le r!\,\binom{M_b}{r}\left(\frac{2 H_t}{16^{b+4}}\right)^r = (2 H_t)^r \cdot r!\, w(b, r),
```

where $`w(b, r) := \binom{b+4}{r} 16^{-(b+4)r}`$.
3. **Exact finite inductive generating function:** Union-bounding over all assignments $`f : Z \to I`$ and multiplying across independent blocks $`b \in I`$ gives

```math
\Pr[Z \text{ covered} \mid \text{pref}] \le (2 H_t)^R \sum_{f : Z \to I} \prod_{b \in I} |f^{-1}(b)|!\, w\bigl(b, |f^{-1}(b)|\bigr) =: (2 H_t)^R\, F(I, Z).
```

Writing $`c(I, n) := F(I, \{0, \dots, n-1\}) / n!`$, decomposing $`f : \{0, \dots, n-1\} \to I \cup \{b_0\}`$ by its fiber $`A = f^{-1}(b_0)`$ yields the exact convolution $`c(I \cup \{b_0\}, n) = \sum_{r=0}^{n} w(b_0, r)\, c(I, n - r)`$. Induction on $`I`$ then establishes the exact polynomial identity

```math
\sum_{n=0}^{\sum_{b \in I}(b+4)} c(I, n)\, \zeta^n = \prod_{b \in I} \left(1 + \frac{\zeta}{16^{b+4}}\right)^{b+4} \qquad (\forall \zeta \in \mathbb{R}).
```

Dropping all terms except $`n = R`$ for any $`\zeta > 0`$ yields $`F(I, Z) \le R!\, \zeta^{-R} \prod_{b \in I} (1 + \zeta / 16^{b+4})^{b+4}`$.
4. **Saddle-point evaluation:** Set $`b_R := b(R - 1)`$, $`K := k(R - 1) = b_R + 4`$, and $`\zeta := 16^K`$.
   - For $`b < b_R`$: $`1 + 16^K / 16^{b+4} \le 2 \cdot 16^K / 16^{b+4}`$, and multiplying over $`b < b_R`$ combined with $`\zeta^{-R}`$ recovers $`2^{\text{blockStart}(b_R)} (\prod_{i < R} B_i)^{-1} \le 2^R (\prod_{i < R} B_i)^{-1}`$ because every $`i \in [\text{blockStart}(b_R), R)`$ has $`B_i = 16^K`$.
   - For $`b = b_R + d \ge b_R`$: $`1 + 16^{-d} \le \exp(16^{-d})`$, so the upper product is bounded by $`\exp\bigl(\sum_{d \ge 0} (K + d) 16^{-d}\bigr) \le \exp(2K) \le 16^K`$.
5. **Union bound over $`y \in [1, X_t)`$ and pure-integer dominance:** Multiplying by $`X_t = 16^{t+1} \prod_{i=0}^{t} B_i`$ cancels $`\prod_{i=0}^{t} B_i`$, leaving

```math
\Pr[B_{m, t} \mid \text{pref}] \le \frac{16^{t + 1 + K} \cdot R! \cdot (4 H_t)^R}{\prod_{i = t + 1}^{R - 1} B_i}.
```

For $`t \ge \max(10(m + 1), 4)`$, elementary integer bounds give $`R \le 2t`$, $`H_t \le 4 t^2`$, $`t + 1 + K \le 4t`$, and $`t < k(t)^2`$, so

```math
2^t \cdot 16^{t + 1 + K} \cdot R! \cdot (4 H_t)^R \le (16^2 t)^{6t} \le \bigl(16\, k(t)\bigr)^{12 t} \le \Bigl(\bigl(16\, k(t)\bigr)^{96(m + 1)}\Bigr)^{\lfloor t / (4(m + 1)) \rfloor},
```

whereas $`\prod_{i=t+1}^{R-1} B_i \ge (16^{k(t)})^{\lfloor t / (4(m+1)) \rfloor}`$. Because $`k(t) \to \infty`$ as $`t \to \infty`$ and $`16^k`$ eventually dominates $`(16k)^{96(m+1)}`$, there exists $`t_0(m) \ge \max(t_1(m), m + 3)`$ such that

```math
\Pr[B_{m, t} \mid \text{pref}] \le 2^{-t} \qquad (\forall t \ge t_0(m),\; \forall \text{pref}).
```

### Step 5. Finite-Step Method of Conditional Expectations

For any horizon-$`H`$ event $`E`$ and any prefix $`\text{pref}`$ of length $`k`$, define $`\text{condProb}(H, E, k, \text{pref})`$ as the finite average of the indicator of $`E`$ over the finite product $`\prod_{j=k}^{H-1} \mathcal{C}_j`$ (or simply the indicator of $`E`$ once $`k \ge H`$). By splitting the first tail coordinate $`x \in \mathcal{C}_k`$, this satisfies the exact one-step averaging identity

```math
\frac{1}{|\mathcal{C}_k|} \sum_{x \in \mathcal{C}_k} \text{condProb}\bigl(H, E, k + 1, (\text{pref}, x)\bigr) = \text{condProb}(H, E, k, \text{pref}).
```

Iterating this identity from $`k = b_{\text{cut}}(t)`$ down to $`k = 0`$ converts the uniform prefix bound of Step 4 into the unconditional bound $`\text{condProb}(b_{\max}(t), B_{m, t}, 0, \emptyset) \le 2^{-t}`$ for all $`t \ge t_0(m)`$. Summing over all active pairs $`(m, t)`$ with $`t \ge t_0(m) \ge m + 3`$:

```math
\Phi_0(\emptyset) := \sum_{m=0}^{\infty} \sum_{t = t_0(m)}^{\infty} \text{condProb}(b_{\max}(t), B_{m, t}, 0, \emptyset) \le \sum_{m=0}^{\infty} 2^{-(m + 2)} = \frac{1}{2} < 1.
```

At each step $`k \ge 0`$, if $`\Phi_k(\text{pref}) < 1`$ and the series converges, every single-step extension $`(\text{pref}, x)`$ remains summable (bounded by $`|\mathcal{C}_k|`$ times the step-$`k`$ series), so swapping the finite average over $`x \in \mathcal{C}_k`$ with the convergent series gives

```math
\frac{1}{|\mathcal{C}_k|} \sum_{x \in \mathcal{C}_k} \Phi_{k+1}\bigl((\text{pref}, x)\bigr) = \Phi_k(\text{pref}) < 1.
```

By finite pigeonhole, there exists $`x_k \in \mathcal{C}_k`$ preserving $`\Phi_{k+1} < 1`$. Setting $`U_k := x_k`$ produces a deterministic infinite configuration $`U = (U_k)_{k \in \mathbb{N}}`$. For every $`m \in \mathbb{N}`$ and every $`t \ge t_0(m)`$, evaluating at $`k = b_{\max}(t)`$ gives

```math
\mathbf{1}_{B_{m, t}}(U) = \text{condProb}\bigl(b_{\max}(t), B_{m, t}, b_{\max}(t), U|_{< b_{\max}(t)}\bigr) \le \Phi_{b_{\max}(t)}\bigl(U|_{< b_{\max}(t)}\bigr) < 1,
```

so $`B_{m, t}`$ **never occurs**.

Finally, let $`u := u(U)`$ and let $`\varepsilon > 0`$. Choose $`m \in \mathbb{N}`$ with $`1 / (m + 1) \le \varepsilon`$, and set $`X_0 := \prod_{i=0}^{t_0(m) - 1} (16 B_i)`$. For every $`x \ge X_0`$, we have $`t_0(m) \le t_u(x)`$ and $`x < X_{t_u(x)}`$. Hence for every $`k`$ with $`a_k < x`$, setting $`y := a_k \in [1, X_{t_u(x)})`$, the failure of $`B_{m, t_u(x)}`$ yields $`z \in A_u`$ with $`a_k + 1 \le z \le a_k + L`$. By strict monotonicity of $`A_u`$, $`a_{k+1} \le z`$, so

```math
a_{k+1} - a_k \le L < \left(1 + \frac{1}{m + 1}\right) t_u(x)\, D(u)^{-1} \le (1 + \varepsilon)\, t_u(x) \prod_{i=0}^{\infty} \left(1 - \frac{1}{u_i}\right)^{-1}.
```

Together with Step 2, $`u`$ is a good sequence with $`\log u_n = o(n)`$. $`\blacksquare`$

---

## Formalization Architecture & Verification

### Module Dependency Structure

The Mermaid diagram below matches the exact `public import` graph of the Lean 4 library:

```mermaid
flowchart LR
    Defs["Erdos1101.Defs"] --> Cheb["Erdos1101.ChebyshevPrimes"]
    Defs --> Main["Erdos1101.Main"]
    Defs --> Root["Erdos1101"]
    Cheb --> GenFun["Erdos1101.GeneratingFunction"]
    Cheb --> Gap["Erdos1101.GapBound"]
    Cheb --> Main
    Cheb --> Root
    CE["Erdos1101.ConditionalExpectation"] --> Gap
    CE --> Main
    CE --> Root
    GenFun --> Gap
    GenFun --> Root
    Gap --> Main
    Gap --> Root
    Main --> Root
```

| Module | Lines | Contents |
| :--- | ---: | :--- |
| [`Erdos1101/Defs.lean`](Erdos1101/Defs.lean) | 68 | Verbatim definitions of `Erdos1101.ASet`, `Erdos1101.A`, `Erdos1101.t`, and `Erdos1101.IsGood` matching `FormalConjectures/ErdosProblems/1101.lean` character-for-character. |
| [`Erdos1101/ChebyshevPrimes.lean`](Erdos1101/ChebyshevPrimes.lean) | 795 | Base-16 prime pools `primePool`, Chebyshev block lower bound (`chebyshev_block_prime_bound`, `two_mul_le_primePool_card`), block choice space `BlockChoice`, deterministic indexing (`blockStart`, `blockOf`, `blockLevel`, `B`), convergence of $`\sum 1/B_i \le 1/2`$, Euler product bounds (`half_le_tprod_seqOf`, `tprod_seqOf_le_finprod`), infinitude of `ASet (seqOf U)`, and sub-exponential growth (`log_seqOf_isLittleO`). |
| [`Erdos1101/ConditionalExpectation.lean`](Erdos1101/ConditionalExpectation.lean) | 433 | Abstract finite-dependency Method of Conditional Expectations (`Prefix`, `condProb`, exact one-step averaging `condProb_avg_step`, prefix-to-root induction `condProb_zero_le_of_prefix_bound`, and deterministic extraction `exists_avoiding_all`). |
| [`Erdos1101/GeneratingFunction.lean`](Erdos1101/GeneratingFunction.lean) | 933 | Divisor pools `divPool`, falling-factorial single-block hit bound (`single_block_hit_prob_le`), fiber-weight convolution (`cVal_insert`), exact finite generating-function identity (`sum_cVal_mul_pow`, `fiberWeight_le`), and saddle-point bound (`prod_genfun_le`). |
| [`Erdos1101/GapBound.lean`](Erdos1101/GapBound.lean) | 1334 | Deterministic scale parameters (`X`, `bCut`, `bMax`, `Hbound`, `sIdx`, `Rtarget`), prefix-determined density/window (`D0Pref`, `LPref`, `uncoveredSet`, `ZTarget`), exact modular periodicity lower bound (`exists_uncovered_card_ge`), bad event `BadEvent`, deterministic gap consequence (`exists_ASet_of_not_BadEvent`), and uniform conditional probability tail bound (`exists_condProb_BadEvent_le`). |
| [`Erdos1101/Main.lean`](Erdos1101/Main.lean) | 291 | Global union bound over active pairs $`(m, t)`$ (`exists_good_config`), verification of `IsGood (seqOf U)` (`isGood_of_avoiding`), and verbatim headline theorem `Erdos1101.erdos_1101.parts.ii`. |
| [`Erdos1101.lean`](Erdos1101.lean) | 23 | Root library barrel exporting all six submodules. |

### Lean 4 Verification Guarantees

- **Zero `sorry` / `admit`**: Every definition, lemma, and theorem is completely proved.
- **Zero `native_decide`**: No external evaluator or compiler trust assumptions.
- **Zero option overrides**: Compiles with default `maxHeartbeats` and `maxRecDepth` and zero linter suppressions; every file uses `module` and every proof module uses `@[expose] public section` with targeted Mathlib submodule imports only.
- **Zero warnings**: Passes `lake --wfail build` cleanly with `autoImplicit = false` and `relaxedAutoImplicit = false`.
- **Standard axioms only**: Exact `#print axioms` output for all main declarations:

```text
'Erdos1101.chebyshev_block_prime_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1101.two_mul_le_primePool_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1101.condProb_avg_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1101.exists_avoiding_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1101.single_block_hit_prob_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1101.sum_cVal_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1101.fiberWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1101.prod_genfun_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1101.exists_uncovered_card_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1101.exists_condProb_BadEvent_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1101.exists_good_config' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1101.isGood_of_avoiding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos1101.erdos_1101.parts.ii' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Building & Reproducing Locally

Requires [elan](https://github.com/leanprover/elan) with Lean `v4.36.0` (configured automatically via `lean-toolchain`) and Mathlib `v4.36.0`:

```bash
lake exe cache get
lake --wfail build
```

To verify axioms directly after building:

```bash
lake env lean --stdin <<'EOF'
import Erdos1101
#print axioms Erdos1101.chebyshev_block_prime_bound
#print axioms Erdos1101.exists_avoiding_all
#print axioms Erdos1101.single_block_hit_prob_le
#print axioms Erdos1101.sum_cVal_mul_pow
#print axioms Erdos1101.prod_genfun_le
#print axioms Erdos1101.exists_uncovered_card_ge
#print axioms Erdos1101.exists_condProb_BadEvent_le
#print axioms Erdos1101.erdos_1101.parts.ii
EOF
```

---

## References

- N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., John Wiley & Sons, Hoboken, NJ, 2016.
- T. F. Bloom, *Erdős Problems — Problem #1101*, [erdosproblems.com/1101](https://www.erdosproblems.com/1101), and [Discussion Thread #1101](https://www.erdosproblems.com/forum/thread/1101) (including the April 2026 informal forum note by `lipet2k`, checked informally by N. Sothanaphan).
- P. L. Chebyshev, *Mémoire sur les nombres premiers*, Journal de Mathématiques Pures et Appliquées **17** (1852), 366–390.
- P. Erdős and J. L. Selfridge, *On a combinatorial game*, Journal of Combinatorial Theory, Series A **14** (1973), 298–301.
- The Mathlib Community, *Mathlib4* (`v4.36.0`), [github.com/leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4).

## License

Apache License 2.0 — see [LICENSE](LICENSE).
