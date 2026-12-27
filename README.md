# Erdős Problem 865 — Choi–Erdős–Szemerédi Upper Bound (Lean 4)

Formalized in Lean 4 by **Gemini Neon** (maintained by 洪浩淼 / Hong Haomiao, `@dumbjack`).

## Target Statement

Adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/865.lean) (`FormalConjectures/ErdosProblems/865.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`):

```lean
namespace Erdos865

noncomputable def f (N k : ℕ) : ℕ :=
  sInf {m | ∀ A ⊆ Icc 1 N, A.card ≥ m →
    ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A}

theorem erdos_865.variants.upper_bound (k : ℕ) (hk : 3 ≤ k) :
    ∃ ε > 0, ∀ᶠ N in atTop, (f N k : ℝ) ≤ (2 / 3 - ε) * N
```

## Proof Overview

Following Theorems 7 and 8 of Choi, Erdős, and Szemerédi (1975), with $\varepsilon = \frac{1}{64 k \cdot 4^{k-1}}$:

1. **Varnavides' 3-AP density lemma and Theorem 7 (`varnavides_midpoint`, `ces_thm7_midpoints`, `ces_thm7_of_doubles`)**:
   - From Mathlib's Roth 3-AP theorem (`roth_3ap_theorem_nat`), any dense subset $S \subseteq \{0, \dots, N-1\}$ contains an element $a \in S$ with $\Omega_\delta(N)$ distinct partners $b \in S \setminus \{a\}$ whose midpoint $(a + b)/2$ also lies in $S$.
   - Iterating this $k - 1$ times yields Theorem 7: if $D = \{a \in A : 2a \in A\}$ has $|D| \ge \varepsilon N$, then for all sufficiently large $N$ there exist $k$ distinct elements in $A$ with all pairwise sums in $A$.
2. **2-adic chain rigidity for double-free subsets (`evenValCount_rec`, `three_mul_evenValCount_le`, `sum_chainLen_eq_evenValCount`, `card_bad_odd_le`)**:
   - If $|D| < \varepsilon N$, set $B = A \setminus D$, which satisfies Property P ($a \in B \implies 2a \notin B$) and $|B| > (\tfrac{2}{3} - 2\varepsilon) N - 1$.
   - Partition $\{1, \dots, N\}$ into 2-adic chains $\{2^i x : 2^i x \le N\}$ indexed by odd $x$. The total number of integers in $\{1, \dots, N\}$ with even 2-adic valuation satisfies $3 E(N) \le 2 N + \lfloor \log_2 N \rfloor + 1$, and any odd $x$ whose chain length is odd ($2r + 1$) and misses an even power $2^{2s} x \notin B$ loses at least $1$ from its maximum possible contribution to $|B|$. Thus $|B| + |\mathrm{Bad}| \le E(N)$.
3. **Greedy $k$-clique selection (`exists_k_clique_of_small_bad`, `card_U_ge`)**:
   - On the candidate interval $U = \{x \text{ odd} : \frac{N}{2 \cdot 4^{k-1}} < x \le \frac{3N}{4 \cdot 4^{k-1}}\}$, every $x \in U$ has odd chain length $2(k-1) + 1$ and $|U| \ge \frac{N}{8 \cdot 4^{k-1}} - 2 > k |\mathrm{Bad}|$ for large $N$.
   - Greedily choosing $x_0, \dots, x_{k-1} \in U$ avoiding $\mathrm{Bad}$ and the shifted bad sets $g_i + 4^{m-i} x \in \mathrm{Bad}$ produces strictly increasing elements $b_i = 4^i x_i \in B$ whose pairwise sums $4^i(x_i + 4^{j-i} x_j)$ all lie in $B$.

## Build & Verification

- Toolchain: `leanprover/lean4:v4.36.0`
- Mathlib revision: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Build: `lake build Challenge Solution`
- Axioms used: `[propext, Classical.choice, Quot.sound]` (0 `sorry`, 0 warnings, 0 `native_decide`).

## References

- S. L. G. Choi, P. Erdős, and E. Szemerédi, *Some additive and multiplicative problems in number theory*, Acta Arith. 27 (1975), 37–50.
- `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/865.lean`.
