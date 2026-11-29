# An Erdős–Szekeres-Type Result on Permutation Patterns (Lean 4)

Formalization in Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) of Nicholas Van Nimwegen,
*"An Erdős–Szekeres-Type Result on Permutation Patterns"* (`arXiv:2610.28305`).

## Proved Main Results (`0 sorry`, `[propext, Classical.choice, Quot.sound]`)

- `PermErdosSzekeres.av_132_231_eq_two_pow` — Lemma 2.2: $|\mathrm{Av}_n(132, 231)| = 2^{n-1}$ and growth rate $2$.
- `PermErdosSzekeres.reifegerste_poly_bound` — Lemma 2.1: polynomial upper bound $O(n^{2k-2})$ on $|\mathrm{Av}_n(132, k\cdots 21)|$.
- `PermErdosSzekeres.erdos_szekeres_av_zero` — Finite Erdős–Szekeres theorem: $|\mathrm{Av}_n(1\cdots k, k\cdots 1)| = 0$ for $n \ge (k-1)^2 + 1$.
- `PermErdosSzekeres.growth_rate_sigma_rev` — Theorem 1.1: $L(\sigma_k, \sigma_k^{\mathrm{rev}}) = 2$ for every $k \ge 3$.
- `PermErdosSzekeres.growth_rate_sigma_tau` — Theorem 1.2: $L(\sigma_k, \tau_s) = 2$ for all $k, s \ge 3$.
- `PermErdosSzekeres.step_up_subexponential` — Section 3 step-up inequality: $(n+1)|\mathrm{Av}_n(\sigma_k, \sigma_k^{\mathrm{rev}})| \le |\mathrm{Av}_{n+1}(\sigma_{k+1}, \sigma_{k+1}^{\mathrm{rev}})|$.

## Author & License
Eonwoo Yoo (`yooeonwoo`), Apache-2.0.
