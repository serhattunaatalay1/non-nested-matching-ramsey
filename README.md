# Breaking the $4n - O(1)$ Barrier for Non-Nested Matching Ramsey Numbers

**Author:** Serhat Tuna Atalay (Independent Researcher)

This repository contains the paper, complete zero-`sorry` Lean 4 formalization, and independent Python verifier for the first super-constant upper-bound improvements on the Barát–Gyárfás–Tóth (2024) ordered Ramsey conjecture for non-nested ($1$-queue / $1221$-avoiding) matchings.

![Summary Overview](x_card.png)

## Main Results

Let $R^*(k, n)$ denote the smallest integer $m$ such that every Red/Blue edge-coloring of the vertex-ordered complete graph $K_m$ contains either a Red non-nested $k$-matching or a Blue non-nested $n$-matching, and let $R_{\mathrm{nn}}(n) := R^*(n, n)$.

- **Theorem 1 (Diagonal Upper Bound):** For every integer $n \ge 2$,
  $$R_{\mathrm{nn}}(n) \le 4n - 3 - \left\lfloor \frac{n}{480\sqrt{\log_2 n}} \right\rfloor.$$
- **Theorem 2 (Off-Diagonal Upper Bound):** For all integers $2 \le k \le n$,
  $$R^*(k, n) \le 2n + 2k - 3 - \left\lfloor \frac{k^{3/2}}{3900\sqrt{n\log_2 n}} \right\rfloor.$$
- **Methodological Barriers & Extremal Construction:**
  - **Theorem 3 (1D Martingale Barrier):** $n / \sqrt{\log n}$ is sharp for the 1D prefix three-block framework.
  - **Lemma 7 & Proposition 8 (Global Linearity + 2D Single-Cut Mod-4 Barrier):** Zero-log-loss global linearity paired with an explicit mod-4 bipartite barrier explaining why breaking linear slope $4$ requires multi-scale global coupling.
  - **Proposition 9 (Balanced Anti-Diagonal Coloring):** Explicit edge-balanced extremal coloring of $K_{3n-2}$ achieving $\mu_R = \mu_B = n - 1$.

## Repository Contents

| File / Directory | Description |
|---|---|
| `paper.pdf`, `paper.tex` | Self-contained 12-page manuscript (LaTeX source + compiled PDF). |
| `lean4/` | Complete **Lean 4.37.0 + Mathlib** formalization (**5,349 lines across 9 files, zero `sorry`s, standard axioms only**). |
| `verify_proof.py` | Zero-dependency Python script independently testing all core lemmas, matching constructions, three-block triples, Vitali factor $\le 3$, and barriers via exact DP. |
| `x_card.png`, `x_card.svg` | High-resolution summary graphic (`1600x900`). |

## Verification

### 1. Lean 4 Formalization (`0 sorry`, standard axioms only)

All 17 main declarations (`superCrossing_bound`, `global_superCrossing_gain`, `delta0_eq_gap_identity`, `W_bad_card_le`, `base_ramsey_bound`, `threeBlock_gen`, `threeBlock_even`, `window_stopping_engine`, `theorem_diag`, `theorem_offdiag`, `R_nn_le`, `R_star_le`, `theorem_diag_fin`, `theorem_offdiag_fin`, `global_linearity`, `mod4_bipartite_barrier`, `antidiag_extremal_coloring`) depend exclusively on `[propext, Classical.choice, Quot.sound]`.

```bash
cd lean4
lake exe cache get
lake build NonNestedRamsey
lake env lean NonNestedRamsey/CheckAxioms.lean
```

### 2. Independent Python Verifier (< 1 second, stdlib only)

```bash
python3 verify_proof.py
```

### 3. Recompile the Manuscript

```bash
tectonic paper.tex
# or: pdflatex paper.tex && pdflatex paper.tex
```

## License

Released under the [MIT License](LICENSE).
