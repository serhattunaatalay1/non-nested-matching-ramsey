# Lean 4 Formalization — Breaking the `4n - O(1)` Barrier for Non-Nested Matching Ramsey Numbers

Complete, zero-`sorry` Lean 4 (`v4.37.0` + Mathlib `v4.37.0`) formalization of all core lemmas, main theorems, barriers, and extremal constructions from `paper.tex`.

## Module Structure

| Module | Paper Reference | Contents |
|---|---|---|
| `NonNestedRamsey/Basic.lean` | Section 2, Lemma 1 | Non-nested matchings, `mu`, prefix counts `R(x), B(x)`, interval deficit `Δ(I)`, unit steps, superadditivity, equal-length shifted-matching pigeonhole |
| `NonNestedRamsey/SuperCrossing.lean` | Lemma 2, Corollary 2.1 | Super-Crossing Matching Lemma (`eq:sc-r`, `eq:sc-b`, `eq:sc-bound`) and Global Super-Crossing Gain |
| `NonNestedRamsey/Thresholds.lean` | Lemma 3, Corollary 4 | Prefix threshold cliques, exact gap identity `Δ₀ = 2c + E - 1`, bad-vertex bound `|W_bad| ≤ 3Δ₀ + 3`, and Base Bound `R*(k, n) ≤ 2n + 2k - 3` |
| `NonNestedRamsey/ThreeBlock.lean` | Lemma 5 | Zero-Threshold Three-Block Stability Lemma (`eq:3b-fwd`, `eq:3b-rev`, `eq:3b-gen`, `eq:3b-even`) |
| `NonNestedRamsey/Engine.lean` | Proposition 6 | Top-down dyadic stopping time, exact Optional Stopping identity, clean/dirty leaf bound, and Dyadic 1D Vitali Covering (sharp factor 3) |
| `NonNestedRamsey/MainTheorems.lean` | Theorems 1 & 2 | Exact diagonal bound `R_nn(n) ≤ 4n - 3 - ⌊n / (480 √(log₂ n))⌋` (`n ≥ 2`) and off-diagonal bound `R*(k, n) ≤ 2n + 2k - 3 - ⌊k^{3/2} / (3900 √(n log₂ n))⌋` (`2 ≤ k ≤ n`) |
| `NonNestedRamsey/Barriers.lean` | Lemma 7, Propositions 8 & 9 | Zero-log-loss Global Linearity (`|B(x) - x/4|, |R(x) - x/4| ≤ (19/6)Δ̃ + 13`), 2D Single-Cut Mod-4 Bipartite Barrier, and Balanced Anti-Diagonal Extremal Coloring on `K_{3n-2}` |
| `NonNestedRamsey.lean` | Top-level | Re-exports all modules plus direct `Fin m` statements `theorem_diag_fin` and `theorem_offdiag_fin` |
| `NonNestedRamsey/CheckAxioms.lean` | Verification | `#print axioms` audit confirming zero `sorryAx` and zero custom axioms |

## Building and Auditing

```bash
lake exe cache get
lake build NonNestedRamsey
lake env lean NonNestedRamsey/CheckAxioms.lean
```
