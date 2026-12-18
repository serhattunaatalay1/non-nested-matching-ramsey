import NonNestedRamsey.Basic
import NonNestedRamsey.SuperCrossing
import NonNestedRamsey.Thresholds
import NonNestedRamsey.ThreeBlock
import NonNestedRamsey.Engine
import NonNestedRamsey.MainTheorems
import NonNestedRamsey.Barriers

/-!
# Breaking the `4n - O(1)` Barrier for Non-Nested Matching Ramsey Numbers

Root module re-exporting the complete Lean 4 formalization of the paper:
- **Lemma 1** (`Basic.lean`): Basic prefix properties (unit steps, superadditivity,
  equal-length pigeonhole, deficit additivity & lower bounds).
- **Lemma 2 & Corollary 2.1** (`SuperCrossing.lean`): Super-Crossing Matching Lemma
  and Global Super-Crossing Gain.
- **Lemma 3 & Corollary 4** (`Thresholds.lean`): Prefix threshold cliques, exact gap
  identity `Δ₀ = 2c + E - 1`, bad-vertex bound `|W_bad| ≤ 3Δ₀ + 3`, and Base Bound
  `R*(k, n) ≤ 2n + 2k - 3`.
- **Lemma 5** (`ThreeBlock.lean`): Zero-Threshold Three-Block Stability Lemma.
- **Proposition 6** (`Engine.lean`): Window Stopping-Time Engine (Optional Stopping
  identity, clean/dirty leaf bound, and Dyadic 1D Vitali Covering with sharp factor 3).
- **Theorems 1 & 2** (`MainTheorems.lean`):
  - `R_nn(n) ≤ 4n - 3 - ⌊n / (480 √(log₂ n))⌋` for all `n ≥ 2`.
  - `R*(k, n) ≤ 2n + 2k - 3 - ⌊k^{3/2} / (3900 √(n log₂ n))⌋` for all `2 ≤ k ≤ n`.
- **Lemma 7, Propositions 8 & 9** (`Barriers.lean`): Global Linearity of prefix counts
  (`|B(x) - x/4|, |R(x) - x/4| ≤ (19/6)Δ̃ + 13`), 2D Single-Cut Mod-4 Bipartite Barrier,
  and Balanced Anti-Diagonal Extremal Coloring on `K_{3n-2}`.
-/

namespace NonNestedRamsey

/-- Direct `Fin m` statement of Theorem 1: for any symmetric 2-coloring of ordered `K_m`
    with `m ≥ 4n - 3 - ⌊n / (480 √(log₂ n))⌋` (`n ≥ 2`), there exists a monochromatic
    non-nested matching of size `n` in `Fin m`. -/
theorem theorem_diag_fin {n m : ℕ} (hn : 2 ≤ n)
    (hm : 4 * n - 3 - ⌊(n : ℝ) / (480 * Real.sqrt (Real.logb 2 (n : ℝ)))⌋₊ ≤ m)
    (c : Fin m → Fin m → Color)
    (hsymm : ∀ i j : Fin m, c i j = c j i) :
    ∃ (col : Color) (M : Finset (Fin m × Fin m)),
      M.card = n ∧
      (∀ e ∈ M, e.1 < e.2 ∧ c e.1 e.2 = col) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 ∧
        ((e.1 < f.1 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ f.2 < e.2))) := by
  classical
  let χ : EdgeColoring m :=
    { color := fun u v =>
        if hu : u < m then
          if hv : v < m then c ⟨u, hu⟩ ⟨v, hv⟩ else .red
        else .red
      symm := fun u v => by
        by_cases hu : u < m <;> by_cases hv : v < m <;> simp [hu, hv, hsymm] }
  have hres := theorem_diag hn hm χ
  have liftM : ∀ (col : Color), n ≤ mu χ col (Finset.range m) →
      ∃ M : Finset (Fin m × Fin m), M.card = n ∧
        (∀ e ∈ M, e.1 < e.2 ∧ c e.1 e.2 = col) ∧
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
          e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 ∧
          ((e.1 < f.1 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ f.2 < e.2))) := by
    intro col hge
    obtain ⟨M0, hM0, hcard0⟩ := exists_matching_mu χ col (Finset.range m)
    obtain ⟨M1, hM1_sub, hM1_card⟩ := Finset.exists_subset_card_eq (hcard0 ▸ hge)
    have hM1 := hM0.subset hM1_sub
    let M : Finset (Fin m × Fin m) :=
      M1.attach.image (fun ⟨e, he⟩ =>
        (⟨e.1, Finset.mem_range.mp (hM1.1 e he).1⟩,
         ⟨e.2, Finset.mem_range.mp (hM1.1 e he).2.1⟩))
    have hinj : Function.Injective (fun (p : {e // e ∈ M1}) =>
        ((⟨p.1.1, Finset.mem_range.mp (hM1.1 p.1 p.2).1⟩ : Fin m),
         (⟨p.1.2, Finset.mem_range.mp (hM1.1 p.1 p.2).2.1⟩ : Fin m))) := by
      rintro ⟨⟨a1, a2⟩, ha⟩ ⟨⟨b1, b2⟩, hb⟩ heq
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      ext <;> [exact heq.1; exact heq.2]
    refine ⟨M, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hM1_card]
    · intro e he
      rw [Finset.mem_image] at he
      rcases he with ⟨⟨e0, he0⟩, _, rfl⟩
      obtain ⟨h1, h2, hlt, hcol⟩ := hM1.1 e0 he0
      have h1m := Finset.mem_range.mp h1
      have h2m := Finset.mem_range.mp h2
      refine ⟨hlt, ?_⟩
      simpa [χ, h1m, h2m] using hcol
    · intro e he f hf hne
      rw [Finset.mem_image] at he hf
      rcases he with ⟨⟨e0, he0⟩, _, rfl⟩
      rcases hf with ⟨⟨f0, hf0⟩, _, rfl⟩
      have hne0 : e0 ≠ f0 := by
        intro heq; apply hne
        subst heq; rfl
      obtain ⟨h11, h12, h21, h22, hord⟩ := hM1.2 e0 he0 f0 hf0 hne0
      refine ⟨Fin.ne_of_val_ne h11, Fin.ne_of_val_ne h12, Fin.ne_of_val_ne h21,
        Fin.ne_of_val_ne h22, ?_⟩
      rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
  rcases hres with hR | hB
  · obtain ⟨M, h1, h2, h3⟩ := liftM .red hR
    exact ⟨.red, M, h1, h2, h3⟩
  · obtain ⟨M, h1, h2, h3⟩ := liftM .blue hB
    exact ⟨.blue, M, h1, h2, h3⟩

/-- Direct `Fin m` statement of Theorem 2 (Off-Diagonal): for any symmetric 2-coloring of
    ordered `K_m` with `2 ≤ k ≤ n` and `m ≥ 2n + 2k - 3 - ⌊k^{3/2} / (3900 √(n log₂ n))⌋`,
    there exists a Red non-nested `k`-matching or a Blue non-nested `n`-matching in `Fin m`. -/
theorem theorem_offdiag_fin {k n m : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hm : 2 * n + 2 * k - 3 -
      ⌊((k : ℝ) ^ (3 / 2 : ℝ)) / (3900 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)))⌋₊ ≤ m)
    (c : Fin m → Fin m → Color)
    (hsymm : ∀ i j : Fin m, c i j = c j i) :
    (∃ M : Finset (Fin m × Fin m), M.card = k ∧
      (∀ e ∈ M, e.1 < e.2 ∧ c e.1 e.2 = .red) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 ∧
        ((e.1 < f.1 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ f.2 < e.2)))) ∨
    (∃ M : Finset (Fin m × Fin m), M.card = n ∧
      (∀ e ∈ M, e.1 < e.2 ∧ c e.1 e.2 = .blue) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 ∧
        ((e.1 < f.1 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ f.2 < e.2)))) := by
  classical
  let χ : EdgeColoring m :=
    { color := fun u v =>
        if hu : u < m then
          if hv : v < m then c ⟨u, hu⟩ ⟨v, hv⟩ else .red
        else .red
      symm := fun u v => by
        by_cases hu : u < m <;> by_cases hv : v < m <;> simp [hu, hv, hsymm] }
  have hres := theorem_offdiag hk hkn hm χ
  have liftM : ∀ (col : Color) (sz : ℕ), sz ≤ mu χ col (Finset.range m) →
      ∃ M : Finset (Fin m × Fin m), M.card = sz ∧
        (∀ e ∈ M, e.1 < e.2 ∧ c e.1 e.2 = col) ∧
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
          e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 ∧
          ((e.1 < f.1 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ f.2 < e.2))) := by
    intro col sz hge
    obtain ⟨M0, hM0, hcard0⟩ := exists_matching_mu χ col (Finset.range m)
    obtain ⟨M1, hM1_sub, hM1_card⟩ := Finset.exists_subset_card_eq (hcard0 ▸ hge)
    have hM1 := hM0.subset hM1_sub
    let M : Finset (Fin m × Fin m) :=
      M1.attach.image (fun ⟨e, he⟩ =>
        (⟨e.1, Finset.mem_range.mp (hM1.1 e he).1⟩,
         ⟨e.2, Finset.mem_range.mp (hM1.1 e he).2.1⟩))
    have hinj : Function.Injective (fun (p : {e // e ∈ M1}) =>
        ((⟨p.1.1, Finset.mem_range.mp (hM1.1 p.1 p.2).1⟩ : Fin m),
         (⟨p.1.2, Finset.mem_range.mp (hM1.1 p.1 p.2).2.1⟩ : Fin m))) := by
      rintro ⟨⟨a1, a2⟩, ha⟩ ⟨⟨b1, b2⟩, hb⟩ heq
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      ext <;> [exact heq.1; exact heq.2]
    refine ⟨M, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hM1_card]
    · intro e he
      rw [Finset.mem_image] at he
      rcases he with ⟨⟨e0, he0⟩, _, rfl⟩
      obtain ⟨h1, h2, hlt, hcol⟩ := hM1.1 e0 he0
      have h1m := Finset.mem_range.mp h1
      have h2m := Finset.mem_range.mp h2
      refine ⟨hlt, ?_⟩
      simpa [χ, h1m, h2m] using hcol
    · intro e he f hf hne
      rw [Finset.mem_image] at he hf
      rcases he with ⟨⟨e0, he0⟩, _, rfl⟩
      rcases hf with ⟨⟨f0, hf0⟩, _, rfl⟩
      have hne0 : e0 ≠ f0 := fun heq => hne (by subst heq; rfl)
      obtain ⟨h11, h12, h21, h22, hord⟩ := hM1.2 e0 he0 f0 hf0 hne0
      refine ⟨Fin.ne_of_val_ne h11, Fin.ne_of_val_ne h12, Fin.ne_of_val_ne h21,
        Fin.ne_of_val_ne h22, ?_⟩
      rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
  rcases hres with hR | hB
  · exact Or.inl (liftM .red k hR)
  · exact Or.inr (liftM .blue n hB)

end NonNestedRamsey
