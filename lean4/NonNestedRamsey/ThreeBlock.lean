import NonNestedRamsey.SuperCrossing

/-!
# Lemma 5 (Zero-Threshold Three-Block Stability Lemma)

For three consecutive blocks of equal length `k`:
`X = [x0, x0 + k)`, `Y = [x0 + k, x0 + 2k)`, `Z = [x0 + 2k, x0 + 3k)`, `I = [x0, x0 + 3k)`,
we prove:
- `threeBlock_fwd` (eq:3b-fwd):
  `3k - 1 ≤ 2 μ_R(I) + μ_B(I) + 2 μ_B(X ∪ Y) - μ_B(X)`
- `threeBlock_rev` (eq:3b-rev):
  `3k - 1 ≤ 2 μ_R(I) + μ_B(I) + 2 μ_B(Y ∪ Z) - μ_B(Z)`
- `threeBlock_gen` (eq:3b-gen):
  `2 * |B(Z) - B(Y)| ≤ 3 Δ(I) + 5` (and same for `R`, and `(Y, X)`)
- `threeBlock_even` (eq:3b-even):
  For even `k`, `|D(Z) - D(Y)| ≤ 3 Δ(I) + 2` and `|D(Y) - D(X)| ≤ 3 Δ(I) + 2`.
-/

namespace NonNestedRamsey

open Finset

/-- Lemma 5 (eq:3b-fwd): Direct forward three-block matching inequality. -/
theorem threeBlock_fwd {m : ℕ} (χ : EdgeColoring m) (x0 k : ℕ) :
    (3 * (k : ℤ) - 1) ≤
      2 * (mu χ .red (Finset.Ico x0 (x0 + 3 * k)) : ℤ) +
      (mu χ .blue (Finset.Ico x0 (x0 + 3 * k)) : ℤ) +
      2 * (mu χ .blue (Finset.Ico x0 (x0 + 2 * k)) : ℤ) -
      (mu χ .blue (Finset.Ico x0 (x0 + k)) : ℤ) := by
  set F := crossingEdges x0 (2 * k) k
  set F_R := F.filter (fun e => χ.color e.1 e.2 = .red)
  set F_B := F.filter (fun e => χ.color e.1 e.2 = .blue)
  set r := F_R.card
  set b := F_B.card
  have hrb : r + b = k := by
    have hdisj : Disjoint F_R F_B := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hunion : F_R ∪ F_B = F := by
      ext e
      simp only [F_R, F_B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        rcases (χ.color e.1 e.2).eq_red_or_blue with hc | hc
        · exact Or.inl ⟨he, hc⟩
        · exact Or.inr ⟨he, hc⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, crossingEdges_card]
  have hsc := superCrossing_red χ (a := x0) (u := 2 * k) (v := k) (k := k) (by omega) (le_refl k)
  have hI_eq : x0 + 2 * k + k = x0 + 3 * k := by omega
  have hmin : min (2 * k - k) ((2 * k - r) / 2) = (2 * k - r) / 2 := by
    apply min_eq_right; omega
  have hsc' : r + (2 * k - r) / 2 ≤
      mu χ .red (Finset.Ico x0 (x0 + 3 * k)) + mu χ .blue (Finset.Ico x0 (x0 + 2 * k)) := by
    simpa only [F, F_R, r, hI_eq, hmin] using hsc
  -- Now prove Blue bound: mu_B(X) + b ≤ mu_B(I)
  have hFB_valid : IsNonNestedMatching χ .blue (Finset.Ico (x0 + k) (x0 + 3 * k)) F_B := by
    constructor
    · intro e he
      have heF := (Finset.mem_filter.mp he).1
      have hcol := (Finset.mem_filter.mp he).2
      obtain ⟨i, hi, rfl⟩ := crossingEdges_mem_iff.mp heF
      refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, hcol⟩
    · intro e he f hf hne
      have heF := (Finset.mem_filter.mp he).1
      have hfF := (Finset.mem_filter.mp hf).1
      obtain ⟨i, hi, rfl⟩ := crossingEdges_mem_iff.mp heF
      obtain ⟨j, hj, rfl⟩ := crossingEdges_mem_iff.mp hfF
      have hij : i ≠ j := fun h => hne (by rw [h])
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  have hb_le : b ≤ mu χ .blue (Finset.Ico (x0 + k) (x0 + 3 * k)) := card_le_mu hFB_valid
  have hsep : ∀ x ∈ Finset.Ico x0 (x0 + k), ∀ y ∈ Finset.Ico (x0 + k) (x0 + 3 * k), x < y := by
    intro x hx y hy
    rw [Finset.mem_Ico] at hx hy; omega
  have hunion_I : Finset.Ico x0 (x0 + k) ∪ Finset.Ico (x0 + k) (x0 + 3 * k) =
      Finset.Ico x0 (x0 + 3 * k) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  have hblue_sup := mu_superadd χ .blue hsep
  rw [hunion_I] at hblue_sup
  have hblue_bound : mu χ .blue (Finset.Ico x0 (x0 + k)) + b ≤
      mu χ .blue (Finset.Ico x0 (x0 + 3 * k)) := by omega
  -- Eliminate r and b
  omega

/-- Lemma 5 (eq:3b-rev): Direct reverse three-block matching inequality. -/
theorem threeBlock_rev {m : ℕ} (χ : EdgeColoring m) (x0 k : ℕ) :
    (3 * (k : ℤ) - 1) ≤
      2 * (mu χ .red (Finset.Ico x0 (x0 + 3 * k)) : ℤ) +
      (mu χ .blue (Finset.Ico x0 (x0 + 3 * k)) : ℤ) +
      2 * (mu χ .blue (Finset.Ico (x0 + k) (x0 + 3 * k)) : ℤ) -
      (mu χ .blue (Finset.Ico (x0 + 2 * k) (x0 + 3 * k)) : ℤ) := by
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.cast_zero, mul_zero, add_zero, Finset.Ico_self, mu_empty]
    omega
  · set N := 2 * x0 + 3 * k - 1
    have hfwd := threeBlock_fwd (χ.reverse N) x0 k
    have hI : mu (χ.reverse N) .red (Finset.Ico x0 (x0 + 3 * k)) =
        mu χ .red (Finset.Ico x0 (x0 + 3 * k)) := by
      have himg : (Finset.Ico x0 (x0 + 3 * k)).image (fun x => N - x) =
          Finset.Ico x0 (x0 + 3 * k) := by
        rw [image_sub_Ico (by omega)]; congr 1 <;> omega
      conv_lhs => rw [← himg]
      exact mu_reverse χ .red _ N (fun x hx => by have := Finset.mem_Ico.mp hx; omega)
    have hIb : mu (χ.reverse N) .blue (Finset.Ico x0 (x0 + 3 * k)) =
        mu χ .blue (Finset.Ico x0 (x0 + 3 * k)) := by
      have himg : (Finset.Ico x0 (x0 + 3 * k)).image (fun x => N - x) =
          Finset.Ico x0 (x0 + 3 * k) := by
        rw [image_sub_Ico (by omega)]; congr 1 <;> omega
      conv_lhs => rw [← himg]
      exact mu_reverse χ .blue _ N (fun x hx => by have := Finset.mem_Ico.mp hx; omega)
    have hYZ : mu (χ.reverse N) .blue (Finset.Ico x0 (x0 + 2 * k)) =
        mu χ .blue (Finset.Ico (x0 + k) (x0 + 3 * k)) := by
      have himg : (Finset.Ico (x0 + k) (x0 + 3 * k)).image (fun x => N - x) =
          Finset.Ico x0 (x0 + 2 * k) := by
        rw [image_sub_Ico (by omega)]; congr 1 <;> omega
      rw [← himg]
      exact mu_reverse χ .blue _ N (fun x hx => by have := Finset.mem_Ico.mp hx; omega)
    have hZ : mu (χ.reverse N) .blue (Finset.Ico x0 (x0 + k)) =
        mu χ .blue (Finset.Ico (x0 + 2 * k) (x0 + 3 * k)) := by
      have himg : (Finset.Ico (x0 + 2 * k) (x0 + 3 * k)).image (fun x => N - x) =
          Finset.Ico x0 (x0 + k) := by
        rw [image_sub_Ico (by omega)]; congr 1 <;> omega
      rw [← himg]
      exact mu_reverse χ .blue _ N (fun x hx => by have := Finset.mem_Ico.mp hx; omega)
    rw [hI, hIb, hYZ, hZ] at hfwd
    exact hfwd

/-- Key linear step from `threeBlock_fwd`:
    `2 * (B(Z) - B(Y)) ≤ 3 Δ(X) + 2 Δ(Y) + 2 Δ(Z) + 2 + (k % 2)`. -/
lemma threeBlock_B_diff_fwd {m : ℕ} (χ : EdgeColoring m) (x0 k : ℕ) :
    2 * (B_int χ (x0 + 2 * k) (x0 + 3 * k) - B_int χ (x0 + k) (x0 + 2 * k)) ≤
      3 * Delta_int χ x0 (x0 + k) +
      2 * Delta_int χ (x0 + k) (x0 + 2 * k) +
      2 * Delta_int χ (x0 + 2 * k) (x0 + 3 * k) + 2 + ((k % 2 : ℕ) : ℤ) := by
  have hfwd := threeBlock_fwd χ x0 k
  have hR_I := mu_le_R_int χ (a := x0) (b := x0 + 3 * k) (by omega)
  have hB_I := mu_le_B_int χ (a := x0) (b := x0 + 3 * k) (by omega)
  have hB_XY := mu_le_B_int χ (a := x0) (b := x0 + 2 * k) (by omega)
  have hR_X := mu_le_R_int χ (a := x0) (b := x0 + k) (by omega)
  have hpig_X := mu_pigeonhole χ x0 (x0 + k)
  have hR_split : R_int χ x0 (x0 + 3 * k) =
      R_int χ x0 (x0 + k) + R_int χ (x0 + k) (x0 + 2 * k) + R_int χ (x0 + 2 * k) (x0 + 3 * k) := by
    rw [R_int_add, R_int_add]
  have hB_split : B_int χ x0 (x0 + 3 * k) =
      B_int χ x0 (x0 + k) + B_int χ (x0 + k) (x0 + 2 * k) + B_int χ (x0 + 2 * k) (x0 + 3 * k) := by
    rw [B_int_add, B_int_add]
  have hB_XY_split : B_int χ x0 (x0 + 2 * k) =
      B_int χ x0 (x0 + k) + B_int χ (x0 + k) (x0 + 2 * k) :=
    (B_int_add χ x0 (x0 + k) (x0 + 2 * k)).symm
  simp only [Delta_int]
  omega

/-- Key linear step from `threeBlock_rev`:
    `2 * (B(X) - B(Y)) ≤ 2 Δ(X) + 2 Δ(Y) + 3 Δ(Z) + 2 + (k % 2)`. -/
lemma threeBlock_B_diff_rev {m : ℕ} (χ : EdgeColoring m) (x0 k : ℕ) :
    2 * (B_int χ x0 (x0 + k) - B_int χ (x0 + k) (x0 + 2 * k)) ≤
      2 * Delta_int χ x0 (x0 + k) +
      2 * Delta_int χ (x0 + k) (x0 + 2 * k) +
      3 * Delta_int χ (x0 + 2 * k) (x0 + 3 * k) + 2 + ((k % 2 : ℕ) : ℤ) := by
  have hrev := threeBlock_rev χ x0 k
  have hR_I := mu_le_R_int χ (a := x0) (b := x0 + 3 * k) (by omega)
  have hB_I := mu_le_B_int χ (a := x0) (b := x0 + 3 * k) (by omega)
  have hB_YZ := mu_le_B_int χ (a := x0 + k) (b := x0 + 3 * k) (by omega)
  have hR_Z := mu_le_R_int χ (a := x0 + 2 * k) (b := x0 + 3 * k) (by omega)
  have hpig_Z := mu_pigeonhole χ (x0 + 2 * k) (x0 + 3 * k)
  have hR_split : R_int χ x0 (x0 + 3 * k) =
      R_int χ x0 (x0 + k) + R_int χ (x0 + k) (x0 + 2 * k) + R_int χ (x0 + 2 * k) (x0 + 3 * k) := by
    rw [R_int_add, R_int_add]
  have hB_split : B_int χ x0 (x0 + 3 * k) =
      B_int χ x0 (x0 + k) + B_int χ (x0 + k) (x0 + 2 * k) + B_int χ (x0 + 2 * k) (x0 + 3 * k) := by
    rw [B_int_add, B_int_add]
  have hB_YZ_split : B_int χ (x0 + k) (x0 + 3 * k) =
      B_int χ (x0 + k) (x0 + 2 * k) + B_int χ (x0 + 2 * k) (x0 + 3 * k) :=
    (B_int_add χ (x0 + k) (x0 + 2 * k) (x0 + 3 * k)).symm
  simp only [Delta_int]
  omega

/-- Lemma 5 (eq:3b-gen): General `k ≥ 1` prefix stability (doubled to stay in `ℤ`). -/
theorem threeBlock_gen {m : ℕ} (χ : EdgeColoring m) (x0 k : ℕ) :
    2 * |B_int χ (x0 + 2 * k) (x0 + 3 * k) - B_int χ (x0 + k) (x0 + 2 * k)| ≤
      3 * Delta_int χ x0 (x0 + 3 * k) + 5 ∧
    2 * |R_int χ (x0 + 2 * k) (x0 + 3 * k) - R_int χ (x0 + k) (x0 + 2 * k)| ≤
      3 * Delta_int χ x0 (x0 + 3 * k) + 5 ∧
    2 * |B_int χ (x0 + k) (x0 + 2 * k) - B_int χ x0 (x0 + k)| ≤
      3 * Delta_int χ x0 (x0 + 3 * k) + 5 ∧
    2 * |R_int χ (x0 + k) (x0 + 2 * k) - R_int χ x0 (x0 + k)| ≤
      3 * Delta_int χ x0 (x0 + 3 * k) + 5 := by
  have hBf := threeBlock_B_diff_fwd χ x0 k
  have hRf : 2 * (R_int χ (x0 + 2 * k) (x0 + 3 * k) - R_int χ (x0 + k) (x0 + 2 * k)) ≤
      3 * Delta_int χ x0 (x0 + k) + 2 * Delta_int χ (x0 + k) (x0 + 2 * k) +
      2 * Delta_int χ (x0 + 2 * k) (x0 + 3 * k) + 2 + ((k % 2 : ℕ) : ℤ) := by
    simpa only [B_int_swap, Delta_int_swap] using threeBlock_B_diff_fwd χ.swap x0 k
  have hBr := threeBlock_B_diff_rev χ x0 k
  have hRr : 2 * (R_int χ x0 (x0 + k) - R_int χ (x0 + k) (x0 + 2 * k)) ≤
      2 * Delta_int χ x0 (x0 + k) + 2 * Delta_int χ (x0 + k) (x0 + 2 * k) +
      3 * Delta_int χ (x0 + 2 * k) (x0 + 3 * k) + 2 + ((k % 2 : ℕ) : ℤ) := by
    simpa only [B_int_swap, Delta_int_swap] using threeBlock_B_diff_rev χ.swap x0 k
  have hΔ1 := Delta_int_ge_neg_one χ (a := x0) (b := x0 + k) (by omega)
  have hΔ2 := Delta_int_ge_neg_one χ (a := x0 + k) (b := x0 + 2 * k) (by omega)
  have hΔ3 := Delta_int_ge_neg_one χ (a := x0 + 2 * k) (b := x0 + 3 * k) (by omega)
  have hΔ_sum : Delta_int χ x0 (x0 + 3 * k) =
      Delta_int χ x0 (x0 + k) + Delta_int χ (x0 + k) (x0 + 2 * k) +
      Delta_int χ (x0 + 2 * k) (x0 + 3 * k) := by
    rw [Delta_int_add, Delta_int_add]
  have hmod : ((k % 2 : ℕ) : ℤ) ≤ 1 := by omega
  have hrel_ZY : 2 * (R_int χ (x0 + 2 * k) (x0 + 3 * k) + B_int χ (x0 + 2 * k) (x0 + 3 * k)) -
      2 * (R_int χ (x0 + k) (x0 + 2 * k) + B_int χ (x0 + k) (x0 + 2 * k)) =
      Delta_int χ (x0 + 2 * k) (x0 + 3 * k) - Delta_int χ (x0 + k) (x0 + 2 * k) := by
    simp only [Delta_int]; omega
  have hrel_XY : 2 * (R_int χ x0 (x0 + k) + B_int χ x0 (x0 + k)) -
      2 * (R_int χ (x0 + k) (x0 + 2 * k) + B_int χ (x0 + k) (x0 + 2 * k)) =
      Delta_int χ x0 (x0 + k) - Delta_int χ (x0 + k) (x0 + 2 * k) := by
    simp only [Delta_int]; omega
  have h2abs : ∀ (a b : ℤ), 2 * a ≤ b → -b ≤ 2 * a → 2 * |a| ≤ b := fun a b h1 h2 => by
    rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  refine ⟨h2abs _ _ (by omega) (by omega), h2abs _ _ (by omega) (by omega),
          h2abs _ _ (by omega) (by omega), h2abs _ _ (by omega) (by omega)⟩

/-- Lemma 5 (eq:3b-even): Zero-threshold stability for even block length `k`. -/
theorem threeBlock_even {m : ℕ} (χ : EdgeColoring m) (x0 k : ℕ) (heven : Even k) :
    |D_int χ (x0 + 2 * k) (x0 + 3 * k) - D_int χ (x0 + k) (x0 + 2 * k)| ≤
      3 * Delta_int χ x0 (x0 + 3 * k) + 2 ∧
    |D_int χ (x0 + k) (x0 + 2 * k) - D_int χ x0 (x0 + k)| ≤
      3 * Delta_int χ x0 (x0 + 3 * k) + 2 := by
  rcases heven with ⟨q, hq⟩
  have hmod : k % 2 = 0 := by omega
  have hBf := threeBlock_B_diff_fwd χ x0 k
  have hRf : 2 * (R_int χ (x0 + 2 * k) (x0 + 3 * k) - R_int χ (x0 + k) (x0 + 2 * k)) ≤
      3 * Delta_int χ x0 (x0 + k) + 2 * Delta_int χ (x0 + k) (x0 + 2 * k) +
      2 * Delta_int χ (x0 + 2 * k) (x0 + 3 * k) + 2 + ((k % 2 : ℕ) : ℤ) := by
    simpa only [B_int_swap, Delta_int_swap] using threeBlock_B_diff_fwd χ.swap x0 k
  have hBr := threeBlock_B_diff_rev χ x0 k
  have hRr : 2 * (R_int χ x0 (x0 + k) - R_int χ (x0 + k) (x0 + 2 * k)) ≤
      2 * Delta_int χ x0 (x0 + k) + 2 * Delta_int χ (x0 + k) (x0 + 2 * k) +
      3 * Delta_int χ (x0 + 2 * k) (x0 + 3 * k) + 2 + ((k % 2 : ℕ) : ℤ) := by
    simpa only [B_int_swap, Delta_int_swap] using threeBlock_B_diff_rev χ.swap x0 k
  rw [hmod] at hBf hRf hBr hRr
  have hΔ1 := Delta_int_nonneg_of_even χ (a := x0) (b := x0 + k) (by omega) ⟨q, by omega⟩
  have hΔ2 := Delta_int_nonneg_of_even χ (a := x0 + k) (b := x0 + 2 * k) (by omega) ⟨q, by omega⟩
  have hΔ3 := Delta_int_nonneg_of_even χ (a := x0 + 2 * k) (b := x0 + 3 * k) (by omega) ⟨q, by omega⟩
  have hΔ_sum : Delta_int χ x0 (x0 + 3 * k) =
      Delta_int χ x0 (x0 + k) + Delta_int χ (x0 + k) (x0 + 2 * k) +
      Delta_int χ (x0 + 2 * k) (x0 + 3 * k) := by
    rw [Delta_int_add, Delta_int_add]
  have hD_def1 : D_int χ (x0 + 2 * k) (x0 + 3 * k) - D_int χ (x0 + k) (x0 + 2 * k) =
      (B_int χ (x0 + 2 * k) (x0 + 3 * k) - B_int χ (x0 + k) (x0 + 2 * k)) -
      (R_int χ (x0 + 2 * k) (x0 + 3 * k) - R_int χ (x0 + k) (x0 + 2 * k)) := by
    simp only [D_int]; ring
  have hD_def2 : D_int χ (x0 + k) (x0 + 2 * k) - D_int χ x0 (x0 + k) =
      (B_int χ (x0 + k) (x0 + 2 * k) - B_int χ x0 (x0 + k)) -
      (R_int χ (x0 + k) (x0 + 2 * k) - R_int χ x0 (x0 + k)) := by
    simp only [D_int]; ring
  have hrel_ZY : 2 * (R_int χ (x0 + 2 * k) (x0 + 3 * k) + B_int χ (x0 + 2 * k) (x0 + 3 * k)) -
      2 * (R_int χ (x0 + k) (x0 + 2 * k) + B_int χ (x0 + k) (x0 + 2 * k)) =
      Delta_int χ (x0 + 2 * k) (x0 + 3 * k) - Delta_int χ (x0 + k) (x0 + 2 * k) := by
    simp only [Delta_int]; omega
  have hrel_XY : 2 * (R_int χ x0 (x0 + k) + B_int χ x0 (x0 + k)) -
      2 * (R_int χ (x0 + k) (x0 + 2 * k) + B_int χ (x0 + k) (x0 + 2 * k)) =
      Delta_int χ x0 (x0 + k) - Delta_int χ (x0 + k) (x0 + 2 * k) := by
    simp only [Delta_int]; omega
  constructor <;> rw [abs_le] <;> constructor <;> omega

end NonNestedRamsey
