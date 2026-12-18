import NonNestedRamsey.ThreeBlock
import Mathlib.Data.Real.Basic

/-!
# Section 4: Global Linearity (Lemma 7), 2D Mod-4 Barrier (Prop 8), and Extremal Coloring (Prop 9)

We formalize:
- `global_linearity_int` and `global_linearity` (Lemma 7):
  `|B(x) - x / 4| ≤ (19/6) Δ̃ + 13` and `|R(x) - x / 4| ≤ (19/6) Δ̃ + 13`.
- `mod4_bipartite_barrier` (Proposition 8):
  On `M[i, j] = Red iff (i + j) % 4 < 2`, every monochromatic strictly increasing
  chain in `R_{a, b} = [k - a, k) × [0, b)` has length `≤ (a + b + 3) / 4`.
- `antidiag_extremal_coloring` (Proposition 9):
  On `K_{3n-2}` with `(u, v)` Red iff `u + v ≤ 3n - 3`, `μ_R = μ_B = n - 1`.
-/

namespace NonNestedRamsey

open Finset

/-! ### Lemma 7: Global Linearity of Prefix Counts -/

/-- Scaled deviation `H(x) = 4 * B(x) - x` in `ℤ`. -/
private noncomputable def H_dev {m : ℕ} (χ : EdgeColoring m) (x : ℕ) : ℤ :=
  4 * (B_pre χ x : ℤ) - (x : ℤ)

private lemma H_dev_zero {m : ℕ} (χ : EdgeColoring m) : H_dev χ 0 = 0 := by
  simp [H_dev]

private lemma H_dev_step {m : ℕ} (χ : EdgeColoring m) (x : ℕ) :
    |H_dev χ (x + 1) - H_dev χ x| ≤ 3 := by
  have hstep := B_pre_step χ x
  simp only [H_dev]
  rw [abs_le]
  constructor <;> omega

private lemma H_dev_second_diff_fwd {m : ℕ} (χ : EdgeColoring m) {x k : ℕ}
    (hxk : k ≤ x) (hx2k : x + 2 * k ≤ m)
    {Δ_tilde : ℤ} (hΔ : Delta0 χ ≤ Δ_tilde) :
    |2 * H_dev χ x - H_dev χ (x + k) - H_dev χ (x - k)| ≤ 6 * Δ_tilde + 22 := by
  have h3 := (threeBlock_gen χ (x - k) k).2.2.1
  have h1 : x - k + k = x := by omega
  have h2 : x - k + 2 * k = x + k := by omega
  have h3_end : x - k + 3 * k = x + 2 * k := by omega
  rw [h1, h2, h3_end] at h3
  have hΔI := Delta_int_le_Delta0_add_two χ (a := x - k) (b := x + 2 * k) (by omega) hx2k
  have heq : 2 * H_dev χ x - H_dev χ (x + k) - H_dev χ (x - k) =
      -4 * (B_int χ x (x + k) - B_int χ (x - k) x) := by
    simp only [H_dev, B_int]
    have hx_sub : ((x - k : ℕ) : ℤ) = (x : ℤ) - (k : ℤ) := by omega
    omega
  rw [heq, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
  omega

private lemma H_dev_second_diff_rev {m : ℕ} (χ : EdgeColoring m) {x k : ℕ}
    (hx2k : 2 * k ≤ x) (hxk : x + k ≤ m)
    {Δ_tilde : ℤ} (hΔ : Delta0 χ ≤ Δ_tilde) :
    |2 * H_dev χ x - H_dev χ (x + k) - H_dev χ (x - k)| ≤ 6 * Δ_tilde + 22 := by
  have h3 := (threeBlock_gen χ (x - 2 * k) k).1
  have h1 : x - 2 * k + k = x - k := by omega
  have h2 : x - 2 * k + 2 * k = x := by omega
  have h3_end : x - 2 * k + 3 * k = x + k := by omega
  rw [h1, h2, h3_end] at h3
  have hΔI := Delta_int_le_Delta0_add_two χ (a := x - 2 * k) (b := x + k) (by omega) hxk
  have heq : 2 * H_dev χ x - H_dev χ (x + k) - H_dev χ (x - k) =
      -4 * (B_int χ x (x + k) - B_int χ (x - k) x) := by
    simp only [H_dev, B_int]
    have hx_sub : ((x - k : ℕ) : ℤ) = (x : ℤ) - (k : ℤ) := by omega
    omega
  rw [heq, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 4)]
  omega

/-- Lemma 7 (integer form, Blue): `3 * |4 B(x) - x| ≤ 38 Δ̃ + 156`. -/
theorem global_linearity_blue_int {m n : ℕ} (χ : EdgeColoring m)
    (hR : R_pre χ m ≤ n - 1) (hB : B_pre χ m ≤ n - 1)
    {x : ℕ} (hxm : x ≤ m) :
    let Δ_tilde : ℤ := 4 * ((n - 1 : ℕ) : ℤ) - (m : ℤ)
    3 * |4 * (B_pre χ x : ℤ) - (x : ℤ)| ≤ 38 * Δ_tilde + 156 := by
  intro Δ_tilde
  have hΔ0_ge : -1 ≤ Delta0 χ := Delta_int_ge_neg_one χ (Nat.zero_le m)
  have hΔ0_le : Delta0 χ ≤ Δ_tilde := by
    rw [Delta0_eq]; simp only [Δ_tilde]; omega
  -- Small case m < 12
  by_cases hm12 : m < 12
  · have hB_half : 2 * B_pre χ x ≤ x := by
      have := mu_le_half χ .blue (Finset.range x)
      rw [Finset.card_range] at this
      exact this
    rcases abs_cases (4 * (B_pre χ x : ℤ) - (x : ℤ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  -- Main case m ≥ 12
  push Not at hm12
  have hHm : |H_dev χ m| ≤ Δ_tilde + 2 := by
    simp only [H_dev, Δ_tilde]
    rw [Delta0_eq] at hΔ0_ge
    rw [abs_le]; constructor <;> omega
  set k0 := m / 3
  have hk0_ge : 4 ≤ k0 := by omega
  have h3k0_le : 3 * k0 ≤ m := by omega
  have hm_sub : m - 3 * k0 ≤ 2 := by omega
  -- Bound |H(3*k0)| ≤ Δ_tilde + 8
  have hH3k0 : |H_dev χ (3 * k0)| ≤ Δ_tilde + 8 := by
    have hdiff : |H_dev χ m - H_dev χ (3 * k0)| ≤ 6 := by
      rcases (show m = 3 * k0 ∨ m = 3 * k0 + 1 ∨ m = 3 * k0 + 2 by omega) with h | h | h
      · have heq : H_dev χ m = H_dev χ (3 * k0) := congrArg (H_dev χ) h
        rw [heq, sub_self, abs_zero]; norm_num
      · have heq : H_dev χ m = H_dev χ (3 * k0 + 1) := congrArg (H_dev χ) h
        rw [heq]; have := H_dev_step χ (3 * k0); omega
      · have heq : H_dev χ m = H_dev χ (3 * k0 + 2) := congrArg (H_dev χ) h
        rw [heq]
        have s1 := H_dev_step χ (3 * k0)
        have s2 := H_dev_step χ (3 * k0 + 1)
        have htri : H_dev χ (3 * k0 + 2) - H_dev χ (3 * k0) =
            (H_dev χ (3 * k0 + 1 + 1) - H_dev χ (3 * k0 + 1)) +
            (H_dev χ (3 * k0 + 1) - H_dev χ (3 * k0)) := by ring
        rw [htri]
        exact le_trans (abs_add_le _ _) (by omega)
    have hsub_le := abs_sub_abs_le_abs_sub (H_dev χ (3 * k0)) (H_dev χ m)
    rw [abs_sub_comm] at hsub_le
    omega
  -- Second-difference bounds at k0 and 2*k0
  have hd1 := H_dev_second_diff_fwd χ (x := k0) (k := k0) (le_refl k0) (by omega) hΔ0_le
  have hd2 := H_dev_second_diff_rev χ (x := 2 * k0) (k := k0) (by omega) (by omega) hΔ0_le
  have hk0_sub : k0 - k0 = 0 := Nat.sub_self k0
  have hk0_add : k0 + k0 = 2 * k0 := by omega
  have h2k0_sub : 2 * k0 - k0 = k0 := by omega
  have h2k0_add : 2 * k0 + k0 = 3 * k0 := by omega
  rw [hk0_sub, hk0_add, H_dev_zero, sub_zero] at hd1
  rw [h2k0_sub, h2k0_add] at hd2
  -- Linear combinations give bounds on |H(k0)| and |H(2*k0)|
  have hHk0 : 3 * |H_dev χ k0| ≤ 19 * Δ_tilde + 74 := by
    rw [abs_le] at hd1 hd2 hH3k0
    rcases abs_cases (H_dev χ k0) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have hH2k0 : 3 * |H_dev χ (2 * k0)| ≤ 20 * Δ_tilde + 82 := by
    rw [abs_le] at hd1 hd2 hH3k0
    rcases abs_cases (H_dev χ (2 * k0)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  -- Maximize |H(y)| over y ∈ range (m + 1)
  have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨xstar, hxstar_mem, hxstar_max⟩ :=
    Finset.exists_max_image (Finset.range (m + 1)) (fun y => |H_dev χ y|) hne
  have hxstar_le : xstar ≤ m := by have := Finset.mem_range.mp hxstar_mem; omega
  have hx_le_M : |H_dev χ x| ≤ |H_dev χ xstar| :=
    hxstar_max x (Finset.mem_range.mpr (by omega))
  set M := |H_dev χ xstar|
  have hM_bound : 3 * M ≤ 38 * Δ_tilde + 156 := by
    -- Helper: if |2 H(x*) - H(a) - H(b)| ≤ 6 Δ_tilde + 22 with b ≤ m, then M ≤ 6 Δ_tilde + 22 + |H(a)|
    have hstep_max : ∀ a b, b ≤ m →
        |2 * H_dev χ xstar - H_dev χ a - H_dev χ b| ≤ 6 * Δ_tilde + 22 →
        M ≤ 6 * Δ_tilde + 22 + |H_dev χ a| := by
      intro a b hbm hdiff
      have hHb : |H_dev χ b| ≤ M := hxstar_max b (Finset.mem_range.mpr (by omega))
      rw [abs_le] at hdiff
      have h1 : 2 * H_dev χ xstar ≤ 6 * Δ_tilde + 22 + H_dev χ a + H_dev χ b := by omega
      have h2 : -(6 * Δ_tilde + 22) + H_dev χ a + H_dev χ b ≤ 2 * H_dev χ xstar := by omega
      have ha1 := le_abs_self (H_dev χ a)
      have ha2 := neg_le_abs (H_dev χ a)
      have hb1 := le_abs_self (H_dev χ b)
      have hb2 := neg_le_abs (H_dev χ b)
      simp only [M] at hHb ⊢
      rcases le_or_gt 0 (H_dev χ xstar) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hHb ⊢; omega
      · rw [abs_of_neg hneg] at hHb ⊢; omega
    by_cases htop : 3 * k0 < xstar
    · -- xstar ∈ {3*k0 + 1, 3*k0 + 2}, so m - xstar ≤ 1
      have hdiff : |H_dev χ m - H_dev χ xstar| ≤ 3 := by
        rcases (show m = xstar ∨ m = xstar + 1 by omega) with h | h
        · have heq : H_dev χ m = H_dev χ xstar := congrArg (H_dev χ) h
          rw [heq, sub_self, abs_zero]; norm_num
        · have heq : H_dev χ m = H_dev χ (xstar + 1) := congrArg (H_dev χ) h
          rw [heq]; exact H_dev_step χ xstar
      have hsub_le := abs_sub_abs_le_abs_sub (H_dev χ xstar) (H_dev χ m)
      rw [abs_sub_comm] at hsub_le
      change |H_dev χ xstar| - |H_dev χ m| ≤ |H_dev χ m - H_dev χ xstar| at hsub_le
      omega
    · push Not at htop
      by_cases hc1 : xstar ≤ k0
      · -- Case 1: 0 ≤ xstar ≤ k0, anchor a = 0, k = xstar
        have hdiff := H_dev_second_diff_fwd χ (x := xstar) (k := xstar) (le_refl _) (by omega) hΔ0_le
        rw [Nat.sub_self] at hdiff
        have hM1 := hstep_max 0 (xstar + xstar) (by omega) (by simpa [sub_sub, add_comm] using hdiff)
        rw [H_dev_zero, abs_zero] at hM1
        omega
      · push Not at hc1
        by_cases hc2 : xstar ≤ m / 2
        · -- Case 2: k0 < xstar ≤ m / 2, anchor a = k0, k = xstar - k0
          set k := xstar - k0
          have hdiff := H_dev_second_diff_fwd χ (x := xstar) (k := k) (by omega) (by omega) hΔ0_le
          have hsub : xstar - k = k0 := by omega
          rw [hsub] at hdiff
          have hM2 := hstep_max k0 (xstar + k) (by omega) (by
            have : 2 * H_dev χ xstar - H_dev χ k0 - H_dev χ (xstar + k) =
                2 * H_dev χ xstar - H_dev χ (xstar + k) - H_dev χ k0 := by ring
            rw [this]; exact hdiff)
          omega
        · push Not at hc2
          by_cases hc3 : xstar < 2 * k0
          · -- Case 3: m / 2 < xstar < 2*k0, anchor a = 2*k0, k = 2*k0 - xstar
            set k := 2 * k0 - xstar
            have hdiff := H_dev_second_diff_rev χ (x := xstar) (k := k) (by omega) (by omega) hΔ0_le
            have hadd : xstar + k = 2 * k0 := by omega
            rw [hadd] at hdiff
            have hM3 := hstep_max (2 * k0) (xstar - k) (by omega) hdiff
            omega
          · push Not at hc3
            -- Case 4: 2*k0 ≤ xstar ≤ 3*k0, anchor a = 3*k0, k = 3*k0 - xstar
            set k := 3 * k0 - xstar
            have hdiff := H_dev_second_diff_rev χ (x := xstar) (k := k) (by omega) (by omega) hΔ0_le
            have hadd : xstar + k = 3 * k0 := by omega
            rw [hadd] at hdiff
            have hM4 := hstep_max (3 * k0) (xstar - k) (by omega) hdiff
            omega
  have hM_ge : 3 * |4 * (B_pre χ x : ℤ) - (x : ℤ)| ≤ 3 * M := by
    change 3 * |H_dev χ x| ≤ 3 * |H_dev χ xstar|
    omega
  exact le_trans hM_ge hM_bound

/-- Lemma 7 (Global Linearity of Prefix Counts, real-valued statement from `paper.tex`). -/
theorem global_linearity {m n : ℕ} (χ : EdgeColoring m)
    (hR : R_pre χ m ≤ n - 1) (hB : B_pre χ m ≤ n - 1)
    {x : ℕ} (hxm : x ≤ m) :
    let Δ_tilde : ℝ := 4 * ((n - 1 : ℕ) : ℝ) - (m : ℝ)
    |(B_pre χ x : ℝ) - (x : ℝ) / 4| ≤ (19 / 6 : ℝ) * Δ_tilde + 13 ∧
    |(R_pre χ x : ℝ) - (x : ℝ) / 4| ≤ (19 / 6 : ℝ) * Δ_tilde + 13 := by
  intro Δ_tilde
  have hBlue := global_linearity_blue_int χ hR hB hxm
  have hRed := global_linearity_blue_int χ.swap (by rwa [R_pre_swap]) (by rwa [B_pre_swap]) hxm
  rw [B_pre_swap] at hRed
  constructor
  · have hRcast : (3 : ℝ) * |(4 : ℝ) * (B_pre χ x : ℝ) - (x : ℝ)| ≤
        38 * Δ_tilde + 156 := by
      have hcast : ((3 * |4 * (B_pre χ x : ℤ) - (x : ℤ)| : ℤ) : ℝ) ≤
          ((38 * (4 * ((n - 1 : ℕ) : ℤ) - (m : ℤ)) + 156 : ℤ) : ℝ) := by exact_mod_cast hBlue
      push_cast at hcast
      simpa only [Δ_tilde] using hcast
    have hmul : (4 : ℝ) * |(B_pre χ x : ℝ) - (x : ℝ) / 4| =
        |(4 : ℝ) * (B_pre χ x : ℝ) - (x : ℝ)| := by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul]
      congr 1; ring
    linarith
  · have hRcast : (3 : ℝ) * |(4 : ℝ) * (R_pre χ x : ℝ) - (x : ℝ)| ≤
        38 * Δ_tilde + 156 := by
      have hcast : ((3 * |4 * (R_pre χ x : ℤ) - (x : ℤ)| : ℤ) : ℝ) ≤
          ((38 * (4 * ((n - 1 : ℕ) : ℤ) - (m : ℤ)) + 156 : ℤ) : ℝ) := by exact_mod_cast hRed
      push_cast at hcast
      simpa only [Δ_tilde] using hcast
    have hmul : (4 : ℝ) * |(R_pre χ x : ℝ) - (x : ℝ) / 4| =
        |(4 : ℝ) * (R_pre χ x : ℝ) - (x : ℝ)| := by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul]
      congr 1; ring
    linarith

/-! ### Proposition 8: 2D Single-Cut Bipartite Mod-4 Barrier -/

/-- The `mod 4` bipartite coloring matrix `M[i, j] = Red` iff `(i + j) % 4 ∈ {0, 1}`. -/
def mod4Matrix (i j : ℕ) : Color :=
  if (i + j) % 4 < 2 then .red else .blue

/-- A strictly increasing monochromatic chain inside the bottom-left submatrix
    `R_{a, b} = [k - a, k) × [0, b)`. -/
def IsMonoIncChain (M : ℕ → ℕ → Color) (c : Color) (k a b : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ L, k - a ≤ p.1 ∧ p.1 < k ∧ p.2 < b ∧ M p.1 p.2 = c) ∧
  L.Pairwise (fun p q => p.1 < q.1 ∧ p.2 < q.2)

/-- Proposition 8 (2D Single-Cut Bipartite Barrier):
    For every `1 ≤ a, b ≤ k` and every color `c`, any strictly increasing
    monochromatic chain in `R_{a, b}` under `mod4Matrix` has length `≤ (a + b + 3) / 4`. -/
theorem mod4_bipartite_barrier {k a b : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (c : Color)
    {L : List (ℕ × ℕ)} (hL : IsMonoIncChain mod4Matrix c k a b L) :
    L.length ≤ (a + b + 3) / 4 := by
  by_cases hlen : L.length = 0
  · omega
  · -- Define s(t) = L[t].1 + L[t].2 and q(t) = s(t) / 4
    have hq_step : ∀ t (ht : t + 1 < L.length),
        (L[t].1 + L[t].2) / 4 + 1 ≤ (L[t + 1].1 + L[t + 1].2) / 4 := by
      intro t ht
      have hpair := List.pairwise_iff_getElem.mp hL.2 t (t + 1) (by omega) ht (by omega)
      have hc1 := (hL.1 L[t] (List.getElem_mem (by omega))).2.2.2
      have hc2 := (hL.1 L[t + 1] (List.getElem_mem ht)).2.2.2
      simp only [mod4Matrix] at hc1 hc2
      cases c <;> split_ifs at hc1 hc2 <;> try contradiction
      · omega
      · omega
    have hq_ind : ∀ t (ht : t < L.length),
        (L[0]'(by omega)).1 + (L[0]'(by omega)).2 -
          ((L[0]'(by omega)).1 + (L[0]'(by omega)).2) % 4 + 4 * t ≤
        (L[t].1 + L[t].2) - (L[t].1 + L[t].2) % 4 := by
      intro t
      induction t with
      | zero => intro _; omega
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have h2 := hq_step t ht
        omega
    have hlast := hq_ind (L.length - 1) (by omega)
    obtain ⟨h0_1, h0_2, h0_3, hc0⟩ := hL.1 (L[0]'(by omega)) (List.getElem_mem (by omega))
    obtain ⟨hl_1, hl_2, hl_3, hclast⟩ := hL.1 (L[L.length - 1]'(by omega)) (List.getElem_mem (by omega))
    simp only [mod4Matrix] at hc0 hclast
    cases c
    · split_ifs at hc0 hclast <;> omega
    · split_ifs at hc0 hclast <;> omega

/-! ### Proposition 9: Balanced Anti-Diagonal Extremal Coloring on `K_{3n-2}` -/

/-- Anti-diagonal 2-coloring of `K_{3n-2}` (0-indexed):
    edge `(u, v)` is Red iff `u + v ≤ 3n - 3`, Blue otherwise. -/
def antiDiagColoring (n : ℕ) : EdgeColoring (3 * n - 2) where
  color u v := if u + v ≤ 3 * n - 3 then .red else .blue
  symm u v := by simp [add_comm]

/-- Helper: any non-nested matching `M` in `range m` with all edges satisfying `e.1 + e.2 ≤ B`
    has `3 * M.card ≤ B + 2`. -/
private lemma card_le_of_edge_sum_bound {m B : ℕ} {χ : EdgeColoring m} {c : Color}
    {M : Finset (ℕ × ℕ)} (hM : IsNonNestedMatching χ c (Finset.range m) M)
    (hsum : ∀ e ∈ M, e.1 + e.2 ≤ B) :
    3 * M.card ≤ B + 2 := by
  by_cases hne : M.Nonempty
  · obtain ⟨emax, hemax_mem, hemax_max⟩ := Finset.exists_max_image M Prod.fst hne
    -- Every edge f ∈ M has f.1 ≤ emax.1 and f.2 ≤ emax.2
    have hle_fst : ∀ f ∈ M, f.1 ≤ emax.1 := fun f hf => hemax_max f hf
    have hle_snd : ∀ f ∈ M, f.2 ≤ emax.2 := by
      intro f hf
      by_cases hfeq : f = emax
      · rw [hfeq]
      · have hord := (hM.2 f hf emax hemax_mem hfeq).2.2.2.2
        have h1 := hle_fst f hf
        rcases hord with ⟨_, h2⟩ | ⟨h1', _⟩
        · exact le_of_lt h2
        · omega
    -- Left endpoints inject into range (emax.1 + 1), so M.card ≤ emax.1 + 1
    have hcard1 : M.card ≤ emax.1 + 1 := by
      have hinj : Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) := by
        intro e he f hf heq; by_contra hne'
        exact (hM.2 e he f hf hne').1 heq
      have hsub : M.image Prod.fst ⊆ Finset.range (emax.1 + 1) := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨f, hf, rfl⟩
        exact Finset.mem_range.mpr (by have := hle_fst f hf; omega)
      calc M.card = (M.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (emax.1 + 1)).card := Finset.card_le_card hsub
        _ = emax.1 + 1 := Finset.card_range _
    -- All 2 * M.card endpoints lie in range (emax.2 + 1), so 2 * M.card ≤ emax.2 + 1
    have hcard2 : 2 * M.card ≤ emax.2 + 1 := by
      have hM' : IsNonNestedMatching χ c (Finset.range (emax.2 + 1)) M := by
        refine ⟨fun f hf => ?_, hM.2⟩
        obtain ⟨_, _, hlt, hcol⟩ := hM.1 f hf
        have hf2 := hle_snd f hf
        exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega), hlt, hcol⟩
      have := hM'.card_le_half
      rwa [Finset.card_range] at this
    have hemax_sum := hsum emax hemax_mem
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    omega

/-- Proposition 9 (Balanced Anti-Diagonal Extremal Coloring on `K_{3n-2}`):
    For all `n ≥ 2`, `R(3n - 2) = n - 1` and `B(3n - 2) = n - 1`. -/
theorem antidiag_extremal_coloring {n : ℕ} (hn : 2 ≤ n) :
    R_pre (antiDiagColoring n) (3 * n - 2) = n - 1 ∧
    B_pre (antiDiagColoring n) (3 * n - 2) = n - 1 := by
  set χ := antiDiagColoring n
  constructor
  · -- Red = n - 1
    apply le_antisymm
    · apply mu_le_of_forall
      intro M hM
      have hsum : ∀ e ∈ M, e.1 + e.2 ≤ 3 * n - 3 := by
        intro e he
        have hcol := (hM.1 e he).2.2.2
        simp only [χ, antiDiagColoring] at hcol
        split_ifs at hcol with h
        exact h
      have h3 := card_le_of_edge_sum_bound hM hsum
      omega
    · -- Witness M_R = {(i, n - 1 + i) | i < n - 1}
      set M_R := (Finset.range (n - 1)).image (fun i => (i, n - 1 + i))
      have hinj : Set.InjOn (fun i => (i, n - 1 + i)) (Finset.range (n - 1) : Set ℕ) := by
        intro i _ j _ heq; exact congrArg Prod.fst heq
      have hcard : M_R.card = n - 1 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      rw [← hcard]
      apply card_le_mu
      constructor
      · intro e he
        rw [Finset.mem_image] at he
        rcases he with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        refine ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega), by omega, ?_⟩
        simp only [χ, antiDiagColoring]
        split_ifs with h
        · rfl
        · omega
      · intro e he f hf hne
        rw [Finset.mem_image] at he hf
        rcases he with ⟨i, hi, rfl⟩
        rcases hf with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hi hj
        have hij : i ≠ j := fun h => hne (by rw [h])
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
  · -- Blue = n - 1
    apply le_antisymm
    · apply mu_le_of_forall
      intro M hM
      -- Reverse around N = 3 * n - 3
      set N := 3 * n - 3
      have hbound : ∀ x ∈ Finset.range (3 * n - 2), x ≤ N := by
        intro x hx; rw [Finset.mem_range] at hx; omega
      obtain ⟨hMrev, hcardrev⟩ := hM.reverse hbound
      have himg : (Finset.range (3 * n - 2)).image (fun x => N - x) = Finset.range (3 * n - 2) := by
        have h1 : Finset.range (3 * n - 2) = Finset.Ico 0 (3 * n - 2) := by
          ext x; simp [Finset.mem_range, Finset.mem_Ico]
        rw [h1, image_sub_Ico (by omega)]
        congr 1 <;> omega
      rw [himg] at hMrev
      have hsum : ∀ e' ∈ M.image (fun e => (N - e.2, N - e.1)), e'.1 + e'.2 ≤ 3 * n - 4 := by
        intro e' he'
        rw [Finset.mem_image] at he'
        rcases he' with ⟨e, he, rfl⟩
        have hcol := (hM.1 e he).2.2.2
        have he1 := hbound e.1 (hM.1 e he).1
        have he2 := hbound e.2 (hM.1 e he).2.1
        simp only [χ, antiDiagColoring] at hcol
        split_ifs at hcol with h
        omega
      have h3 := card_le_of_edge_sum_bound hMrev hsum
      rw [hcardrev] at h3
      omega
    · -- Witness M_B = {(n + i, 2 * n - 1 + i) | i < n - 1}
      set M_B := (Finset.range (n - 1)).image (fun i => (n + i, 2 * n - 1 + i))
      have hinj : Set.InjOn (fun i => (n + i, 2 * n - 1 + i)) (Finset.range (n - 1) : Set ℕ) := by
        intro i _ j _ heq; have := congrArg Prod.fst heq; simp at this; omega
      have hcard : M_B.card = n - 1 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      rw [← hcard]
      apply card_le_mu
      constructor
      · intro e he
        rw [Finset.mem_image] at he
        rcases he with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        refine ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega), by omega, ?_⟩
        simp only [χ, antiDiagColoring]
        split_ifs with h
        · omega
        · rfl
      · intro e he f hf hne
        rw [Finset.mem_image] at he hf
        rcases he with ⟨i, hi, rfl⟩
        rcases hf with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hi hj
        have hij : i ≠ j := fun h => hne (by rw [h])
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩

end NonNestedRamsey
