import NonNestedRamsey.Engine
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Theorems 1 and 2: Breaking the `4n - O(1)` and `2n + 2k - O(1)` Barriers

We formalize the two main theorems of the paper verbatim:
- **Theorem 1 (`R_nn_le` / `theorem_diag`):** For every integer `n ≥ 2`,
  `R_nn(n) ≤ 4n - 3 - ⌊n / (480 √(log₂ n))⌋`.
- **Theorem 2 (`R_star_le` / `theorem_offdiag`):** For all integers `2 ≤ k ≤ n`,
  `R*(k, n) ≤ 2n + 2k - 3 - ⌊k^{3/2} / (3900 √(n log₂ n))⌋`.
-/

namespace NonNestedRamsey

open Finset Real

/-! ### Helper Lemmas on Powers, `Real.logb 2`, `s0_exp`, and Discrete IVT -/

/-- Existence of the dyadic stopping level `s0_exp` with `2^s0_exp ∈ [2/τ, 4/τ)` and
    `s0_exp + 1 ≤ J`, whenever `0 < τ ≤ 1` and `8 / τ ≤ 2^J`. -/
lemma exists_s0_exp {τ : ℝ} {J : ℕ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (hfit : 8 / τ ≤ ((2 ^ J : ℕ) : ℝ)) :
    ∃ s0_exp : ℕ, 1 ≤ s0_exp ∧
      2 / τ ≤ ((2 ^ s0_exp : ℕ) : ℝ) ∧
      ((2 ^ s0_exp : ℕ) : ℝ) < 4 / τ ∧
      s0_exp + 1 ≤ J := by
  classical
  have hex : ∃ e : ℕ, 2 / τ ≤ ((2 ^ e : ℕ) : ℝ) := by
    refine ⟨J, ?_⟩
    have : 2 / τ ≤ 8 / τ := by
      apply div_le_div_of_nonneg_right (by norm_num) (le_of_lt hτ_pos)
    linarith
  let s0_exp := Nat.find hex
  have hspec : 2 / τ ≤ ((2 ^ s0_exp : ℕ) : ℝ) := Nat.find_spec hex
  have hs0_pos : 1 ≤ s0_exp := by
    by_contra h0
    have heq : s0_exp = 0 := by omega
    rw [heq] at hspec
    simp only [pow_zero, Nat.cast_one] at hspec
    have : (2 : ℝ) ≤ 2 / τ := by
      rw [le_div_iff₀ hτ_pos]; linarith
    linarith
  have hprev : ((2 ^ (s0_exp - 1) : ℕ) : ℝ) < 2 / τ := by
    have hmin := Nat.find_min hex (show s0_exp - 1 < s0_exp by omega)
    exact lt_of_not_ge hmin
  have hpow_step : ((2 ^ s0_exp : ℕ) : ℝ) = 2 * ((2 ^ (s0_exp - 1) : ℕ) : ℝ) := by
    have : s0_exp = (s0_exp - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    push_cast; ring
  have h4 : 2 * (2 / τ) = 4 / τ := by ring
  have h8 : 2 * (4 / τ) = 8 / τ := by ring
  have hhi : ((2 ^ s0_exp : ℕ) : ℝ) < 4 / τ := by linarith
  have hle_J : s0_exp + 1 ≤ J := by
    have hpow_lt : ((2 ^ (s0_exp + 1) : ℕ) : ℝ) < ((2 ^ J : ℕ) : ℝ) := by
      have : ((2 ^ (s0_exp + 1) : ℕ) : ℝ) = 2 * ((2 ^ s0_exp : ℕ) : ℝ) := by
        push_cast [pow_succ]; ring
      linarith
    have hnat : 2 ^ (s0_exp + 1) < 2 ^ J := by exact_mod_cast hpow_lt
    have : s0_exp + 1 < J := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hnat
    omega
  exact ⟨s0_exp, hs0_pos, hspec, hhi, hle_J⟩

/-- For `J ≥ 8`, `400 * J < 4 ^ J` (hence `20 √J < 2^J`). -/
lemma four_hundred_mul_lt_four_pow {J : ℕ} (hJ : 8 ≤ J) : 400 * J < 4 ^ J := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- `Real.logb 2 (2 ^ k) = k`. -/
lemma logb_two_pow_nat (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

/-- `Real.logb 2 n ≤ n` for every natural number `n ≥ 1`. -/
lemma logb_two_le_self_nat {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
  have hlt : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast le_of_lt n.lt_two_pow_self
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)) hlt
  rwa [logb_two_pow_nat n] at hlog

/-- Discrete Intermediate Value Theorem for integer-valued functions with steps in `{-1, 0, 1}`. -/
lemma discrete_ivt {f : ℕ → ℤ} (hstep : ∀ t, |f (t + 1) - f t| ≤ 1)
    {a b : ℕ} {y : ℤ} (hy_lo : f b ≤ y) (hy_hi : y ≤ f a) :
    ∃ t, min a b ≤ t ∧ t ≤ max a b ∧ f t = y := by
  have hdown : ∀ (d : ℕ) (u : ℕ), f (u + d) ≤ y → y ≤ f u →
      ∃ t, u ≤ t ∧ t ≤ u + d ∧ f t = y := by
    intro d
    induction d with
    | zero =>
      intro u h1 h2
      simp only [add_zero] at h1
      exact ⟨u, le_refl _, by omega, by omega⟩
    | succ d ih =>
      intro u h1 h2
      by_cases hmid : y ≤ f (u + 1)
      · have h1' : f (u + 1 + d) ≤ y := by rwa [show u + 1 + d = u + (d + 1) by omega]
        obtain ⟨t, ht1, ht2, hft⟩ := ih (u + 1) h1' hmid
        exact ⟨t, by omega, by omega, hft⟩
      · push Not at hmid
        have hs := hstep u
        rw [abs_le] at hs
        exact ⟨u, le_refl _, by omega, by omega⟩
  have hup : ∀ (d : ℕ) (u : ℕ), f u ≤ y → y ≤ f (u + d) →
      ∃ t, u ≤ t ∧ t ≤ u + d ∧ f t = y := by
    intro d
    induction d with
    | zero =>
      intro u h1 h2
      simp only [add_zero] at h2
      exact ⟨u, le_refl _, by omega, by omega⟩
    | succ d ih =>
      intro u h1 h2
      by_cases hmid : f (u + 1) ≤ y
      · have h2' : y ≤ f (u + 1 + d) := by rwa [show u + 1 + d = u + (d + 1) by omega]
        obtain ⟨t, ht1, ht2, hft⟩ := ih (u + 1) hmid h2'
        exact ⟨t, by omega, by omega, hft⟩
      · push Not at hmid
        have hs := hstep u
        rw [abs_le] at hs
        exact ⟨u, le_refl _, by omega, by omega⟩
  rcases le_or_gt a b with hab | hba
  · obtain ⟨t, ht1, ht2, hft⟩ := hdown (b - a) a (by simpa [Nat.add_sub_of_le hab] using hy_lo) hy_hi
    exact ⟨t, by rw [min_eq_left hab]; exact ht1, by rw [max_eq_right hab]; omega, hft⟩
  · obtain ⟨t, ht1, ht2, hft⟩ := hup (a - b) b hy_lo (by simpa [Nat.add_sub_of_le (le_of_lt hba)] using hy_hi)
    exact ⟨t, by rw [min_eq_right (le_of_lt hba)]; exact ht1, by rw [max_eq_left (le_of_lt hba)]; omega, hft⟩

/-- Helper arithmetic for Theorem 1 Case 2. -/
private lemma diag_case2_arith {n N2 J : ℝ}
    (hn : 0 < n) (hJ : 0 < J) (hN2 : n / 2 < N2)
    (hlog_pos : 0 < Real.logb 2 n) (hJ_lt : J < (13 / 12 : ℝ) * Real.logb 2 n) :
    n / (480 * Real.sqrt (Real.logb 2 n)) < (7 * N2) / (1600 * Real.sqrt J) := by
  have hsq_J : Real.sqrt J < Real.sqrt ((13 / 12 : ℝ) * Real.logb 2 n) :=
    Real.sqrt_lt_sqrt (le_of_lt hJ) hJ_lt
  have hsq_mul : Real.sqrt ((13 / 12 : ℝ) * Real.logb 2 n) =
      Real.sqrt (13 / 12 : ℝ) * Real.sqrt (Real.logb 2 n) :=
    Real.sqrt_mul (by norm_num) _
  have hconst : (1600 : ℝ) * Real.sqrt (13 / 12 : ℝ) < 1680 := by
    have hsq : ((1600 : ℝ) * Real.sqrt (13 / 12 : ℝ)) ^ 2 < 1680 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (13 / 12 : ℝ)]
  have hsq_log_pos : 0 < Real.sqrt (Real.logb 2 n) := Real.sqrt_pos.mpr hlog_pos
  have hsq_J_pos : 0 < Real.sqrt J := Real.sqrt_pos.mpr hJ
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : n * (1600 * Real.sqrt J) < n * (1680 * Real.sqrt (Real.logb 2 n)) := by
    have : 1600 * Real.sqrt J < 1680 * Real.sqrt (Real.logb 2 n) := by
      calc 1600 * Real.sqrt J < 1600 * (Real.sqrt (13 / 12 : ℝ) * Real.sqrt (Real.logb 2 n)) := by
            rw [← hsq_mul]; exact mul_lt_mul_of_pos_left hsq_J (by norm_num)
        _ = (1600 * Real.sqrt (13 / 12 : ℝ)) * Real.sqrt (Real.logb 2 n) := by ring
        _ < 1680 * Real.sqrt (Real.logb 2 n) := mul_lt_mul_of_pos_right hconst hsq_log_pos
    exact mul_lt_mul_of_pos_left this hn
  have h2 : n * (1680 * Real.sqrt (Real.logb 2 n)) < 7 * N2 * (480 * Real.sqrt (Real.logb 2 n)) := by
    have : 1680 * n < 7 * N2 * 480 := by linarith
    nlinarith
  linarith

/-- Helper arithmetic for Theorem 2: `2048 * J ≤ k * N2`. -/
private lemma offdiag_2048_bound {k n N2 J : ℝ}
    (hk_pos : 0 < k) (hn_ge : 14400 ≤ n) (hJ_pos : 0 < J) (hN2_gt : n / 4 < N2)
    (hlog_pos : 0 < Real.logb 2 n) (hlog_le : Real.logb 2 n ≤ n)
    (hJ_lt : J < Real.logb 2 n)
    (hk3_ge : (3900 : ℝ) ^ 2 * n * Real.logb 2 n ≤ k ^ 3) :
    2048 * J ≤ k * N2 := by
  have hJ3 : (2048 * J) ^ 3 < (2048 : ℝ) ^ 3 * (n ^ 2 * Real.logb 2 n) := by
    have h1 : J ^ 3 < (Real.logb 2 n) ^ 3 := pow_lt_pow_left₀ hJ_lt (le_of_lt hJ_pos) (by norm_num)
    have hsq : (Real.logb 2 n) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (le_of_lt hlog_pos) hlog_le 2
    have h2 : (Real.logb 2 n) ^ 3 ≤ n ^ 2 * Real.logb 2 n := by
      calc (Real.logb 2 n) ^ 3 = (Real.logb 2 n) ^ 2 * Real.logb 2 n := by ring
        _ ≤ n ^ 2 * Real.logb 2 n := mul_le_mul_of_nonneg_right hsq (le_of_lt hlog_pos)
    rw [mul_pow]
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 h2) (by positivity)
  have hmid1 : (2048 : ℝ) ^ 3 * (n ^ 2 * Real.logb 2 n) <
      (3900 : ℝ) ^ 2 / 64 * (n ^ 4 * Real.logb 2 n) := by
    have hn2 : (14400 : ℝ) ^ 2 ≤ n ^ 2 := by nlinarith
    have hc : (2048 : ℝ) ^ 3 < (3900 : ℝ) ^ 2 / 64 * (14400 : ℝ) ^ 2 := by norm_num
    have hcoef : (2048 : ℝ) ^ 3 < (3900 : ℝ) ^ 2 / 64 * n ^ 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_right hcoef (show 0 < n ^ 2 * Real.logb 2 n by positivity)
    linarith
  have hmid2 : (3900 : ℝ) ^ 2 / 64 * (n ^ 4 * Real.logb 2 n) ≤ k ^ 3 * N2 ^ 3 := by
    have hN2_3 : (n / 4) ^ 3 ≤ N2 ^ 3 :=
      pow_le_pow_left₀ (by linarith) (le_of_lt hN2_gt) 3
    have hprod := mul_le_mul hk3_ge hN2_3 (by positivity) (by positivity)
    have hlhs : (3900 : ℝ) ^ 2 * n * Real.logb 2 n * (n / 4) ^ 3 =
        (3900 : ℝ) ^ 2 / 64 * (n ^ 4 * Real.logb 2 n) := by ring
    linarith
  have hcube : (2048 * J) ^ 3 < (k * N2) ^ 3 := by
    rw [mul_pow]; linarith
  have hN2_nn : 0 ≤ k * N2 := by
    have : 0 < N2 := by linarith
    positivity
  by_contra hgt; push Not at hgt
  have hrev : (k * N2) ^ 3 < (2048 * J) ^ 3 :=
    pow_lt_pow_left₀ hgt hN2_nn (by norm_num)
  linarith

/-- Helper arithmetic for Theorem 2: `2 * X < (τ / 32) * (3k / 32)`. -/
private lemma offdiag_gain_arith {k n N2 J : ℝ}
    (hk_pos : 0 < k) (hN2_pos : 0 < N2) (hJ_pos : 0 < J)
    (hlog_pos : 0 < Real.logb 2 n) (hN2_lt : N2 < n) (hJ_lt : J < Real.logb 2 n) :
    2 * ((k ^ (3 / 2 : ℝ)) / (3900 * Real.sqrt (n * Real.logb 2 n))) <
      (Real.sqrt (k / (32 * N2 * J)) / 32) * (3 * k / 32) := by
  have hk32 : k ^ (3 / 2 : ℝ) = k * Real.sqrt k := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hτ_rewrite : Real.sqrt (k / (32 * N2 * J)) =
      Real.sqrt k / Real.sqrt (32 * N2 * J) :=
    Real.sqrt_div (le_of_lt hk_pos) _
  have hNJ_lt : N2 * J < n * Real.logb 2 n :=
    mul_lt_mul'' hN2_lt hJ_lt (le_of_lt hN2_pos) (le_of_lt hJ_pos)
  have hsq_NJ : Real.sqrt (32 * N2 * J) < Real.sqrt 32 * Real.sqrt (n * Real.logb 2 n) := by
    rw [show 32 * N2 * J = 32 * (N2 * J) by ring, Real.sqrt_mul (by norm_num)]
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) hNJ_lt) (by positivity)
  have hconst : 1024 * Real.sqrt 32 < 3 * 1950 := by
    have hsq : (1024 * Real.sqrt 32) ^ 2 < (3 * 1950 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 32]
  have hn_pos : 0 < n := lt_trans hN2_pos hN2_lt
  have hden_lt : 1024 * Real.sqrt (32 * N2 * J) <
      3 * 1950 * Real.sqrt (n * Real.logb 2 n) := by
    calc 1024 * Real.sqrt (32 * N2 * J)
        < 1024 * (Real.sqrt 32 * Real.sqrt (n * Real.logb 2 n)) :=
          mul_lt_mul_of_pos_left hsq_NJ (by norm_num)
      _ = (1024 * Real.sqrt 32) * Real.sqrt (n * Real.logb 2 n) := by ring
      _ < (3 * 1950) * Real.sqrt (n * Real.logb 2 n) :=
          mul_lt_mul_of_pos_right hconst (by positivity)
      _ = 3 * 1950 * Real.sqrt (n * Real.logb 2 n) := by ring
  rw [hk32, hτ_rewrite]
  have h1 : 2 * (k * Real.sqrt k / (3900 * Real.sqrt (n * Real.logb 2 n))) =
      (3 * (k * Real.sqrt k)) / (3 * 1950 * Real.sqrt (n * Real.logb 2 n)) := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < n * Real.logb 2 n))]
    ring
  have h2 : (Real.sqrt k / Real.sqrt (32 * N2 * J) / 32) * (3 * k / 32) =
      (3 * (k * Real.sqrt k)) / (1024 * Real.sqrt (32 * N2 * J)) := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 32 * N2 * J))]
    ring
  rw [h1, h2]
  exact div_lt_div_of_pos_left (by positivity) (by positivity) hden_lt

/-! ### Theorem 1: Diagonal Upper Bound -/

/-- Theorem 1 (Diagonal Upper Bound):
    For every integer `n ≥ 2` and `m ≥ 4n - 3 - ⌊n / (480 √(log₂ n))⌋`, every 2-coloring
    of `K_m` contains a monochromatic non-nested `n`-matching. -/
theorem theorem_diag {n m : ℕ} (hn : 2 ≤ n)
    (hm : 4 * n - 3 - ⌊(n : ℝ) / (480 * Real.sqrt (Real.logb 2 (n : ℝ)))⌋₊ ≤ m)
    (χ : EdgeColoring m) :
    n ≤ R_pre χ m ∨ n ≤ B_pre χ m := by
  set X : ℝ := (n : ℝ) / (480 * Real.sqrt (Real.logb 2 (n : ℝ)))
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have : Real.logb 2 ((2 ^ 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
      rwa [logb_two_pow_nat 1, Nat.cast_one] at this
    linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  -- Small case: n ≤ 31 => X < 1 => floor X = 0 => Corollary 4 applies
  by_cases hn32 : n < 32
  · have hX_lt1 : X < 1 := by
      have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have : Real.logb 2 ((2 ^ 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
        rwa [logb_two_pow_nat 1, Nat.cast_one] at this
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
        simpa using Real.sqrt_le_sqrt hlog1
      have hnR : (n : ℝ) < 32 := by exact_mod_cast hn32
      simp only [X]
      rw [div_lt_one (by positivity)]
      nlinarith
    have hfl : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr hX_lt1
    rw [hfl, Nat.sub_zero] at hm
    exact base_ramsey_bound hn hn (by omega) χ
  push_neg at hn32
  -- Main case: n ≥ 32
  by_contra hnot
  push_neg at hnot
  obtain ⟨hR_lt, hB_lt⟩ := hnot
  -- Base bound forces m ≤ 4n - 4
  have hm_le : m ≤ 4 * n - 4 := by
    by_contra hge; push_neg at hge
    rcases base_ramsey_bound hn hn (by omega) χ with h | h <;> omega
  set Δ_tilde : ℤ := 4 * ((n - 1 : ℕ) : ℤ) - (m : ℤ)
  have hΔ0_le : Delta0 χ ≤ Δ_tilde := by
    rw [Delta0_eq]; simp only [Δ_tilde]; omega
  -- Our goal is to prove X - 1 < Δ_tilde, which contradicts hm
  suffices hgoal : X - 1 < (Δ_tilde : ℝ) by
    have hfl_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by positivity)
    have hΔ_le : (Δ_tilde : ℝ) ≤ (⌊X⌋₊ : ℝ) - 1 := by
      have hZ : Δ_tilde ≤ (⌊X⌋₊ : ℤ) - 1 := by
        simp only [Δ_tilde]; omega
      exact_mod_cast hZ
    linarith
  -- Trivial case: m ≤ 3n
  by_cases hm3n : m ≤ 3 * n
  · have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have : Real.logb 2 ((2 ^ 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
      rwa [logb_two_pow_nat 1, Nat.cast_one] at this
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
      simpa using Real.sqrt_le_sqrt hlog1
    have hX_le : X ≤ (n : ℝ) / 480 := by
      simp only [X]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hΔ_ge : ((n : ℝ) - 4) ≤ (Δ_tilde : ℝ) := by
      have : (n : ℤ) - 4 ≤ Δ_tilde := by simp only [Δ_tilde]; omega
      exact_mod_cast this
    have hnR : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32
    linarith
  push_neg at hm3n
  -- Now m ≥ 3n + 1 ≥ 97
  have hR_pos : 1 ≤ R_pre χ m := by
    have hpig := mu_pigeonhole χ 0 m
    have hIco : Finset.Ico 0 m = Finset.range m := by ext x; simp [Finset.mem_Ico, Finset.mem_range]
    rw [hIco] at hpig
    simp only [R_pre, B_pre] at hR_lt hB_lt ⊢; omega
  have hB_pos : 1 ≤ B_pre χ m := by
    have hpig := mu_pigeonhole χ 0 m
    have hIco : Finset.Ico 0 m = Finset.range m := by ext x; simp [Finset.mem_Ico, Finset.mem_range]
    rw [hIco] at hpig
    simp only [R_pre, B_pre] at hR_lt hB_lt ⊢; omega
  have hΔ0_nn : 0 ≤ Delta0 χ := Delta0_nonneg_of_pos χ hR_pos hB_pos
  -- Define J = Nat.log 2 (m / 3) and N2 = 2^J
  set J := Nat.log 2 (m / 3)
  set N2 := 2 ^ J
  have hm3_ge : 32 ≤ m / 3 := by omega
  have hJ_ge5 : 5 ≤ J := by
    have : Nat.log 2 (2 ^ 5) ≤ Nat.log 2 (m / 3) := Nat.log_mono_right (by omega)
    rwa [Nat.log_pow (by norm_num)] at this
  have hN2_le : N2 ≤ m / 3 := Nat.pow_log_le_self 2 (by omega)
  have hm3_lt : m / 3 < 2 * N2 := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m / 3)
    simpa [N2, J, pow_succ, mul_comm] using this
  have h3N2_le : 3 * N2 ≤ m := by omega
  have hm_lt_6N2 : m < 6 * N2 := by omega
  have hN2_gt_half_n : (n : ℝ) / 2 < (N2 : ℝ) := by
    have : n < 2 * N2 := by omega
    have hR : (n : ℝ) < 2 * (N2 : ℝ) := by exact_mod_cast this
    linarith
  -- Bound J < (13/12) * log_2 n via (4/3)^12 < 32 ≤ n
  have hJ_le_log : (J : ℝ) < (13 / 12 : ℝ) * Real.logb 2 (n : ℝ) := by
    have h43 : ((4 / 3 : ℝ) ^ 12) < (n : ℝ) := by
      have h32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32
      have hnum : ((4 / 3 : ℝ) ^ 12) < 32 := by norm_num
      linarith
    have hN2_lt : (N2 : ℝ) < (4 / 3 : ℝ) * (n : ℝ) := by
      have : 3 * N2 < 4 * n := by omega
      have hR : 3 * (N2 : ℝ) < 4 * (n : ℝ) := by exact_mod_cast this
      linarith
    have hpow12 : ((N2 : ℝ) ^ 12) < ((n : ℝ) ^ 13) := by
      have h1 : ((N2 : ℝ) ^ 12) < ((4 / 3 : ℝ) * (n : ℝ)) ^ 12 :=
        pow_lt_pow_left₀ hN2_lt (by positivity) (by norm_num)
      rw [mul_pow] at h1
      have h2 : (4 / 3 : ℝ) ^ 12 * (n : ℝ) ^ 12 < (n : ℝ) * (n : ℝ) ^ 12 :=
        mul_lt_mul_of_pos_right h43 (by positivity)
      have h3 : (n : ℝ) * (n : ℝ) ^ 12 = (n : ℝ) ^ 13 := by ring
      linarith
    have hlog_lt : Real.logb 2 ((N2 : ℝ) ^ 12) < Real.logb 2 ((n : ℝ) ^ 13) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hpow12
    rw [Real.logb_pow, Real.logb_pow] at hlog_lt
    have hlogN2 : Real.logb 2 (N2 : ℝ) = (J : ℝ) := logb_two_pow_nat J
    rw [hlogN2] at hlog_lt
    norm_num at hlog_lt
    linarith
  -- Case split on |dyadicAvg χ 0 0 J| ≥ 7/10 vs < 7/10
  set Dbar := dyadicAvg χ 0 0 J
  have hW_start : dyadicStart 0 0 J = 0 := by simp [dyadicStart]
  have hW_end : dyadicEnd 0 0 J = 2 * N2 := by simp [dyadicEnd, N2]
  have hDbar_eq : Dbar = (D_int χ 0 (2 * N2) : ℝ) / (N2 : ℝ) := by
    simp [Dbar, dyadicAvg, hW_start, hW_end, N2]
  by_cases hcase : (7 / 10 : ℝ) ≤ |Dbar|
  · -- Case 1: |Dbar| ≥ 7/10 => Global Super-Crossing Gain (Corollary 2.1)
    have hcore : ∀ (χ' : EdgeColoring m),
        R_pre χ' m ≤ n - 1 → B_pre χ' m ≤ n - 1 →
        Delta0 χ' = Delta0 χ →
        (7 / 10 : ℝ) * (N2 : ℝ) ≤ (R_pre χ' (2 * N2) : ℝ) - (B_pre χ' (2 * N2) : ℝ) →
        X - 1 < (Δ_tilde : ℝ) := by
      intro χ' hR' hB' hΔ_eq hdiff_W
      have h2N2_le : 2 * N2 ≤ m := by omega
      have hΔW_nn : 0 ≤ Delta_int χ' 0 (2 * N2) :=
        Delta_int_nonneg_of_even χ' (Nat.zero_le _) ⟨N2, by omega⟩
      have hΔW_le : Delta_int χ' 0 (2 * N2) ≤ Delta0 χ' + 1 :=
        Delta_int_zero_le_Delta0_add_one χ' h2N2_le
      have hdiff_rs' : -Δ_tilde ≤ 2 * ((B_pre χ' m : ℤ) - (R_pre χ' m : ℤ)) := by
        have h1 : 0 ≤ Delta0 χ' := by omega
        rw [Delta0_eq] at h1
        simp only [Δ_tilde]; omega
      have hsc := global_superCrossing_gain_rb χ' h2N2_le
      dsimp only at hsc
      rw [hΔ_eq] at hsc
      -- Convert everything to ℝ and close with linarith
      set r1 : ℝ := (R_pre χ' (2 * N2) : ℝ)
      set b1 : ℝ := (B_pre χ' (2 * N2) : ℝ)
      set rs : ℝ := (R_pre χ' m : ℝ)
      set ss : ℝ := (B_pre χ' m : ℝ)
      have hr1b1 : 2 * (r1 + b1) - 2 * (N2 : ℝ) = (Delta_int χ' 0 (2 * N2) : ℝ) := by
        have hZ : Delta_int χ' 0 (2 * N2) = 2 * ((R_pre χ' (2 * N2) : ℤ) + (B_pre χ' (2 * N2) : ℤ)) - 2 * (N2 : ℤ) := by
          simp [Delta_int, R_int, B_int]
        have hR := congrArg (Int.cast (R := ℝ)) hZ
        push_cast at hR
        linarith
      have hΔW_nnR : (0 : ℝ) ≤ (Delta_int χ' 0 (2 * N2) : ℝ) := by exact_mod_cast hΔW_nn
      have hΔW_leR : (Delta_int χ' 0 (2 * N2) : ℝ) ≤ (Δ_tilde : ℝ) + 1 := by
        have : Delta_int χ' 0 (2 * N2) ≤ Δ_tilde + 1 := by omega
        exact_mod_cast this
      have hΔt_nn : (0 : ℝ) ≤ (Δ_tilde : ℝ) := by exact_mod_cast (le_trans hΔ0_nn hΔ0_le)
      have hr1_ge : (17 / 20 : ℝ) * (N2 : ℝ) ≤ r1 := by linarith
      have hb1_le : b1 ≤ (3 / 20 : ℝ) * (N2 : ℝ) + ((Δ_tilde : ℝ) + 1) / 4 := by linarith
      have hrs_le : rs ≤ (3 / 2 : ℝ) * (N2 : ℝ) + (Δ_tilde : ℝ) / 4 := by
        have h1 : 4 * (R_pre χ' m : ℤ) ≤ (m : ℤ) + Δ_tilde := by simp only [Δ_tilde]; omega
        have h2 : (m : ℝ) < 6 * (N2 : ℝ) := by exact_mod_cast hm_lt_6N2
        have h1R : 4 * rs ≤ (m : ℝ) + (Δ_tilde : ℝ) := by
          have := Int.cast_le (R := ℝ).mpr h1
          push_cast at this; exact this
        linarith
      have hsr_ge : -((Δ_tilde : ℝ) / 2) ≤ ss - rs := by
        have h1R : -(Δ_tilde : ℝ) ≤ 2 * (ss - rs) := by
          have := Int.cast_le (R := ℝ).mpr hdiff_rs'
          push_cast at this; exact this
        linarith
      have hterm1 : (1 / 20 : ℝ) * (N2 : ℝ) - (3 / 2 : ℝ) * (Δ_tilde : ℝ) - 1 ≤
          r1 - b1 - (rs - r1) := by linarith
      have hterm2 : (1 / 20 : ℝ) * (N2 : ℝ) - (3 / 2 : ℝ) * (Δ_tilde : ℝ) - 1 ≤
          (ss - b1) - b1 - (rs - r1) := by linarith
      have hmin_ge : (1 / 20 : ℝ) * (N2 : ℝ) - (3 / 2 : ℝ) * (Δ_tilde : ℝ) - 1 ≤
          min r1 (ss - b1) - b1 - (rs - r1) := by
        rcases le_total r1 (ss - b1) with h | h
        · rw [min_eq_left h]; exact hterm1
        · rw [min_eq_right h]; exact hterm2
      have hscR : min r1 (ss - b1) - b1 - (rs - r1) ≤ (Δ_tilde : ℝ) + 1 := by
        have hZ : min (R_pre χ' (2 * N2) : ℤ) ((B_pre χ' m : ℤ) - (B_pre χ' (2 * N2) : ℤ)) -
            (B_pre χ' (2 * N2) : ℤ) - ((R_pre χ' m : ℤ) - (R_pre χ' (2 * N2) : ℤ)) ≤ Δ_tilde + 1 := by
          omega
        have := Int.cast_le (R := ℝ).mpr hZ
        push_cast at this; exact this
      have hΔ_lb : (1 / 50 : ℝ) * (N2 : ℝ) - 4 / 5 ≤ (Δ_tilde : ℝ) := by linarith
      have hlog_ge5 : (5 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
        have : Real.logb 2 ((2 ^ 5 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn32)
        rwa [logb_two_pow_nat 5, Nat.cast_ofNat] at this
      have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := by
        have h4 : (2 : ℝ) ^ 2 ≤ Real.logb 2 (n : ℝ) := by linarith
        calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (Real.logb 2 (n : ℝ)) := Real.sqrt_le_sqrt h4
      have hX_le : X ≤ (n : ℝ) / 100 := by
        simp only [X]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hD_num : (7 / 10 : ℝ) * (N2 : ℝ) ≤ |(B_pre χ (2 * N2) : ℝ) - (R_pre χ (2 * N2) : ℝ)| := by
      rw [hDbar_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N2 : ℝ)),
        le_div_iff₀ (by positivity)] at hcase
      have hD_eq : (D_int χ 0 (2 * N2) : ℝ) = (B_pre χ (2 * N2) : ℝ) - (R_pre χ (2 * N2) : ℝ) := by
        simp [D_int, B_int, R_int]
      rwa [hD_eq] at hcase
    rcases le_or_gt (B_pre χ (2 * N2) : ℝ) (R_pre χ (2 * N2) : ℝ) with hBR | hRB
    · rw [abs_of_nonpos (by linarith)] at hD_num
      exact hcore χ (by omega) (by omega) rfl (by linarith)
    · rw [abs_of_pos (by linarith)] at hD_num
      exact hcore χ.swap (by rw [R_pre_swap]; omega) (by rw [B_pre_swap]; omega)
        (Delta0_swap χ) (by simp only [R_pre_swap, B_pre_swap]; linarith)
  · -- Case 2: |Dbar| < 7/10 => Window Stopping-Time Engine (Proposition 6)
    push_neg at hcase
    have hDbar_sq : Dbar ^ 2 < 49 / 100 := by
      have : |Dbar| ^ 2 < (7 / 10 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg Dbar]) hcase
      rw [sq_abs] at this; linarith
    set τ : ℝ := 2 / (5 * Real.sqrt (J : ℝ))
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
    have hsqJ_pos : 0 < Real.sqrt (J : ℝ) := Real.sqrt_pos.mpr hJ_pos
    have hτ_pos : 0 < τ := by positivity
    have hJN2τ2 : (J : ℝ) * (N2 : ℝ) * τ ^ 2 = (16 / 100 : ℝ) * (N2 : ℝ) := by
      simp only [τ]
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hJ_pos)]
      field_simp [ne_of_gt hJ_pos]
      ring
    have hVW_minus : (35 / 100 : ℝ) * (N2 : ℝ) <
        (N2 : ℝ) * (1 - Dbar ^ 2) - (J : ℝ) * (N2 : ℝ) * τ ^ 2 := by
      rw [hJN2τ2]
      have hN2_pos : (0 : ℝ) < (N2 : ℝ) := by positivity
      nlinarith
    have hV_gt : (J : ℝ) * (N2 : ℝ) * τ ^ 2 < (N2 : ℝ) * (1 - Dbar ^ 2) := by
      have hN2_pos : (0 : ℝ) < (N2 : ℝ) := by positivity
      linarith
    -- Construct s0_exp ∈ [2/τ, 4/τ) with s0_exp + 1 ≤ J
    have hs0_ex : ∃ s0_exp : ℕ, 1 ≤ s0_exp ∧
        2 / τ ≤ ((2 ^ s0_exp : ℕ) : ℝ) ∧
        ((2 ^ s0_exp : ℕ) : ℝ) < 4 / τ ∧
        s0_exp + 1 ≤ J := by
      by_cases hJ8 : J < 8
      · -- J ∈ {5, 6, 7}: s0_exp = 4 (2^4 = 16)
        refine ⟨4, by omega, ?_, ?_, by omega⟩
        · have h2τ : 2 / τ = 5 * Real.sqrt (J : ℝ) := by
            simp only [τ]; field_simp [ne_of_gt hsqJ_pos]
          rw [h2τ]
          have hJ_le7 : (J : ℝ) ≤ 7 := by exact_mod_cast (show J ≤ 7 by omega)
          have hsq : Real.sqrt (J : ℝ) ≤ 16 / 5 := by
            rw [Real.sqrt_le_left (by norm_num)]; linarith
          norm_num; linarith
        · have h4τ : 4 / τ = 10 * Real.sqrt (J : ℝ) := by
            simp only [τ]; field_simp [ne_of_gt hsqJ_pos]; ring
          rw [h4τ]
          have hJ_ge5R : (5 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge5
          have hsq : (16 / 10 : ℝ) < Real.sqrt (J : ℝ) := by
            rw [Real.lt_sqrt (by norm_num)]; linarith
          norm_num; linarith
      · push Not at hJ8
        have hτ_le1 : τ ≤ 1 := by
          simp only [τ]
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ Real.sqrt (J : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (le_of_lt hJ_pos)]
            have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show 1 ≤ J by omega)
            linarith
          linarith
        have hfit : 8 / τ ≤ (N2 : ℝ) := by
          have h8τ : 8 / τ = 20 * Real.sqrt (J : ℝ) := by
            simp only [τ]; field_simp [ne_of_gt hsqJ_pos]; ring
          rw [h8τ]
          have h400 := four_hundred_mul_lt_four_pow hJ8
          have h400R : (400 : ℝ) * (J : ℝ) < ((4 ^ J : ℕ) : ℝ) := by exact_mod_cast h400
          have h4eq : ((4 ^ J : ℕ) : ℝ) = (N2 : ℝ) ^ 2 := by
            simp only [N2]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h4eq] at h400R
          have hsq : (20 * Real.sqrt (J : ℝ)) ^ 2 < (N2 : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hJ_pos)]; linarith
          nlinarith [Real.sqrt_nonneg (J : ℝ), (show (0 : ℝ) ≤ (N2 : ℝ) by positivity)]
        exact exists_s0_exp hτ_pos hτ_le1 hfit
    obtain ⟨s0_exp, hs0_pos, hs0_lo, hs0_hi, hs0_le⟩ := hs0_ex
    have heng := window_stopping_engine χ hJ_ge5 (by omega : 0 + 2 * N2 ≤ m)
      (Or.inl (by omega : 0 + 3 * N2 ≤ m)) (le_refl 1) (Or.inl rfl)
      hτ_pos hs0_pos hs0_lo hs0_hi hs0_le hV_gt
    have hstep1 : (7 * (N2 : ℝ)) / (1600 * Real.sqrt (J : ℝ)) < (Delta0 χ : ℝ) + 1 := by
      have h1 : (τ / 32) * ((35 / 100 : ℝ) * (N2 : ℝ)) <
          (τ / 32) * ((N2 : ℝ) * (1 - Dbar ^ 2) - (J : ℝ) * (N2 : ℝ) * τ ^ 2) :=
        mul_lt_mul_of_pos_left hVW_minus (by positivity)
      have heq : (τ / 32) * ((35 / 100 : ℝ) * (N2 : ℝ)) =
          (7 * (N2 : ℝ)) / (1600 * Real.sqrt (J : ℝ)) := by
        simp only [τ]; field_simp [ne_of_gt hsqJ_pos]; ring
      rw [heq] at h1
      have hcast1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
      rw [hcast1] at heng
      exact lt_trans h1 heng
    have hstep2 : X < (7 * (N2 : ℝ)) / (1600 * Real.sqrt (J : ℝ)) :=
      diag_case2_arith (by exact_mod_cast (show 0 < n by omega)) hJ_pos
        hN2_gt_half_n hlog_pos hJ_le_log
    have hΔ0_leR : (Delta0 χ : ℝ) ≤ (Δ_tilde : ℝ) := by exact_mod_cast hΔ0_le
    have hlt := lt_trans hstep2 hstep1
    exact sub_lt_iff_lt_add.mpr (lt_of_lt_of_le hlt (add_le_add hΔ0_leR (le_refl 1)))

/-! ### Theorem 2: Off-Diagonal Upper Bound -/

/-- Helper: if `2 ≤ k ≤ n` and `k^{3/2} / (3900 √(n log₂ n)) ≥ 1`, then `k ≥ 14400`. -/
private lemma offdiag_k_ge_14400 {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hX : 1 ≤ ((k : ℝ) ^ (3 / 2 : ℝ)) / (3900 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)))) :
    14400 ≤ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogk_ge1 : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    have : Real.logb 2 ((2 ^ 1 : ℕ) : ℝ) ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hk)
    rwa [logb_two_pow_nat 1, Nat.cast_one] at this
  have hlogn_ge : Real.logb 2 (k : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hk_pos (by exact_mod_cast hkn)
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hdenom_pos : 0 < 3900 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by positivity
  rw [one_le_div hdenom_pos] at hX
  -- Square both sides: 3900^2 * n * log_2 n ≤ k^3
  have hk32 : ((k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (k : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hk_pos)]
    norm_num
  have hsq : (3900 : ℝ) ^ 2 * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤ (k : ℝ) ^ 3 := by
    have h1 : (3900 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 ≤ ((k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hdenom_pos) hX 2
    rw [mul_pow, Real.sq_sqrt (by positivity), hk32] at h1
    exact h1
  -- Since k ≤ n and log_2 k ≤ log_2 n, we get 3900^2 * log_2 k ≤ k^2
  have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hk2_ge : (3900 : ℝ) ^ 2 * Real.logb 2 (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : (3900 : ℝ) ^ 2 * (k : ℝ) * Real.logb 2 (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
    nlinarith
  -- Bootstrapping 1: log_2 k ≥ 1 => k ≥ 3900
  have hk_ge_3900 : 3900 ≤ k := by
    by_contra hlt; push_neg at hlt
    have hkR : (k : ℝ) < 3900 := by exact_mod_cast hlt
    nlinarith
  -- Bootstrapping 2: k ≥ 3900 > 2^11 => log_2 k ≥ 11 => k ≥ 12935 > 2^13 => log_2 k ≥ 13 => k ≥ 14062
  have hlog11 : (11 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    have : Real.logb 2 ((2 ^ 11 : ℕ) : ℝ) ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (show 2 ^ 11 ≤ k by omega))
    rwa [logb_two_pow_nat 11, Nat.cast_ofNat] at this
  have hk_ge_12934 : 12934 ≤ k := by
    by_contra hlt; push_neg at hlt
    have hkR : (k : ℝ) < 12934 := by exact_mod_cast hlt
    nlinarith
  have hlog13 : (13 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    have : Real.logb 2 ((2 ^ 13 : ℕ) : ℝ) ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (show 2 ^ 13 ≤ k by omega))
    rwa [logb_two_pow_nat 13, Nat.cast_ofNat] at this
  have hk_ge_14061 : 14061 ≤ k := by
    by_contra hlt; push_neg at hlt
    have hkR : (k : ℝ) < 14061 := by exact_mod_cast hlt
    nlinarith
  -- Bootstrapping 3: 2^55 < 14061^4 => 55/4 < log_2 k => 3900^2 * (55/4) > 14400^2 => k ≥ 14400
  have hlog55 : (55 / 4 : ℝ) < Real.logb 2 (k : ℝ) := by
    have hpow : ((2 ^ 55 : ℕ) : ℝ) < (k : ℝ) ^ 4 := by
      have hk14 : (14061 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_14061
      have hnum : ((2 ^ 55 : ℕ) : ℝ) < (14061 : ℝ) ^ 4 := by norm_num
      have hmono : (14061 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hk14 4
      linarith
    have h255_pos : (0 : ℝ) < ((2 ^ 55 : ℕ) : ℝ) := by positivity
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) h255_pos hpow
    rw [logb_two_pow_nat 55, Real.logb_pow] at hlt
    norm_num at hlt
    linarith
  by_contra hlt; push_neg at hlt
  have hkR : (k : ℝ) < 14400 := by exact_mod_cast hlt
  nlinarith

/-- Theorem 2 (Off-Diagonal Upper Bound):
    For all integers `2 ≤ k ≤ n` and `m ≥ 2n + 2k - 3 - ⌊k^{3/2} / (3900 √(n log₂ n))⌋`,
    every 2-coloring of `K_m` contains a Red non-nested `k`-matching or a Blue non-nested `n`-matching. -/
theorem theorem_offdiag {k n m : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (hm : 2 * n + 2 * k - 3 -
      ⌊((k : ℝ) ^ (3 / 2 : ℝ)) / (3900 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)))⌋₊ ≤ m)
    (χ : EdgeColoring m) :
    k ≤ R_pre χ m ∨ n ≤ B_pre χ m := by
  set X : ℝ := ((k : ℝ) ^ (3 / 2 : ℝ)) / (3900 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)))
  have hn : 2 ≤ n := le_trans hk hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have : Real.logb 2 ((2 ^ 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
    rwa [logb_two_pow_nat 1, Nat.cast_one] at this
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  -- If X < 1, floor is 0 and Corollary 4 applies
  by_cases hX1 : X < 1
  · have hfl : ⌊X⌋₊ = 0 := Nat.floor_eq_zero.mpr hX1
    rw [hfl, Nat.sub_zero] at hm
    exact base_ramsey_bound hk hn hm χ
  push_neg at hX1
  -- X ≥ 1 => k ≥ 14400 and n ≥ 14400
  have hk_ge : 14400 ≤ k := offdiag_k_ge_14400 hk hkn hX1
  have hn_ge : 14400 ≤ n := le_trans hk_ge hkn
  by_contra hnot
  push_neg at hnot
  obtain ⟨hR_lt, hB_lt⟩ := hnot
  -- Base bound forces m ≤ 2n + 2k - 4
  have hm_le : m ≤ 2 * n + 2 * k - 4 := by
    by_contra hge; push_neg at hge
    rcases base_ramsey_bound hk hn (by omega) χ with h | h <;> omega
  set Δ_tilde : ℤ := 2 * ((k - 1 : ℕ) : ℤ) + 2 * ((n - 1 : ℕ) : ℤ) - (m : ℤ)
  have hΔ0_le : Delta0 χ ≤ Δ_tilde := by
    rw [Delta0_eq]; simp only [Δ_tilde]; omega
  -- Suffices to show X - 1 < Δ_tilde
  suffices hgoal : X - 1 < (Δ_tilde : ℝ) by
    have hfl_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by positivity)
    have hΔ_le : (Δ_tilde : ℝ) ≤ (⌊X⌋₊ : ℝ) - 1 := by
      have hZ : Δ_tilde ≤ (⌊X⌋₊ : ℤ) - 1 := by simp only [Δ_tilde]; omega
      exact_mod_cast hZ
    linarith
  -- X ≤ k / 3900 < k / 8
  have hX_le_k : X ≤ (k : ℝ) / 3900 := by
    have hk32 : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * Real.sqrt (k : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hsq_kn : Real.sqrt (k : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
      apply Real.sqrt_le_sqrt
      have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
      nlinarith
    simp only [X, hk32]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- Trivial cases: m < 2n + k or Δ_tilde > k / 8
  by_cases htriv : m < 2 * n + k ∨ (k : ℝ) / 8 < (Δ_tilde : ℝ)
  · rcases htriv with hm_small | hΔ_big
    · have h1 : (k : ℤ) - 4 < Δ_tilde := by simp only [Δ_tilde]; omega
      have h1R : (k : ℝ) - 4 < (Δ_tilde : ℝ) := by exact_mod_cast h1
      have hkR : (14400 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
      linarith
    · have hkR : (14400 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
      linarith
  push_neg at htriv
  obtain ⟨hm_ge, hΔ_le_k8⟩ := htriv
  -- Now m ≥ 2n + k ≥ 43200 and Δ_tilde ≤ k / 8
  have hR_pos : 1 ≤ R_pre χ m := by
    have hpig := mu_pigeonhole χ 0 m
    have hIco : Finset.Ico 0 m = Finset.range m := by ext x; simp [Finset.mem_Ico, Finset.mem_range]
    rw [hIco] at hpig
    simp only [R_pre, B_pre] at hR_lt hB_lt ⊢; omega
  have hB_pos : 1 ≤ B_pre χ m := by
    have hpig := mu_pigeonhole χ 0 m
    have hIco : Finset.Ico 0 m = Finset.range m := by ext x; simp [Finset.mem_Ico, Finset.mem_range]
    rw [hIco] at hpig
    simp only [R_pre, B_pre] at hR_lt hB_lt ⊢; omega
  have hΔ0_nn : 0 ≤ Delta0 χ := Delta0_nonneg_of_pos χ hR_pos hB_pos
  have hrstar_ge : (7 / 8 : ℝ) * (k : ℝ) < (R_pre χ m : ℝ) := by
    have h1 : 2 * ((k - 1 : ℕ) : ℤ) - 2 * (R_pre χ m : ℤ) ≤ Δ_tilde := by
      rw [Delta0_eq] at hΔ0_nn; simp only [Δ_tilde]; omega
    have h1R : 2 * ((k : ℝ) - 1) - 2 * (R_pre χ m : ℝ) ≤ (Δ_tilde : ℝ) := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have hcast : 2 * ((k - 1 : ℕ) : ℝ) - 2 * (R_pre χ m : ℝ) ≤ (Δ_tilde : ℝ) := by exact_mod_cast h1
      linarith
    have hkR : (14400 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    linarith
  -- Set J = Nat.log 2 (m / 4) and N2 = 2^J
  set J := Nat.log 2 (m / 4)
  set N2 := 2 ^ J
  have hm4_ge : 10800 ≤ m / 4 := by omega
  have hJ_ge5 : 5 ≤ J := by
    have : Nat.log 2 (2 ^ 5) ≤ Nat.log 2 (m / 4) := Nat.log_mono_right (by omega)
    rwa [Nat.log_pow (by norm_num)] at this
  have hN2_le_m4 : N2 ≤ m / 4 := Nat.pow_log_le_self 2 (by omega)
  have hm4_lt_2N2 : m / 4 < 2 * N2 := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m / 4)
    simpa [N2, J, pow_succ, mul_comm] using this
  have h4N2_le_m : 4 * N2 ≤ m := by omega
  have hm_lt_8N2 : m < 8 * N2 := by omega
  have hN2_lt_n : N2 < n := by omega
  have hN2_gt_n4 : (n : ℝ) / 4 < (N2 : ℝ) := by
    have : n < 4 * N2 := by omega
    have hR : (n : ℝ) < 4 * (N2 : ℝ) := by exact_mod_cast this
    linarith
  have hJ_lt_logn : (J : ℝ) < Real.logb 2 (n : ℝ) := by
    have h1 : Real.logb 2 (N2 : ℝ) < Real.logb 2 (n : ℝ) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by exact_mod_cast hN2_lt_n)
    rwa [logb_two_pow_nat J] at h1
  -- Sliding window f(t) = R_int χ t (t + 2*N2) for 0 ≤ t ≤ m - 2*N2
  let f : ℕ → ℤ := fun t => R_int χ t (t + 2 * N2)
  have hf_step : ∀ t, |f (t + 1) - f t| ≤ 1 := by
    intro t
    have s1 := R_pre_step χ t
    have s2 := R_pre_step χ (t + 2 * N2)
    have h1 : t + 1 + 2 * N2 = (t + 2 * N2) + 1 := by omega
    simp only [f, R_int, h1]
    rw [abs_le]; constructor <;> omega
  -- Find t1 ≤ m - 2*N2 with f t1 > (7/32) * k (covering [0, m) by 4 windows)
  have hex_t1 : ∃ t1 ≤ m - 2 * N2, (7 / 32 : ℝ) * (k : ℝ) < (f t1 : ℝ) := by
    -- The 4 windows starting at 0, 2*N2, m - 4*N2, m - 2*N2 cover [0, m)
    -- Actually 0, 2*N2, min (4*N2) (m - 2*N2), m - 2*N2 cover [0, m)!
    -- Wait: since m < 8*N2, the 4 intervals [0, 2*N2), [2*N2, 4*N2), [m-4*N2, m-2*N2), [m-2*N2, m)
    -- satisfy 4*N2 ≥ m - 4*N2, so R(m) ≤ f(0) + f(2*N2) + f(m - 4*N2) + f(m - 2*N2)!
    have hcov : (R_pre χ m : ℤ) ≤ f 0 + f (2 * N2) + f (m - 4 * N2) + f (m - 2 * N2) := by
      have hmono : R_pre χ (m - 4 * N2) ≤ R_pre χ (4 * N2) := R_pre_mono χ (by omega)
      have h1 : m - 4 * N2 + 2 * N2 = m - 2 * N2 := by omega
      have h2 : m - 2 * N2 + 2 * N2 = m := by omega
      simp only [f, R_int, R_pre_zero, Nat.cast_zero, sub_zero, zero_add, h1, h2]
      have : 2 * N2 + 2 * N2 = 4 * N2 := by omega
      rw [this]
      omega
    have hcovR : (R_pre χ m : ℝ) ≤ (f 0 : ℝ) + (f (2 * N2) : ℝ) +
        (f (m - 4 * N2) : ℝ) + (f (m - 2 * N2) : ℝ) := by exact_mod_cast hcov
    by_contra hnot1; push_neg at hnot1
    have c1 := hnot1 0 (by omega)
    have c2 := hnot1 (2 * N2) (by omega)
    have c3 := hnot1 (m - 4 * N2) (by omega)
    have c4 := hnot1 (m - 2 * N2) (by omega)
    linarith
  obtain ⟨t1, ht1_le, ht1_gt⟩ := hex_t1
  -- Find t2 ≤ m - 2*N2 with f t2 < (13/16) * N2 (packing q = 2 or 3 disjoint windows)
  have hex_t2 : ∃ t2 ≤ m - 2 * N2, (f t2 : ℝ) < (13 / 16 : ℝ) * (N2 : ℝ) := by
    have h4r : 4 * (R_pre χ m : ℝ) ≤ (m : ℝ) + (Δ_tilde : ℝ) := by
      have hZ : 4 * (R_pre χ m : ℤ) ≤ (m : ℤ) + Δ_tilde := by simp only [Δ_tilde]; omega
      exact_mod_cast hZ
    have hk_le_m3 : (k : ℝ) < (8 / 3 : ℝ) * (N2 : ℝ) := by
      have : 3 * k < 8 * N2 := by omega
      have hR : 3 * (k : ℝ) < 8 * (N2 : ℝ) := by exact_mod_cast this
      linarith
    by_cases hm6 : m < 6 * N2
    · -- Pack q = 2 disjoint windows: [0, 2*N2) and [2*N2, 4*N2)
      have hsum2 : f 0 + f (2 * N2) ≤ (R_pre χ m : ℤ) := by
        have hmono : R_pre χ (4 * N2) ≤ R_pre χ m := R_pre_mono χ h4N2_le_m
        simp only [f, R_int, R_pre_zero, Nat.cast_zero, sub_zero, zero_add]
        have : 2 * N2 + 2 * N2 = 4 * N2 := by omega
        rw [this]; omega
      have hsum2R : (f 0 : ℝ) + (f (2 * N2) : ℝ) ≤ (R_pre χ m : ℝ) := by exact_mod_cast hsum2
      have hm6R : (m : ℝ) < 6 * (N2 : ℝ) := by exact_mod_cast hm6
      by_contra hnot2; push_neg at hnot2
      have c1 := hnot2 0 (by omega)
      have c2 := hnot2 (2 * N2) (by omega)
      linarith
    · -- Pack q = 3 disjoint windows: [0, 2*N2), [2*N2, 4*N2), [4*N2, 6*N2)
      push_neg at hm6
      have hsum3 : f 0 + f (2 * N2) + f (4 * N2) ≤ (R_pre χ m : ℤ) := by
        have hmono : R_pre χ (6 * N2) ≤ R_pre χ m := R_pre_mono χ hm6
        simp only [f, R_int, R_pre_zero, Nat.cast_zero, sub_zero, zero_add]
        have h1 : 2 * N2 + 2 * N2 = 4 * N2 := by omega
        have h2 : 4 * N2 + 2 * N2 = 6 * N2 := by omega
        rw [h1, h2]; omega
      have hsum3R : (f 0 : ℝ) + (f (2 * N2) : ℝ) + (f (4 * N2) : ℝ) ≤ (R_pre χ m : ℝ) := by
        exact_mod_cast hsum3
      have hm8R : (m : ℝ) < 8 * (N2 : ℝ) := by exact_mod_cast hm_lt_8N2
      by_contra hnot2; push_neg at hnot2
      have c1 := hnot2 0 (by omega)
      have c2 := hnot2 (2 * N2) (by omega)
      have c3 := hnot2 (4 * N2) (by omega)
      linarith
  obtain ⟨t2, ht2_le, ht2_lt⟩ := hex_t2
  -- Discrete IVT gives tstar ≤ m - 2*N2 with (7/32) * k < f tstar ≤ (13/16) * N2
  have hex_tstar : ∃ tstar ≤ m - 2 * N2,
      (7 / 32 : ℝ) * (k : ℝ) < (f tstar : ℝ) ∧ (f tstar : ℝ) ≤ (13 / 16 : ℝ) * (N2 : ℝ) := by
    by_cases h1 : (f t1 : ℝ) ≤ (13 / 16 : ℝ) * (N2 : ℝ)
    · exact ⟨t1, ht1_le, ht1_gt, h1⟩
    · push_neg at h1
      set y : ℤ := ((13 * N2 / 16 : ℕ) : ℤ)
      have hyR : (y : ℝ) = ((13 * N2 / 16 : ℕ) : ℝ) := Int.cast_natCast (13 * N2 / 16)
      have hy_le_1316 : (y : ℝ) ≤ (13 / 16 : ℝ) * (N2 : ℝ) := by
        have h1' : 16 * (13 * N2 / 16) ≤ 13 * N2 := Nat.mul_div_le (13 * N2) 16
        have h1R : 16 * (y : ℝ) ≤ 13 * (N2 : ℝ) := by rw [hyR]; exact_mod_cast h1'
        linarith
      have hy_gt_732 : (7 / 32 : ℝ) * (k : ℝ) < (y : ℝ) := by
        have h1' : 13 * N2 < 16 * (13 * N2 / 16) + 16 := by omega
        have h1R : 13 * (N2 : ℝ) < 16 * (y : ℝ) + 16 := by rw [hyR]; exact_mod_cast h1'
        have hN2_big : (3600 : ℝ) < (N2 : ℝ) := by
          have hn14 : (14400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
          linarith
        have hk_lt : (k : ℝ) < (8 / 3 : ℝ) * (N2 : ℝ) := by
          have : 3 * k < 8 * N2 := by omega
          have hR : 3 * (k : ℝ) < 8 * (N2 : ℝ) := by exact_mod_cast this
          linarith
        linarith
      have hy_lo : f t2 ≤ y := by
        by_contra hgt; push_neg at hgt
        have h1' : 13 * N2 < 16 * (13 * N2 / 16) + 16 := by omega
        have h2 : 13 * (N2 : ℤ) < 16 * f t2 := by simp only [y] at hgt; omega
        have h2R : 13 * (N2 : ℝ) < 16 * (f t2 : ℝ) := by exact_mod_cast h2
        linarith
      have hy_hi : y ≤ f t1 := by
        have : (y : ℝ) < (f t1 : ℝ) := by linarith
        exact_mod_cast le_of_lt this
      obtain ⟨tstar, ht_lo, ht_hi, hft⟩ := discrete_ivt hf_step hy_lo hy_hi
      refine ⟨tstar, by omega, ?_, ?_⟩
      · rw [hft]; exact hy_gt_732
      · rw [hft]; exact hy_le_1316
  obtain ⟨tstar, htstar_le, hR_lo, hR_hi⟩ := hex_tstar
  -- Verify extendability of W = [tstar, tstar + 2*N2)
  have hext : tstar + 3 * N2 ≤ m ∨ N2 ≤ tstar := by omega
  -- Bound V_W = N2 * (1 - Dbar^2) > k / 8
  set Dbar := dyadicAvg χ tstar 0 J
  have hW_start : dyadicStart tstar 0 J = tstar := by simp [dyadicStart]
  have hW_end : dyadicEnd tstar 0 J = tstar + 2 * N2 := by simp [dyadicEnd, N2]
  have hΔW_nn : 0 ≤ Delta_int χ tstar (tstar + 2 * N2) :=
    Delta_int_nonneg_of_even χ (by omega) ⟨N2, by omega⟩
  have hΔW_le : Delta_int χ tstar (tstar + 2 * N2) ≤ Δ_tilde + 2 := by
    have := Delta_int_le_Delta0_add_two χ (a := tstar) (b := tstar + 2 * N2) (by omega) (by omega)
    omega
  have hΔW_nnR : (0 : ℝ) ≤ (Delta_int χ tstar (tstar + 2 * N2) : ℝ) := by exact_mod_cast hΔW_nn
  have hΔW_leR : (Delta_int χ tstar (tstar + 2 * N2) : ℝ) ≤ (k : ℝ) / 8 + 2 := by
    have : (Delta_int χ tstar (tstar + 2 * N2) : ℝ) ≤ (Δ_tilde : ℝ) + 2 := by exact_mod_cast hΔW_le
    linarith
  have hN2_pos : (0 : ℝ) < (N2 : ℝ) := by positivity
  have hDbar_formula : Dbar = 1 + (Delta_int χ tstar (tstar + 2 * N2) : ℝ) / (2 * (N2 : ℝ)) -
      2 * (f tstar : ℝ) / (N2 : ℝ) := by
    have hZ : 2 * D_int χ tstar (tstar + 2 * N2) =
        2 * (N2 : ℤ) + Delta_int χ tstar (tstar + 2 * N2) - 4 * f tstar := by
      simp only [D_int, Delta_int, f]; push_cast; ring
    have hR : 2 * (D_int χ tstar (tstar + 2 * N2) : ℝ) =
        2 * (N2 : ℝ) + (Delta_int χ tstar (tstar + 2 * N2) : ℝ) - 4 * (f tstar : ℝ) := by
      exact_mod_cast hZ
    simp only [Dbar, dyadicAvg, hW_start, hW_end, N2]
    field_simp [ne_of_gt hN2_pos]
    linarith
  have h1_minus : (k : ℝ) / (3 * (N2 : ℝ)) < 1 - Dbar := by
    rw [hDbar_formula]
    have hkR : (14400 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    rw [lt_sub_iff_add_lt]
    have h1 : (k : ℝ) / 3 + (Delta_int χ tstar (tstar + 2 * N2) : ℝ) / 2 < 2 * (f tstar : ℝ) := by
      linarith
    have h2 : ((k : ℝ) / 3 + (Delta_int χ tstar (tstar + 2 * N2) : ℝ) / 2) / (N2 : ℝ) <
        (2 * (f tstar : ℝ)) / (N2 : ℝ) := div_lt_div_of_pos_right h1 hN2_pos
    have heq : ((k : ℝ) / 3 + (Delta_int χ tstar (tstar + 2 * N2) : ℝ) / 2) / (N2 : ℝ) =
        (k : ℝ) / (3 * (N2 : ℝ)) + (Delta_int χ tstar (tstar + 2 * N2) : ℝ) / (2 * (N2 : ℝ)) := by
      field_simp [ne_of_gt hN2_pos]
    linarith
  have h1_plus : (3 / 8 : ℝ) ≤ 1 + Dbar := by
    rw [hDbar_formula]
    have h1 : 2 * (f tstar : ℝ) / (N2 : ℝ) ≤ 13 / 8 := by
      rw [div_le_iff₀ hN2_pos]; linarith
    have h2 : 0 ≤ (Delta_int χ tstar (tstar + 2 * N2) : ℝ) / (2 * (N2 : ℝ)) := by positivity
    linarith
  have hVW_gt : (k : ℝ) / 8 < (N2 : ℝ) * (1 - Dbar ^ 2) := by
    have hfac : 1 - Dbar ^ 2 = (1 - Dbar) * (1 + Dbar) := by ring
    rw [hfac]
    have hprod : ((k : ℝ) / (3 * (N2 : ℝ))) * (3 / 8 : ℝ) < (1 - Dbar) * (1 + Dbar) := by
      have hpos1 : 0 < (k : ℝ) / (3 * (N2 : ℝ)) := by positivity
      nlinarith
    have hmul := mul_lt_mul_of_pos_left hprod hN2_pos
    have hlhs : (N2 : ℝ) * ((k : ℝ) / (3 * (N2 : ℝ)) * (3 / 8 : ℝ)) = (k : ℝ) / 8 := by
      field_simp [ne_of_gt hN2_pos]
    linarith
  -- Apply Proposition 6 with τ = √(k / (32 * N2 * J)) and g_out = 2
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (show 0 < J by omega)
  set τ : ℝ := Real.sqrt ((k : ℝ) / (32 * (N2 : ℝ) * (J : ℝ)))
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hτ_sq : τ ^ 2 = (k : ℝ) / (32 * (N2 : ℝ) * (J : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hJN2τ2 : (J : ℝ) * (N2 : ℝ) * τ ^ 2 = (k : ℝ) / 32 := by
    rw [hτ_sq]; field_simp [ne_of_gt hN2_pos, ne_of_gt hJ_pos]
  have hV_gt : (J : ℝ) * (N2 : ℝ) * τ ^ 2 < (N2 : ℝ) * (1 - Dbar ^ 2) := by linarith
  -- Verify τ ≤ 1 and 8 / τ ≤ N2 (i.e. 2048 * J ≤ k * N2)
  have h2048 : 2048 * (J : ℝ) ≤ (k : ℝ) * (N2 : ℝ) := by
    have hk3_ge : (3900 : ℝ) ^ 2 * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (k : ℝ) ^ 3 := by
      have hdenom_pos : 0 < 3900 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)) := by positivity
      have hX' := (one_le_div hdenom_pos).mp hX1
      have hsq : (3900 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ))) ^ 2 ≤ ((k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hdenom_pos) hX' 2
      have hk32 : ((k : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (k : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hk_pos)]
        norm_num
      rw [mul_pow, Real.sq_sqrt (by positivity), hk32] at hsq
      linarith
    exact offdiag_2048_bound hk_pos (by exact_mod_cast hn_ge) hJ_pos hN2_gt_n4
      hlogn_pos (logb_two_le_self_nat (by omega)) hJ_lt_logn hk3_ge
  have hfit : 8 / τ ≤ (N2 : ℝ) := by
    rw [div_le_iff₀ hτ_pos]
    have hmul : (N2 : ℝ) * (2048 * (J : ℝ)) ≤ (N2 : ℝ) * ((k : ℝ) * (N2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h2048 (le_of_lt hN2_pos)
    have hsq : (8 : ℝ) ^ 2 ≤ ((N2 : ℝ) * τ) ^ 2 := by
      rw [mul_pow, hτ_sq, mul_div_assoc', le_div_iff₀ (show (0 : ℝ) < 32 * (N2 : ℝ) * (J : ℝ) by positivity)]
      have hlhs : (8 : ℝ) ^ 2 * (32 * (N2 : ℝ) * (J : ℝ)) = (N2 : ℝ) * (2048 * (J : ℝ)) := by ring
      have hrhs : (N2 : ℝ) ^ 2 * (k : ℝ) = (N2 : ℝ) * ((k : ℝ) * (N2 : ℝ)) := by ring
      rw [hlhs, hrhs]; exact hmul
    have hN2τ_nn : 0 ≤ (N2 : ℝ) * τ := by positivity
    exact le_of_sq_le_sq hsq hN2τ_nn
  have hτ_le1 : τ ≤ 1 := by
    have hτ2_le1 : τ ^ 2 ≤ 1 ^ 2 := by
      rw [one_pow, hτ_sq, div_le_one (show (0 : ℝ) < 32 * (N2 : ℝ) * (J : ℝ) by positivity)]
      have hk_lt : (k : ℝ) < (8 / 3 : ℝ) * (N2 : ℝ) := by
        have : 3 * k < 8 * N2 := by omega
        have hR : 3 * (k : ℝ) < 8 * (N2 : ℝ) := by exact_mod_cast this
        linarith
      have hJ5R : (5 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ_ge5
      have hprod : 32 * (N2 : ℝ) * 5 ≤ 32 * (N2 : ℝ) * (J : ℝ) :=
        mul_le_mul_of_nonneg_left hJ5R (by positivity)
      linarith
    exact le_of_sq_le_sq hτ2_le1 (by norm_num)
  obtain ⟨s0_exp, hs0_pos, hs0_lo, hs0_hi, hs0_le⟩ := exists_s0_exp hτ_pos hτ_le1 hfit
  have heng := window_stopping_engine χ hJ_ge5 (by omega : tstar + 2 * N2 ≤ m) hext
    (by omega : 1 ≤ 2) (Or.inr (le_refl 2)) hτ_pos hs0_pos hs0_lo hs0_hi hs0_le hV_gt
  have hgain_gt : 2 * X < (τ / 32) * ((3 * (k : ℝ)) / 32) :=
    offdiag_gain_arith hk_pos hN2_pos hJ_pos hlogn_pos (by exact_mod_cast hN2_lt_n) hJ_lt_logn
  have hΔ0_leR : (Delta0 χ : ℝ) ≤ (Δ_tilde : ℝ) := by exact_mod_cast hΔ0_le
  have hmid : (τ / 32) * ((3 * (k : ℝ)) / 32) < (Delta0 χ : ℝ) + 2 := by
    have h1 : (3 * (k : ℝ)) / 32 < (N2 : ℝ) * (1 - Dbar ^ 2) - (J : ℝ) * (N2 : ℝ) * τ ^ 2 := by
      rw [hJN2τ2]
      have hsub : (k : ℝ) / 8 - (k : ℝ) / 32 = (3 * (k : ℝ)) / 32 := by ring
      rw [← hsub]
      exact sub_lt_sub_right hVW_gt _
    have h2 : (τ / 32) * ((3 * (k : ℝ)) / 32) <
        (τ / 32) * ((N2 : ℝ) * (1 - Dbar ^ 2) - (J : ℝ) * (N2 : ℝ) * τ ^ 2) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    have hcast2 : ((2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat
    rw [hcast2] at heng
    exact lt_trans h2 heng
  have h2X_lt : 2 * X < (Δ_tilde : ℝ) + 2 :=
    lt_of_lt_of_le (lt_trans hgain_gt hmid) (add_le_add hΔ0_leR (le_refl 2))
  have hX_sub : X - 1 ≤ 2 * X - 2 := by
    have : X - 1 + (X - 1) = 2 * X - 2 := by ring
    have h0 : 0 ≤ X - 1 := sub_nonneg.mpr hX1
    exact le_add_of_nonneg_right h0 |> fun h => by rwa [this] at h
  have h2X_sub : 2 * X - 2 < (Δ_tilde : ℝ) := sub_lt_iff_lt_add.mpr h2X_lt
  exact lt_of_le_of_lt hX_sub h2X_sub

/-! ### Explicit Ramsey Number Definitions `R_star` and `R_nn` -/

/-- `HasRamseyProperty k n m` holds iff every 2-coloring of ordered `K_m` contains
    a Red non-nested `k`-matching or a Blue non-nested `n`-matching. -/
def HasRamseyProperty (k n m : ℕ) : Prop :=
  ∀ χ : EdgeColoring m, k ≤ R_pre χ m ∨ n ≤ B_pre χ m

lemma exists_ramsey_m (k n : ℕ) : ∃ m : ℕ, HasRamseyProperty k n m := by
  refine ⟨2 * (k + n), fun χ => ?_⟩
  have hpig := mu_pigeonhole χ 0 (2 * (k + n))
  have hIco : Finset.Ico 0 (2 * (k + n)) = Finset.range (2 * (k + n)) := by
    ext x; simp [Finset.mem_Ico, Finset.mem_range]
  rw [hIco] at hpig
  simp only [R_pre, B_pre]
  omega

/-- Off-diagonal ordered non-nested matching Ramsey number `R*(k, n)`. -/
noncomputable def R_star (k n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_ramsey_m k n)

/-- Diagonal ordered non-nested matching Ramsey number `R_nn(n) = R*(n, n)`. -/
noncomputable def R_nn (n : ℕ) : ℕ := R_star n n

/-- **Corollary 4 (Base Bound):** `R*(k, n) ≤ 2n + 2k - 3` for all `k, n ≥ 2`. -/
theorem R_star_base_le {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    R_star k n ≤ 2 * n + 2 * k - 3 := by
  classical
  exact Nat.find_min' (exists_ramsey_m k n) (fun χ => base_ramsey_bound hk hn (le_refl _) χ)

/-- **Theorem 1 (Diagonal Upper Bound):**
    `R_nn(n) ≤ 4n - 3 - ⌊n / (480 √(log₂ n))⌋` for all `n ≥ 2`. -/
theorem R_nn_le {n : ℕ} (hn : 2 ≤ n) :
    R_nn n ≤ 4 * n - 3 - ⌊(n : ℝ) / (480 * Real.sqrt (Real.logb 2 (n : ℝ)))⌋₊ := by
  classical
  exact Nat.find_min' (exists_ramsey_m n n) (fun χ => theorem_diag hn (le_refl _) χ)

/-- **Theorem 2 (Off-Diagonal Upper Bound):**
    `R*(k, n) ≤ 2n + 2k - 3 - ⌊k^{3/2} / (3900 √(n log₂ n))⌋` for all `2 ≤ k ≤ n`. -/
theorem R_star_le {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    R_star k n ≤ 2 * n + 2 * k - 3 -
      ⌊((k : ℝ) ^ (3 / 2 : ℝ)) / (3900 * Real.sqrt ((n : ℝ) * Real.logb 2 (n : ℝ)))⌋₊ := by
  classical
  exact Nat.find_min' (exists_ramsey_m k n) (fun χ => theorem_offdiag hk hkn (le_refl _) χ)

end NonNestedRamsey
