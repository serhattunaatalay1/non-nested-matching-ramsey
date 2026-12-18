import NonNestedRamsey.Thresholds
import NonNestedRamsey.ThreeBlock
import Mathlib.Data.Real.Basic

/-!
# Proposition 6: Window Stopping-Time Engine (Optional Stopping + Dyadic 1D Vitali)

Given a window `W = [t, t + 2 * N₂) ⊆ [0, m)` with `N₂ = 2 ^ J` (`J ≥ 5`),
extendable either right (`t + 3 * N₂ ≤ m`) or left (`N₂ ≤ t`), we formalize:
- Top-down dyadic martingale stopping time producing `(S1, S2, U)`.
- Exact Optional Stopping Identity (by structural recursion on dyadic depth).
- Clean / dirty leaf bound using `W_bad` (`|W_bad| ≤ 3 Δ₀ + 3`) and `Delta_int`.
- Dyadic 1D Vitali Covering with sharp factor 3 (both right- and left-extendable).
- Parity-aligned disjoint triple deficit packing with `g_out ∈ {1, 2}`.
- Proposition 6: `Δ₀ + g_out > (τ / 32) * (V_W - J * N₂ * τ^2)`.
-/

namespace NonNestedRamsey

open Finset

/-! ### Dyadic Node Helpers -/

/-- Left vertex endpoint of dyadic node `(pos, e)` inside window starting at `t`.
    Node `(pos, e)` represents `2^e` blocks of length 2, i.e., vertex interval
    `[t + 2 * pos * 2^e, t + 2 * (pos + 1) * 2^e)` of vertex length `2 * 2^e`. -/
def dyadicStart (t pos e : ℕ) : ℕ :=
  t + 2 * pos * 2 ^ e

/-- Right vertex endpoint (exclusive) of dyadic node `(pos, e)`. -/
def dyadicEnd (t pos e : ℕ) : ℕ :=
  t + 2 * (pos + 1) * 2 ^ e

lemma dyadicEnd_eq (t pos e : ℕ) :
    dyadicEnd t pos e = dyadicStart t pos e + 2 * 2 ^ e := by
  simp only [dyadicStart, dyadicEnd]; ring

lemma dyadicStart_mod2 (t pos e : ℕ) : dyadicStart t pos e % 2 = t % 2 := by
  have h : dyadicStart t pos e = t + 2 * (pos * 2 ^ e) := by simp only [dyadicStart]; ring
  omega

lemma dyadicEnd_mod2 (t pos e : ℕ) : dyadicEnd t pos e % 2 = t % 2 := by
  rw [dyadicEnd_eq]; have := dyadicStart_mod2 t pos e; omega

/-- Midpoint vertex of dyadic node `(pos, e + 1)`. -/
lemma dyadic_split (t pos e : ℕ) :
    dyadicStart t (2 * pos) e = dyadicStart t pos (e + 1) ∧
    dyadicEnd t (2 * pos) e = dyadicStart t (2 * pos + 1) e ∧
    dyadicEnd t (2 * pos + 1) e = dyadicEnd t pos (e + 1) := by
  simp only [dyadicStart, dyadicEnd, pow_succ]
  refine ⟨by ring, trivial, by ring⟩

/-- Average imbalance `D̄_I = D(I_v) / 2^e` of dyadic node `(pos, e)`. -/
noncomputable def dyadicAvg {m : ℕ} (χ : EdgeColoring m) (t pos e : ℕ) : ℝ :=
  (D_int χ (dyadicStart t pos e) (dyadicEnd t pos e) : ℝ) / ((2 ^ e : ℕ) : ℝ)

/-- Haar detail `d_I = (D̄_right - D̄_left) / 2 = (D(Z_v) - D(Y_v)) / 2^e` for node `(pos, e)`
    with `e ≥ 1`. -/
noncomputable def haarDetail {m : ℕ} (χ : EdgeColoring m) (t pos e : ℕ) : ℝ :=
  (dyadicAvg χ t (2 * pos + 1) (e - 1) - dyadicAvg χ t (2 * pos) (e - 1)) / 2

lemma dyadicAvg_children {m : ℕ} (χ : EdgeColoring m) (t pos e : ℕ) :
    dyadicAvg χ t pos (e + 1) =
      (dyadicAvg χ t (2 * pos) e + dyadicAvg χ t (2 * pos + 1) e) / 2 ∧
    dyadicAvg χ t (2 * pos) e =
      dyadicAvg χ t pos (e + 1) - haarDetail χ t pos (e + 1) ∧
    dyadicAvg χ t (2 * pos + 1) e =
      dyadicAvg χ t pos (e + 1) + haarDetail χ t pos (e + 1) := by
  have ⟨h1, h2, h3⟩ := dyadic_split t pos e
  have hadd : D_int χ (dyadicStart t pos (e + 1)) (dyadicEnd t pos (e + 1)) =
      D_int χ (dyadicStart t (2 * pos) e) (dyadicEnd t (2 * pos) e) +
      D_int χ (dyadicStart t (2 * pos + 1) e) (dyadicEnd t (2 * pos + 1) e) := by
    rw [← h1, ← h3, ← h2, D_int_add]
  have hpow : ((2 ^ (e + 1) : ℕ) : ℝ) = 2 * ((2 ^ e : ℕ) : ℝ) := by
    push_cast [pow_succ]; ring
  have hpos : ((2 ^ e : ℕ) : ℝ) ≠ 0 := by positivity
  have havg : dyadicAvg χ t pos (e + 1) =
      (dyadicAvg χ t (2 * pos) e + dyadicAvg χ t (2 * pos + 1) e) / 2 := by
    simp only [dyadicAvg, hadd, hpow, Int.cast_add]
    field_simp [hpos]
  refine ⟨havg, ?_, ?_⟩
  · simp only [haarDetail, Nat.add_sub_cancel]; linarith
  · simp only [haarDetail, Nat.add_sub_cancel]; linarith

lemma haarDetail_eq_D_diff {m : ℕ} (χ : EdgeColoring m) (t pos e : ℕ) (he : 1 ≤ e) :
    ((2 ^ e : ℕ) : ℝ) * haarDetail χ t pos e =
      (D_int χ (dyadicStart t (2 * pos + 1) (e - 1)) (dyadicEnd t (2 * pos + 1) (e - 1)) : ℝ) -
      (D_int χ (dyadicStart t (2 * pos) (e - 1)) (dyadicEnd t (2 * pos) (e - 1)) : ℝ) := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he
  simp only [haarDetail, dyadicAvg, Nat.add_sub_cancel]
  have hpow : ((2 ^ (e' + 1) : ℕ) : ℝ) = 2 * ((2 ^ e' : ℕ) : ℝ) := by
    push_cast [pow_succ]; ring
  have hpos : ((2 ^ e' : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hpow]
  field_simp [hpos]

/-! ### Top-Down Dyadic Stopping Time -/

/-- Stopped high-jump nodes `S₁` (where `|d_I| ≥ τ` before reaching level `s0_exp`). -/
noncomputable def collectS1 {m : ℕ} (χ : EdgeColoring m) (t : ℕ) (τ : ℝ) (s0_exp : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ)
  | pos, e =>
    if _ : e ≤ s0_exp then []
    else if τ ≤ |haarDetail χ t pos e| then [(pos, e)]
    else collectS1 χ t τ s0_exp (2 * pos) (e - 1) ++
         collectS1 χ t τ s0_exp (2 * pos + 1) (e - 1)
termination_by _ e => e

/-- Bottom leaf nodes `S₂` (reaching level `s0_exp`). -/
noncomputable def collectS2 {m : ℕ} (χ : EdgeColoring m) (t : ℕ) (τ : ℝ) (s0_exp : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ)
  | pos, e =>
    if _ : e ≤ s0_exp then [(pos, e)]
    else if τ ≤ |haarDetail χ t pos e| then []
    else collectS2 χ t τ s0_exp (2 * pos) (e - 1) ++
         collectS2 χ t τ s0_exp (2 * pos + 1) (e - 1)
termination_by _ e => e

/-- Unstopped internal nodes `U` (where `|d_I| < τ` and `e > s0_exp`). -/
noncomputable def collectU {m : ℕ} (χ : EdgeColoring m) (t : ℕ) (τ : ℝ) (s0_exp : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ)
  | pos, e =>
    if _ : e ≤ s0_exp then []
    else if τ ≤ |haarDetail χ t pos e| then []
    else (pos, e) :: (collectU χ t τ s0_exp (2 * pos) (e - 1) ++
                      collectU χ t τ s0_exp (2 * pos + 1) (e - 1))
termination_by _ e => e

/-- Exact Optional Stopping Identity (eq:os-id). -/
lemma optional_stopping_identity {m : ℕ} (χ : EdgeColoring m) (t : ℕ) (τ : ℝ) (s0_exp : ℕ) :
    ∀ e pos, s0_exp ≤ e →
      ((collectS1 χ t τ s0_exp pos e).map (fun p => ((2 ^ p.2 : ℕ) : ℝ) * (dyadicAvg χ t p.1 p.2) ^ 2)).sum +
      ((collectS2 χ t τ s0_exp pos e).map (fun p => ((2 ^ p.2 : ℕ) : ℝ) * (dyadicAvg χ t p.1 p.2) ^ 2)).sum -
      ((2 ^ e : ℕ) : ℝ) * (dyadicAvg χ t pos e) ^ 2 =
      ((collectU χ t τ s0_exp pos e).map (fun p => ((2 ^ p.2 : ℕ) : ℝ) * (haarDetail χ t p.1 p.2) ^ 2)).sum := by
  intro e
  induction e with
  | zero =>
    intro pos hle
    have hs0 : s0_exp = 0 := by omega
    subst hs0
    rw [collectS1, collectS2, collectU]
    simp
  | succ e ih =>
    intro pos hle
    rw [collectS1, collectS2, collectU]
    by_cases hbase : e + 1 ≤ s0_exp
    · simp [hbase]
    · simp only [hbase, ↓reduceDIte]
      by_cases hjump : τ ≤ |haarDetail χ t pos (e + 1)|
      · simp [hjump]
      · simp only [hjump, ↓reduceIte, Nat.add_sub_cancel, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons]
        have h1 := ih (2 * pos) (by omega)
        have h2 := ih (2 * pos + 1) (by omega)
        obtain ⟨_, hL, hR⟩ := dyadicAvg_children χ t pos e
        have hpow : ((2 ^ (e + 1) : ℕ) : ℝ) = 2 * ((2 ^ e : ℕ) : ℝ) := by
          push_cast [pow_succ]; ring
        have hstep : ((2 ^ e : ℕ) : ℝ) * (dyadicAvg χ t (2 * pos) e) ^ 2 +
            ((2 ^ e : ℕ) : ℝ) * (dyadicAvg χ t (2 * pos + 1) e) ^ 2 -
            ((2 ^ (e + 1) : ℕ) : ℝ) * (dyadicAvg χ t pos (e + 1)) ^ 2 =
            ((2 ^ (e + 1) : ℕ) : ℝ) * (haarDetail χ t pos (e + 1)) ^ 2 := by
          rw [hL, hR, hpow]; ring
        linarith

/-- Total size conservation: `∑_{S1} 2^e + ∑_{S2} 2^e = 2^e_root`. -/
lemma collect_size_sum {m : ℕ} (χ : EdgeColoring m) (t : ℕ) (τ : ℝ) (s0_exp : ℕ) :
    ∀ e pos, s0_exp ≤ e →
      ((collectS1 χ t τ s0_exp pos e).map (fun p => 2 ^ p.2)).sum +
      ((collectS2 χ t τ s0_exp pos e).map (fun p => 2 ^ p.2)).sum = 2 ^ e := by
  intro e
  induction e with
  | zero =>
    intro pos hle
    have hs0 : s0_exp = 0 := by omega
    subst hs0
    rw [collectS1, collectS2]; simp
  | succ e ih =>
    intro pos hle
    rw [collectS1, collectS2]
    by_cases hbase : e + 1 ≤ s0_exp
    · simp [hbase]
    · simp only [hbase, ↓reduceDIte]
      by_cases hjump : τ ≤ |haarDetail χ t pos (e + 1)|
      · simp [hjump]
      · simp only [hjump, ↓reduceIte, Nat.add_sub_cancel, List.map_append, List.sum_append]
        have h1 := ih (2 * pos) (by omega)
        have h2 := ih (2 * pos + 1) (by omega)
        rw [pow_succ]; omega

/-- Variance bound over unstopped nodes `U`:
    `∑_{U} |I| d_I^2 ≤ (e - s0_exp) * 2^e * τ^2`. -/
lemma collectU_variance_le {m : ℕ} (χ : EdgeColoring m) (t : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) (s0_exp : ℕ) :
    ∀ e pos, s0_exp ≤ e →
      ((collectU χ t τ s0_exp pos e).map (fun p => ((2 ^ p.2 : ℕ) : ℝ) * (haarDetail χ t p.1 p.2) ^ 2)).sum ≤
      ((e - s0_exp : ℕ) : ℝ) * ((2 ^ e : ℕ) : ℝ) * τ ^ 2 := by
  intro e
  induction e with
  | zero =>
    intro pos hle
    have hs0 : s0_exp = 0 := by omega
    subst hs0
    rw [collectU]; simp
  | succ e ih =>
    intro pos hle
    rw [collectU]
    by_cases hbase : e + 1 ≤ s0_exp
    · simp only [hbase, ↓reduceDIte, List.map_nil, List.sum_nil]
      positivity
    · simp only [hbase, ↓reduceDIte]
      by_cases hjump : τ ≤ |haarDetail χ t pos (e + 1)|
      · simp only [hjump, ↓reduceIte, List.map_nil, List.sum_nil]
        positivity
      · push Not at hjump
        simp only [show ¬ τ ≤ |haarDetail χ t pos (e + 1)| by linarith, ↓reduceIte,
          Nat.add_sub_cancel, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        have h1 := ih (2 * pos) (by omega)
        have h2 := ih (2 * pos + 1) (by omega)
        have hd_sq : (haarDetail χ t pos (e + 1)) ^ 2 ≤ τ ^ 2 := by
          have : |haarDetail χ t pos (e + 1)| ^ 2 ≤ τ ^ 2 := by nlinarith [abs_nonneg (haarDetail χ t pos (e + 1))]
          rwa [sq_abs] at this
        have hpow : ((2 ^ (e + 1) : ℕ) : ℝ) = 2 * ((2 ^ e : ℕ) : ℝ) := by
          push_cast [pow_succ]; ring
        have hsub : ((e + 1 - s0_exp : ℕ) : ℝ) = ((e - s0_exp : ℕ) : ℝ) + 1 := by
          have : e + 1 - s0_exp = (e - s0_exp) + 1 := by omega
          rw [this]; push_cast; ring
        have h2pos : (0 : ℝ) ≤ ((2 ^ (e + 1) : ℕ) : ℝ) := by positivity
        rw [hsub, hpow]
        have h2e_pos : (0 : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by positivity
        nlinarith

/-- Structural properties of `collectS1`: level bounds, jump lower bound, containment,
    and pairwise disjoint vertex intervals. -/
lemma collectS1_props {m : ℕ} (χ : EdgeColoring m) (t : ℕ) (τ : ℝ) (s0_exp : ℕ) :
    ∀ e pos, s0_exp ≤ e →
      (∀ p ∈ collectS1 χ t τ s0_exp pos e,
        s0_exp + 1 ≤ p.2 ∧ p.2 ≤ e ∧
        τ ≤ |haarDetail χ t p.1 p.2| ∧
        dyadicStart t pos e ≤ dyadicStart t p.1 p.2 ∧
        dyadicEnd t p.1 p.2 ≤ dyadicEnd t pos e) ∧
      (collectS1 χ t τ s0_exp pos e).Pairwise
        (fun p q => Disjoint (Finset.Ico (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2))
                             (Finset.Ico (dyadicStart t q.1 q.2) (dyadicEnd t q.1 q.2))) := by
  intro e
  induction e with
  | zero =>
    intro pos hle
    have hs0 : s0_exp = 0 := by omega
    subst hs0; rw [collectS1]; simp
  | succ e ih =>
    intro pos hle
    rw [collectS1]
    by_cases hbase : e + 1 ≤ s0_exp
    · simp [hbase]
    · simp only [hbase, ↓reduceDIte]
      by_cases hjump : τ ≤ |haarDetail χ t pos (e + 1)|
      · simp only [hjump, ↓reduceIte, List.mem_singleton, List.pairwise_singleton, and_true]
        rintro p rfl
        exact ⟨by omega, le_refl _, hjump, le_refl _, le_refl _⟩
      · simp only [hjump, ↓reduceIte, Nat.add_sub_cancel]
        obtain ⟨hL_mem, hL_pw⟩ := ih (2 * pos) (by omega)
        obtain ⟨hR_mem, hR_pw⟩ := ih (2 * pos + 1) (by omega)
        obtain ⟨hs1, hs2, hs3⟩ := dyadic_split t pos e
        have hmid_le : dyadicEnd t (2 * pos) e ≤ dyadicEnd t pos (e + 1) := by
          rw [hs2, ← hs3, dyadicEnd_eq]; omega
        have hmid_ge : dyadicStart t pos (e + 1) ≤ dyadicStart t (2 * pos + 1) e := by
          rw [← hs1, ← hs2, dyadicEnd_eq]; omega
        constructor
        · intro p hp
          rw [List.mem_append] at hp
          rcases hp with hp | hp
          · obtain ⟨h1, h2, h3, h4, h5⟩ := hL_mem p hp
            exact ⟨h1, by omega, h3, by omega, by omega⟩
          · obtain ⟨h1, h2, h3, h4, h5⟩ := hR_mem p hp
            exact ⟨h1, by omega, h3, by omega, by omega⟩
        · rw [List.pairwise_append]
          refine ⟨hL_pw, hR_pw, fun p hp q hq => ?_⟩
          have hp' := hL_mem p hp
          have hq' := hR_mem q hq
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_Ico] at hx1 hx2
          omega

/-- Structural properties of `collectS2`: all nodes have `p.2 = s0_exp`, lie in the root
    interval, and have pairwise disjoint vertex intervals. -/
lemma collectS2_props {m : ℕ} (χ : EdgeColoring m) (t : ℕ) (τ : ℝ) (s0_exp : ℕ) :
    ∀ e pos, s0_exp ≤ e →
      (∀ p ∈ collectS2 χ t τ s0_exp pos e,
        p.2 = s0_exp ∧
        dyadicStart t pos e ≤ dyadicStart t p.1 p.2 ∧
        dyadicEnd t p.1 p.2 ≤ dyadicEnd t pos e) ∧
      (collectS2 χ t τ s0_exp pos e).Pairwise
        (fun p q => Disjoint (Finset.Ico (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2))
                             (Finset.Ico (dyadicStart t q.1 q.2) (dyadicEnd t q.1 q.2))) := by
  intro e
  induction e with
  | zero =>
    intro pos hle
    have hs0 : s0_exp = 0 := by omega
    subst hs0; rw [collectS2]; simp
  | succ e ih =>
    intro pos hle
    rw [collectS2]
    by_cases hbase : e + 1 ≤ s0_exp
    · simp only [hbase, ↓reduceDIte, List.mem_singleton, List.pairwise_singleton, and_true]
      rintro p rfl
      exact ⟨by omega, le_refl _, le_refl _⟩
    · simp only [hbase, ↓reduceDIte]
      by_cases hjump : τ ≤ |haarDetail χ t pos (e + 1)|
      · simp [hjump]
      · simp only [hjump, ↓reduceIte, Nat.add_sub_cancel]
        obtain ⟨hL_mem, hL_pw⟩ := ih (2 * pos) (by omega)
        obtain ⟨hR_mem, hR_pw⟩ := ih (2 * pos + 1) (by omega)
        obtain ⟨hs1, hs2, hs3⟩ := dyadic_split t pos e
        have hmid_le : dyadicEnd t (2 * pos) e ≤ dyadicEnd t pos (e + 1) := by
          rw [hs2, ← hs3, dyadicEnd_eq]; omega
        have hmid_ge : dyadicStart t pos (e + 1) ≤ dyadicStart t (2 * pos + 1) e := by
          rw [← hs1, ← hs2, dyadicEnd_eq]; omega
        constructor
        · intro p hp
          rw [List.mem_append] at hp
          rcases hp with hp | hp
          · obtain ⟨h1, h4, h5⟩ := hL_mem p hp
            exact ⟨h1, by omega, by omega⟩
          · obtain ⟨h1, h4, h5⟩ := hR_mem p hp
            exact ⟨h1, by omega, by omega⟩
        · rw [List.pairwise_append]
          refine ⟨hL_pw, hR_pw, fun p hp q hq => ?_⟩
          have hp' := hL_mem p hp
          have hq' := hR_mem q hq
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_Ico] at hx1 hx2
          omega

/-! ### Parity-Aligned Disjoint Interval Deficit Packing -/

/-- Helper: given pairwise disjoint nonempty subintervals `L` inside `[lo, hi)` whose endpoints
    all satisfy `a % 2 = lo % 2` and `b % 2 = lo % 2`, their deficits sum to at most
    `Delta_int χ lo hi + 1` (and `Delta_int χ lo hi` when `lo % 2 = hi % 2`). -/
lemma sum_Delta_disjoint_parity {m : ℕ} (χ : EdgeColoring m) :
    ∀ (L : List (ℕ × ℕ)) (lo hi : ℕ), lo ≤ hi →
      (∀ iv ∈ L, lo ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ hi ∧
        iv.1 % 2 = lo % 2 ∧ iv.2 % 2 = lo % 2) →
      L.Pairwise (fun p q => Disjoint (Finset.Ico p.1 p.2) (Finset.Ico q.1 q.2)) →
      (L.map (fun iv => Delta_int χ iv.1 iv.2)).sum ≤
        Delta_int χ lo hi + (if lo % 2 = hi % 2 then 0 else 1) := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    intro lo hi hlohi hmem hpw
    cases L with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      split_ifs with hpar
      · rw [add_zero]
        have heven : Even (hi - lo) := ⟨(hi - lo) / 2, by omega⟩
        exact Delta_int_nonneg_of_even χ hlohi heven
      · have := Delta_int_ge_neg_one χ hlohi; omega
    | cons hd tl =>
      set L0 := hd :: tl
      -- Find element iv0 in L0 with minimum left endpoint iv0.1
      have hS_ne : L0.toFinset.Nonempty := ⟨hd, List.mem_toFinset.mpr List.mem_cons_self⟩
      obtain ⟨iv0, hiv0_fs, hmin_fs⟩ := Finset.exists_min_image L0.toFinset Prod.fst hS_ne
      have hiv0 : iv0 ∈ L0 := List.mem_toFinset.mp hiv0_fs
      have hmin : ∀ iv ∈ L0, iv0.1 ≤ iv.1 := fun iv hiv => hmin_fs iv (List.mem_toFinset.mpr hiv)
      obtain ⟨L1, L2, hL0_eq⟩ := List.append_of_mem hiv0
      set L' := L1 ++ L2
      have hL'_len : L'.length < n := by
        have : (L1 ++ iv0 :: L2).length = n := by rw [← hL0_eq]; exact hlen
        simp only [L', List.length_append, List.length_cons] at this ⊢; omega
      have hmem0 : lo ≤ iv0.1 ∧ iv0.1 < iv0.2 ∧ iv0.2 ≤ hi ∧
          iv0.1 % 2 = lo % 2 ∧ iv0.2 % 2 = lo % 2 := hmem iv0 hiv0
      have hpw' : (L1 ++ iv0 :: L2).Pairwise (fun p q => Disjoint (Finset.Ico p.1 p.2) (Finset.Ico q.1 q.2)) := by
        rw [← hL0_eq]; exact hpw
      have hpw_disj : ∀ iv ∈ L', Disjoint (Finset.Ico iv0.1 iv0.2) (Finset.Ico iv.1 iv.2) := by
        intro iv hiv
        rw [List.pairwise_append] at hpw'
        obtain ⟨_, hpw2, hcross⟩ := hpw'
        rw [List.pairwise_cons] at hpw2
        rw [List.mem_append] at hiv
        rcases hiv with h1 | h2
        · exact (hcross iv h1 iv0 List.mem_cons_self).symm
        · exact hpw2.1 iv h2
      have hL'_mem : ∀ iv ∈ L', iv0.2 ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ hi ∧
          iv.1 % 2 = iv0.2 % 2 ∧ iv.2 % 2 = iv0.2 % 2 := by
        intro iv hiv
        have hiv0' : iv ∈ L0 := by
          rw [hL0_eq]
          rw [List.mem_append] at hiv ⊢
          rcases hiv with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        have hm := hmem iv hiv0'
        have hle1 := hmin iv hiv0'
        have hd_disj := hpw_disj iv hiv
        have hge2 : iv0.2 ≤ iv.1 := by
          by_contra hlt; push Not at hlt
          have hmem_x : iv.1 ∈ Finset.Ico iv0.1 iv0.2 := Finset.mem_Ico.mpr ⟨hle1, hlt⟩
          have hmem_y : iv.1 ∈ Finset.Ico iv.1 iv.2 := Finset.mem_Ico.mpr ⟨le_refl _, hm.2.1⟩
          exact Finset.disjoint_left.mp hd_disj hmem_x hmem_y
        exact ⟨hge2, hm.2.1, hm.2.2.1, by omega, by omega⟩
      have hL'_pw : L'.Pairwise (fun p q => Disjoint (Finset.Ico p.1 p.2) (Finset.Ico q.1 q.2)) := by
        rw [List.pairwise_append] at hpw' ⊢
        obtain ⟨h1, h2, hc⟩ := hpw'
        rw [List.pairwise_cons] at h2
        exact ⟨h1, h2.2, fun a ha b hb => hc a ha b (List.mem_cons_of_mem _ hb)⟩
      have hih := ih L'.length hL'_len L' rfl iv0.2 hi hmem0.2.2.1 hL'_mem hL'_pw
      have hgap_even : Even (iv0.1 - lo) := ⟨(iv0.1 - lo) / 2, by omega⟩
      have hgap_nonneg : 0 ≤ Delta_int χ lo iv0.1 :=
        Delta_int_nonneg_of_even χ hmem0.1 hgap_even
      have hsum_eq : (L0.map (fun iv => Delta_int χ iv.1 iv.2)).sum =
          Delta_int χ iv0.1 iv0.2 + (L'.map (fun iv => Delta_int χ iv.1 iv.2)).sum := by
        rw [hL0_eq]
        simp only [L', List.map_append, List.map_cons, List.sum_append, List.sum_cons]; ring
      have hΔ_add : Delta_int χ lo iv0.1 + Delta_int χ iv0.1 iv0.2 + Delta_int χ iv0.2 hi =
          Delta_int χ lo hi := by
        rw [Delta_int_add, Delta_int_add]
      have hpar_eq : (if iv0.2 % 2 = hi % 2 then (0 : ℤ) else 1) =
          (if lo % 2 = hi % 2 then (0 : ℤ) else 1) := by
        have : iv0.2 % 2 = lo % 2 := hmem0.2.2.2.2
        rw [this]
      rw [hpar_eq] at hih
      linarith

/-! ### Clean / Dirty Leaf Bound on `S₂` -/

/-- On a clean leaf `I_v = [a, b)` (disjoint from `W_bad` and `Delta_int = 0`),
    `dyadicAvg^2 = 1`. -/
lemma clean_leaf_avg_sq_eq_one {m : ℕ} (χ : EdgeColoring m) {t pos s0_exp : ℕ}
    (hb : dyadicEnd t pos s0_exp ≤ m)
    (hW : Disjoint (Finset.Ico (dyadicStart t pos s0_exp) (dyadicEnd t pos s0_exp)) (W_bad χ))
    (hΔ : Delta_int χ (dyadicStart t pos s0_exp) (dyadicEnd t pos s0_exp) = 0) :
    (dyadicAvg χ t pos s0_exp) ^ 2 = 1 := by
  set a := dyadicStart t pos s0_exp
  set b := dyadicEnd t pos s0_exp
  have hab : a ≤ b := by rw [show b = a + 2 * 2 ^ s0_exp from dyadicEnd_eq t pos s0_exp]; omega
  have hlen : (b : ℤ) - (a : ℤ) = 2 * ((2 ^ s0_exp : ℕ) : ℤ) := by
    have : b = a + 2 * 2 ^ s0_exp := dyadicEnd_eq t pos s0_exp
    omega
  have hsum_RB : R_int χ a b + B_int χ a b = ((2 ^ s0_exp : ℕ) : ℤ) := by
    simp only [Delta_int] at hΔ; omega
  have hpos : ((2 ^ s0_exp : ℕ) : ℝ) ≠ 0 := by positivity
  rcases interval_disjoint_W_bad χ hb hW with hA | hB
  · have hR0 : R_int χ a b = 0 := by
      rw [R_int_eq_card_inter_A χ hab hb, Finset.disjoint_iff_inter_eq_empty.mp hA]; simp
    have hD : D_int χ a b = ((2 ^ s0_exp : ℕ) : ℤ) := by simp only [D_int]; omega
    have hD' : (D_int χ a b : ℝ) = ((2 ^ s0_exp : ℕ) : ℝ) := by exact_mod_cast hD
    simp only [dyadicAvg]
    rw [show dyadicStart t pos s0_exp = a from rfl, show dyadicEnd t pos s0_exp = b from rfl,
      hD', div_self hpos, one_pow]
  · have hB0 : B_int χ a b = 0 := by
      rw [B_int_eq_card_inter_B χ hab hb, Finset.disjoint_iff_inter_eq_empty.mp hB]; simp
    have hD : D_int χ a b = -((2 ^ s0_exp : ℕ) : ℤ) := by simp only [D_int]; omega
    have hD' : (D_int χ a b : ℝ) = -((2 ^ s0_exp : ℕ) : ℝ) := by exact_mod_cast hD
    simp only [dyadicAvg]
    rw [show dyadicStart t pos s0_exp = a from rfl, show dyadicEnd t pos s0_exp = b from rfl,
      hD', neg_div, div_self hpos]; norm_num

/-- Helper: in a list of pairwise disjoint intervals, at most `S.card` of them intersect `S`. -/
lemma count_intersecting_le_card (S : Finset ℕ) :
    ∀ (L : List (ℕ × ℕ)),
      L.Pairwise (fun p q => Disjoint (Finset.Ico p.1 p.2) (Finset.Ico q.1 q.2)) →
      (L.filter (fun p => ¬ Disjoint (Finset.Ico p.1 p.2) S)).length ≤ S.card := by
  intro L hpw
  classical
  set Lf := L.filter (fun p => ¬ Disjoint (Finset.Ico p.1 p.2) S)
  have hpwf : Lf.Pairwise (fun p q => Disjoint (Finset.Ico p.1 p.2) (Finset.Ico q.1 q.2)) :=
    hpw.filter _
  have hpick : ∀ (i : Fin Lf.length), ∃ x ∈ S, x ∈ Finset.Ico (Lf[i]).1 (Lf[i]).2 := by
    intro i
    have hmem := List.getElem_mem i.isLt
    have hnd := (List.mem_filter.mp hmem).2
    simp only [decide_eq_true_eq] at hnd
    obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd
    exact ⟨x, hx2, hx1⟩
  let g : Fin Lf.length → ℕ := fun i => Classical.choose (hpick i)
  have hg_mem : ∀ i, g i ∈ S ∧ g i ∈ Finset.Ico (Lf[i]).1 (Lf[i]).2 :=
    fun i => Classical.choose_spec (hpick i)
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hdisj : Disjoint (Finset.Ico (Lf[i]).1 (Lf[i]).2) (Finset.Ico (Lf[j]).1 (Lf[j]).2) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpwf i.1 j.1 i.2 j.2 hlt
      · exact (List.pairwise_iff_getElem.mp hpwf j.1 i.1 j.2 i.2 hgt).symm
    have h1 := (hg_mem i).2
    have h2 := (hg_mem j).2
    rw [← hij] at h2
    exact Finset.disjoint_left.mp hdisj h1 h2
  calc Lf.length = (Finset.univ : Finset (Fin Lf.length)).card := by simp
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
    _ ≤ S.card := Finset.card_le_card (by
        intro x hx; rw [Finset.mem_image] at hx; rcases hx with ⟨i, _, rfl⟩; exact (hg_mem i).1)

/-! ### Dyadic 1D Vitali Covering (Sharp Factor 3) -/

/-- Extended three-block interval `T_I` for a dyadic node `p = (pos, e)`:
    - if `rightExt = true`:  `[a_p, a_p + 3 * 2^e)`
    - if `rightExt = false`: `[a_p - 2^e, a_p + 2 * 2^e)` -/
def tripleStart (t : ℕ) (rightExt : Bool) (p : ℕ × ℕ) : ℕ :=
  if rightExt then dyadicStart t p.1 p.2 else dyadicStart t p.1 p.2 - 2 ^ p.2

def tripleEnd (t : ℕ) (rightExt : Bool) (p : ℕ × ℕ) : ℕ :=
  if rightExt then dyadicStart t p.1 p.2 + 3 * 2 ^ p.2 else dyadicEnd t p.1 p.2

lemma tripleStart_lt_tripleEnd (t : ℕ) (rightExt : Bool) (p : ℕ × ℕ) :
    tripleStart t rightExt p < tripleEnd t rightExt p := by
  have hpow : 1 ≤ 2 ^ p.2 := Nat.one_le_pow _ _ (by norm_num)
  have hend := dyadicEnd_eq t p.1 p.2
  cases rightExt <;> simp only [tripleStart, tripleEnd, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Computable helper: pick an element of `acc :: l` maximizing `.2`. -/
def pickMaxScale : (ℕ × ℕ) → List (ℕ × ℕ) → (ℕ × ℕ)
  | acc, [] => acc
  | acc, q :: qs => pickMaxScale (if acc.2 < q.2 then q else acc) qs

lemma pickMaxScale_mem (acc : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    pickMaxScale acc l ∈ acc :: l := by
  induction l generalizing acc with
  | nil => simp [pickMaxScale]
  | cons q qs ih =>
    simp only [pickMaxScale]
    by_cases hlt : acc.2 < q.2
    · simp only [hlt, ↓reduceIte]
      have h := ih q
      rw [List.mem_cons] at h ⊢
      rcases h with heq | hqs
      · rw [heq]; exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ hqs)
    · simp only [hlt, ↓reduceIte]
      have h := ih acc
      rw [List.mem_cons] at h ⊢
      rcases h with heq | hqs
      · exact Or.inl heq
      · exact Or.inr (List.mem_cons_of_mem _ hqs)

lemma pickMaxScale_ge (acc : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    ∀ q ∈ acc :: l, q.2 ≤ (pickMaxScale acc l).2 := by
  induction l generalizing acc with
  | nil =>
    intro q hq; simp only [List.mem_singleton] at hq; rw [hq]; simp [pickMaxScale]
  | cons r rs ih =>
    intro q hq
    simp only [pickMaxScale]
    rw [List.mem_cons] at hq
    by_cases hlt : acc.2 < r.2
    · simp only [hlt, ↓reduceIte]
      have hacc : r.2 ≤ (pickMaxScale r rs).2 := ih r r List.mem_cons_self
      rcases hq with rfl | hr
      · omega
      · rw [List.mem_cons] at hr
        rcases hr with rfl | hrs
        · exact hacc
        · exact ih r q (List.mem_cons_of_mem _ hrs)
    · simp only [hlt, ↓reduceIte]
      have hacc : acc.2 ≤ (pickMaxScale acc rs).2 := ih acc acc List.mem_cons_self
      rcases hq with rfl | hr
      · exact hacc
      · rw [List.mem_cons] at hr
        rcases hr with rfl | hrs
        · omega
        · exact ih acc q (List.mem_cons_of_mem _ hrs)

/-- Greedy Vitali packing: repeatedly pick a node with maximum scale `e`, keep it,
    and discard all nodes whose extended triple intersects its extended triple. -/
def vitaliGreedy (t : ℕ) (rightExt : Bool) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | hd :: tl =>
    let pmax := pickMaxScale hd tl
    let rest := (hd :: tl).filter (fun q =>
      decide (Disjoint (Finset.Ico (tripleStart t rightExt q) (tripleEnd t rightExt q))
                       (Finset.Ico (tripleStart t rightExt pmax) (tripleEnd t rightExt pmax))))
    pmax :: vitaliGreedy t rightExt rest
termination_by L => L.length
decreasing_by
  simp_wf
  have hp_mem : pickMaxScale hd tl ∈ hd :: tl := pickMaxScale_mem hd tl
  have hnd : ¬ Disjoint (Finset.Ico (tripleStart t rightExt (pickMaxScale hd tl))
                                    (tripleEnd t rightExt (pickMaxScale hd tl)))
                        (Finset.Ico (tripleStart t rightExt (pickMaxScale hd tl))
                                    (tripleEnd t rightExt (pickMaxScale hd tl))) := by
    rw [Finset.disjoint_self_iff_empty, Finset.Ico_eq_empty_iff]
    push Not
    exact tripleStart_lt_tripleEnd t rightExt _
  have hlt : ((hd :: tl).filter (fun q =>
      decide (Disjoint (Finset.Ico (tripleStart t rightExt q) (tripleEnd t rightExt q))
                       (Finset.Ico (tripleStart t rightExt (pickMaxScale hd tl))
                                   (tripleEnd t rightExt (pickMaxScale hd tl)))))).length <
      (hd :: tl).length :=
    List.length_filter_lt_length_iff_exists.mpr
      ⟨pickMaxScale hd tl, hp_mem, fun h => hnd (of_decide_eq_true h)⟩
  simp only [List.length_cons] at hlt
  omega

/-- Properties of `vitaliGreedy`:
    (1) `P ⊆ L`,
    (2) extended triples of `P` are pairwise disjoint,
    (3) every `q ∈ L` hits some `p ∈ P` with `q.2 ≤ p.2`. -/
lemma vitaliGreedy_spec (t : ℕ) (rightExt : Bool) :
    ∀ L : List (ℕ × ℕ),
      (∀ p ∈ vitaliGreedy t rightExt L, p ∈ L) ∧
      (vitaliGreedy t rightExt L).Pairwise (fun p q =>
        Disjoint (Finset.Ico (tripleStart t rightExt p) (tripleEnd t rightExt p))
                 (Finset.Ico (tripleStart t rightExt q) (tripleEnd t rightExt q))) ∧
      (∀ q ∈ L, ∃ p ∈ vitaliGreedy t rightExt L,
        q.2 ≤ p.2 ∧ ¬ Disjoint (Finset.Ico (tripleStart t rightExt q) (tripleEnd t rightExt q))
                               (Finset.Ico (tripleStart t rightExt p) (tripleEnd t rightExt p))) := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    cases L with
    | nil =>
      rw [vitaliGreedy]; simp
    | cons hd tl =>
      set pmax := pickMaxScale hd tl
      have hp_mem : pmax ∈ hd :: tl := pickMaxScale_mem hd tl
      have hp_max : ∀ q ∈ hd :: tl, q.2 ≤ pmax.2 := pickMaxScale_ge hd tl
      set rest := (hd :: tl).filter (fun q =>
        decide (Disjoint (Finset.Ico (tripleStart t rightExt q) (tripleEnd t rightExt q))
                         (Finset.Ico (tripleStart t rightExt pmax) (tripleEnd t rightExt pmax))))
      have hnd_self : ¬ Disjoint (Finset.Ico (tripleStart t rightExt pmax) (tripleEnd t rightExt pmax))
                                 (Finset.Ico (tripleStart t rightExt pmax) (tripleEnd t rightExt pmax)) := by
        rw [Finset.disjoint_self_iff_empty, Finset.Ico_eq_empty_iff]
        push Not
        exact tripleStart_lt_tripleEnd t rightExt pmax
      have hrest_lt : rest.length < n := by
        have h1 : rest.length < (hd :: tl).length :=
          List.length_filter_lt_length_iff_exists.mpr
            ⟨pmax, hp_mem, fun h => hnd_self (of_decide_eq_true h)⟩
        omega
      obtain ⟨hsub, hpw, hcov⟩ := ih rest.length hrest_lt rest rfl
      have hvg : vitaliGreedy t rightExt (hd :: tl) = pmax :: vitaliGreedy t rightExt rest := by
        rw [vitaliGreedy]
      rw [hvg]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rw [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hp_mem
        · exact (List.mem_filter.mp (hsub p hp)).1
      · rw [List.pairwise_cons]
        refine ⟨fun q hq => ?_, hpw⟩
        have hq_rest := hsub q hq
        have hd_disj := (List.mem_filter.mp hq_rest).2
        simp only [decide_eq_true_eq] at hd_disj
        exact hd_disj.symm
      · intro q hq
        by_cases hdisj : Disjoint (Finset.Ico (tripleStart t rightExt q) (tripleEnd t rightExt q))
                                  (Finset.Ico (tripleStart t rightExt pmax) (tripleEnd t rightExt pmax))
        · have hq_rest : q ∈ rest := List.mem_filter.mpr ⟨hq, by simp [hdisj]⟩
          obtain ⟨p, hp, hle, hnd⟩ := hcov q hq_rest
          exact ⟨p, List.mem_cons_of_mem _ hp, hle, hnd⟩
        · exact ⟨pmax, List.mem_cons_self, hp_max q hq, hdisj⟩

/-- Core dyadic containment lemma (factor 3):
    If `p` and `q` are dyadic nodes with `q.2 ≤ p.2`, `q = p ∨ Disjoint I_v(q) I_v(p)`,
    and `T_v(q) ∩ T_v(p) ≠ ∅`, then `I_v(q) ⊆ [a_p - 2*k_p, a_p + 4*k_p)` in `ℤ`. -/
lemma dyadic_vitali_contain (t : ℕ) (rightExt : Bool) (p q : ℕ × ℕ)
    (hle : q.2 ≤ p.2)
    (hleft_ok : rightExt = false → 2 ^ p.2 ≤ t ∧ 2 ^ q.2 ≤ t)
    (hdisj_or_eq : q = p ∨ Disjoint (Finset.Ico (dyadicStart t q.1 q.2) (dyadicEnd t q.1 q.2))
                                    (Finset.Ico (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2)))
    (hhit : ¬ Disjoint (Finset.Ico (tripleStart t rightExt q) (tripleEnd t rightExt q))
                       (Finset.Ico (tripleStart t rightExt p) (tripleEnd t rightExt p))) :
    ((dyadicStart t p.1 p.2 : ℤ) - 2 * ((2 ^ p.2 : ℕ) : ℤ) ≤ (dyadicStart t q.1 q.2 : ℤ)) ∧
    ((dyadicEnd t q.1 q.2 : ℤ) ≤ (dyadicStart t p.1 p.2 : ℤ) + 4 * ((2 ^ p.2 : ℕ) : ℤ)) := by
  set kp : ℕ := 2 ^ p.2
  set kq : ℕ := 2 ^ q.2
  set ap : ℕ := dyadicStart t p.1 p.2
  set aq : ℕ := dyadicStart t q.1 q.2
  have hkp_pos : 1 ≤ kp := Nat.one_le_pow _ _ (by norm_num)
  have hkq_pos : 1 ≤ kq := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨r, hr⟩ := Nat.pow_dvd_pow 2 hle
  change kp = kq * r at hr
  have hr_pos : 1 ≤ r := by
    by_contra h; push Not at h
    have hr0 : r = 0 := by omega
    rw [hr0, mul_zero] at hr; omega
  have hap_eq : ap = t + 2 * p.1 * kp := rfl
  have haq_eq : aq = t + 2 * q.1 * kq := rfl
  have he_p : dyadicEnd t p.1 p.2 = ap + 2 * kp := dyadicEnd_eq t p.1 p.2
  have he_q : dyadicEnd t q.1 q.2 = aq + 2 * kq := dyadicEnd_eq t q.1 q.2
  rcases hdisj_or_eq with rfl | hdisj
  · rw [he_q]; omega
  · obtain ⟨x, hxq, hxp⟩ := Finset.not_disjoint_iff.mp hhit
    rw [Finset.mem_Ico] at hxq hxp
    have hside : aq + 2 * kq ≤ ap ∨ ap + 2 * kp ≤ aq := by
      by_contra hnot; push Not at hnot
      have h1 : max aq ap ∈ Finset.Ico aq (aq + 2 * kq) := Finset.mem_Ico.mpr ⟨le_max_left _ _, by omega⟩
      have h2 : max aq ap ∈ Finset.Ico ap (ap + 2 * kp) := Finset.mem_Ico.mpr ⟨le_max_right _ _, by omega⟩
      rw [← he_q] at h1
      rw [← he_p] at h2
      exact Finset.disjoint_left.mp hdisj h1 h2
    have hap_grid : ap = t + 2 * (p.1 * r) * kq := by rw [hap_eq, hr]; ring
    rw [he_q]
    cases rightExt
    · -- Left-extendable case: T_v(u) = [a_u - k_u, a_u + 2*k_u)
      have ⟨hkp_t, hkq_t⟩ := hleft_ok rfl
      simp only [tripleStart, tripleEnd, Bool.false_eq_true, ↓reduceIte] at hxq hxp
      rw [he_q] at hxq; rw [he_p] at hxp
      rcases hside with hL | hR
      · -- q lies left of p
        have hkpZ : (kp : ℤ) = (kq : ℤ) * (r : ℤ) := by exact_mod_cast hr
        have hapZ : (ap : ℤ) = (t : ℤ) + 2 * (p.1 * r : ℤ) * (kq : ℤ) := by exact_mod_cast hap_grid
        have haqZ : (aq : ℤ) = (t : ℤ) + 2 * (q.1 : ℤ) * (kq : ℤ) := by exact_mod_cast haq_eq
        have h1 : (ap : ℤ) - (kp : ℤ) < (aq : ℤ) + 2 * (kq : ℤ) := by omega
        have hkqZ : (0 : ℤ) < (kq : ℤ) := by exact_mod_cast hkq_pos
        have hmul : (2 * (p.1 * r : ℤ) - (r : ℤ)) * (kq : ℤ) < (2 * (q.1 : ℤ) + 2) * (kq : ℤ) := by
          nlinarith
        have hlin : 2 * (p.1 * r : ℤ) - (r : ℤ) < 2 * (q.1 : ℤ) + 2 := by nlinarith
        have hq_ge : (p.1 * r : ℤ) - (r : ℤ) ≤ (q.1 : ℤ) := by omega
        exact ⟨by nlinarith, by omega⟩
      · -- q lies right of p
        have h1 : aq - kq < ap + 2 * kp := by omega
        have hkq_le_kp : kq ≤ kp := by rw [hr]; exact Nat.le_mul_of_pos_right kq hr_pos
        rcases eq_or_lt_of_le hr_pos with rfl | hr2
        · have hkq_eq : kp = kq := by simpa using hr
          have haq_eq' : aq = ap + 2 * kp := by
            have hL1 : (2 * p.1 + 2) * kq ≤ (2 * q.1) * kq := by
              have : t + 2 * p.1 * kq + 2 * kq ≤ t + 2 * q.1 * kq := by
                rw [← haq_eq, ← hkq_eq, ← hap_eq]; exact hR
              linarith
            have hL2 : (2 * q.1) * kq < (2 * p.1 + 3) * kq := by
              have : t + 2 * q.1 * kq < t + 2 * p.1 * kq + 3 * kq := by
                have hkq_le_aq : kq ≤ aq := by rw [haq_eq]; omega
                have : aq < ap + 2 * kp + kq := by omega
                rw [haq_eq, hap_eq, hkq_eq] at this; omega
              linarith
            have hq1 : 2 * p.1 + 2 ≤ 2 * q.1 := Nat.le_of_mul_le_mul_right hL1 hkq_pos
            have hq2 : 2 * q.1 < 2 * p.1 + 3 := Nat.lt_of_mul_lt_mul_right hL2
            have hqeq : q.1 = p.1 + 1 := by omega
            rw [haq_eq, hap_eq, hkq_eq, hqeq]; ring
          omega
        · have h2kq : 2 * kq ≤ kp := by rw [hr]; nlinarith
          have hkq_le_aq : kq ≤ aq := by rw [haq_eq]; omega
          omega
    · -- Right-extendable case: T_v(u) = [a_u, a_u + 3*k_u)
      simp only [tripleStart, tripleEnd, ↓reduceIte] at hxq hxp
      rcases hside with hL | hR
      · -- q lies left of p
        have h1 : ap < aq + 3 * kq := by omega
        rcases eq_or_lt_of_le hr_pos with rfl | hr2
        · have hkq_eq : kp = kq := by simpa using hr
          have haq_eq' : aq + 2 * kp = ap := by
            have hL_raw := hL; rw [haq_eq, hap_eq, hkq_eq] at hL_raw
            have h1_raw := h1; rw [haq_eq, hap_eq, hkq_eq] at h1_raw
            have hL1 : (2 * q.1 + 2) * kq ≤ (2 * p.1) * kq := by linarith
            have hL2 : (2 * p.1) * kq < (2 * q.1 + 3) * kq := by linarith
            have hp1 : 2 * q.1 + 2 ≤ 2 * p.1 := Nat.le_of_mul_le_mul_right hL1 hkq_pos
            have hp2 : 2 * p.1 < 2 * q.1 + 3 := Nat.lt_of_mul_lt_mul_right hL2
            have hpeq : p.1 = q.1 + 1 := by omega
            rw [haq_eq, hap_eq, hkq_eq, hpeq]; ring
          omega
        · have h2kq : 2 * kq ≤ kp := by rw [hr]; nlinarith
          omega
      · -- q lies right of p
        have h1 : aq < ap + 3 * kp := by omega
        have hL2 : (2 * q.1) * kq < (2 * (p.1 * r + 2 * r)) * kq := by
          have haq_lt : t + 2 * q.1 * kq < t + 2 * (p.1 * r) * kq + 3 * (kq * r) := by
            rw [← haq_eq, ← hap_grid, ← hr]; exact h1
          have hsub : 2 * q.1 * kq < 2 * (p.1 * r) * kq + 3 * (kq * r) := by omega
          have h34 : 3 * (kq * r) ≤ 4 * (kq * r) := by omega
          have hrew : 2 * (p.1 * r) * kq + 4 * (kq * r) = 2 * (p.1 * r + 2 * r) * kq := by ring
          omega
        have hq_lt : 2 * q.1 < 2 * (p.1 * r + 2 * r) := Nat.lt_of_mul_lt_mul_right hL2
        have hbound : aq + 2 * kq ≤ ap + 4 * kp := by
          rw [haq_eq, hap_grid, hr]
          have hmul : (2 * q.1 + 2) * kq ≤ (2 * (p.1 * r + 2 * r)) * kq :=
            Nat.mul_le_mul_right kq (by omega)
          have hrew1 : 2 * q.1 * kq + 2 * kq = (2 * q.1 + 2) * kq := by ring
          have hrew2 : 2 * (p.1 * r) * kq + 4 * (kq * r) = 2 * (p.1 * r + 2 * r) * kq := by ring
          omega
        omega

/-- Dyadic 1D Vitali Covering Inequality (sharp factor 3):
    `∑_{q ∈ S1} 2^{q.2} ≤ 3 * ∑_{p ∈ P} 2^{p.2}`. -/
lemma dyadic_vitali_factor_three (t : ℕ) (rightExt : Bool) (S1 : List (ℕ × ℕ))
    (hleft_ok : rightExt = false → ∀ p ∈ S1, 2 ^ p.2 ≤ t)
    (hpw : S1.Pairwise (fun p q =>
      Disjoint (Finset.Ico (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2))
               (Finset.Ico (dyadicStart t q.1 q.2) (dyadicEnd t q.1 q.2)))) :
    (S1.map (fun q => 2 ^ q.2)).sum ≤
      3 * ((vitaliGreedy t rightExt S1).map (fun p => 2 ^ p.2)).sum := by
  classical
  set P := vitaliGreedy t rightExt S1
  obtain ⟨hP_sub, _, hP_cov⟩ := vitaliGreedy_spec t rightExt S1
  let IvZ : (ℕ × ℕ) → Finset ℤ := fun p =>
    Finset.Ico (dyadicStart t p.1 p.2 : ℤ) (dyadicEnd t p.1 p.2 : ℤ)
  let BigZ : (ℕ × ℕ) → Finset ℤ := fun p =>
    Finset.Ico ((dyadicStart t p.1 p.2 : ℤ) - 2 * ((2 ^ p.2 : ℕ) : ℤ))
               ((dyadicStart t p.1 p.2 : ℤ) + 4 * ((2 ^ p.2 : ℕ) : ℤ))
  have hIvZ_card : ∀ p, (IvZ p).card = 2 * 2 ^ p.2 := by
    intro p
    simp only [IvZ, Int.card_Ico]
    have hdiff : (dyadicEnd t p.1 p.2 : ℤ) - (dyadicStart t p.1 p.2 : ℤ) =
        ((2 * 2 ^ p.2 : ℕ) : ℤ) := by
      have := dyadicEnd_eq t p.1 p.2; omega
    rw [hdiff]; exact Int.toNat_natCast _
  have hBigZ_card : ∀ p, (BigZ p).card = 6 * 2 ^ p.2 := by
    intro p
    simp only [BigZ, Int.card_Ico]
    have : ((dyadicStart t p.1 p.2 : ℤ) + 4 * ((2 ^ p.2 : ℕ) : ℤ)) -
           ((dyadicStart t p.1 p.2 : ℤ) - 2 * ((2 ^ p.2 : ℕ) : ℤ)) =
           ((6 * 2 ^ p.2 : ℕ) : ℤ) := by push_cast; ring
    rw [this]; exact Int.toNat_natCast _
  have hpwZ : S1.Pairwise (fun p q => Disjoint (IvZ p) (IvZ q)) := by
    apply List.Pairwise.imp _ hpw
    intro p q hdisj
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [IvZ, Finset.mem_Ico] at hx1 hx2
    have hx_nn : 0 ≤ x := by omega
    lift x to ℕ using hx_nn
    have h1 : x ∈ Finset.Ico (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have h2 : x ∈ Finset.Ico (dyadicStart t q.1 q.2) (dyadicEnd t q.1 q.2) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact Finset.disjoint_left.mp hdisj h1 h2
  have hmem_fold : ∀ (f : (ℕ × ℕ) → Finset ℤ) (M : List (ℕ × ℕ)) (x : ℤ),
      x ∈ M.foldr (fun p acc => f p ∪ acc) ∅ ↔ ∃ p ∈ M, x ∈ f p := by
    intro f M x
    induction M with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
      constructor
      · rintro (h | ⟨p, hp, hxp⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨p, Or.inr hp, hxp⟩
      · rintro ⟨p, rfl | hp, hxp⟩
        · exact Or.inl hxp
        · exact Or.inr ⟨p, hp, hxp⟩
  have hU_card : ∀ (L : List (ℕ × ℕ)),
      L.Pairwise (fun p q => Disjoint (IvZ p) (IvZ q)) →
      (L.foldr (fun q acc => IvZ q ∪ acc) ∅).card = (L.map (fun q => 2 * 2 ^ q.2)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a l ih =>
      intro hpw'
      rw [List.pairwise_cons] at hpw'
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hdisj_fold : Disjoint (IvZ a) (l.foldr (fun q acc => IvZ q ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro x hxa hxl
        obtain ⟨q, hq, hxq⟩ := (hmem_fold IvZ l x).mp hxl
        exact Finset.disjoint_left.mp (hpw'.1 q hq) hxa hxq
      rw [Finset.card_union_of_disjoint hdisj_fold, hIvZ_card a, ih hpw'.2]
  have hB_card : ∀ (M : List (ℕ × ℕ)),
      (M.foldr (fun p acc => BigZ p ∪ acc) ∅).card ≤ (M.map (fun p => 6 * 2 ^ p.2)).sum := by
    intro M
    induction M with
    | nil => simp
    | cons a l ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      calc (BigZ a ∪ l.foldr (fun p acc => BigZ p ∪ acc) ∅).card
          ≤ (BigZ a).card + (l.foldr (fun p acc => BigZ p ∪ acc) ∅).card := Finset.card_union_le _ _
        _ ≤ 6 * 2 ^ a.2 + (l.map (fun p => 6 * 2 ^ p.2)).sum := by rw [hBigZ_card a]; omega
  have hsub_union : S1.foldr (fun q acc => IvZ q ∪ acc) ∅ ⊆
      P.foldr (fun p acc => BigZ p ∪ acc) ∅ := by
    intro x hx
    rw [hmem_fold] at hx ⊢
    obtain ⟨q, hqS1, hxq⟩ := hx
    obtain ⟨p, hpP, hqp_le, hhit⟩ := hP_cov q hqS1
    have hpS1 : p ∈ S1 := hP_sub p hpP
    have hdisj_or_eq : q = p ∨ Disjoint (Finset.Ico (dyadicStart t q.1 q.2) (dyadicEnd t q.1 q.2))
                                        (Finset.Ico (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2)) := by
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right
        have hfind : ∀ (L : List (ℕ × ℕ)),
            L.Pairwise (fun a b => Disjoint (Finset.Ico (dyadicStart t a.1 a.2) (dyadicEnd t a.1 a.2))
                                            (Finset.Ico (dyadicStart t b.1 b.2) (dyadicEnd t b.1 b.2))) →
            q ∈ L → p ∈ L → q ≠ p →
            Disjoint (Finset.Ico (dyadicStart t q.1 q.2) (dyadicEnd t q.1 q.2))
                     (Finset.Ico (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2)) := by
          intro L
          induction L with
          | nil => simp
          | cons a l ihl =>
            intro hpw' hqL hpL hne
            rw [List.pairwise_cons] at hpw'
            rw [List.mem_cons] at hqL hpL
            rcases hqL with rfl | hql <;> rcases hpL with rfl | hpl
            · exact absurd rfl hne
            · exact hpw'.1 p hpl
            · exact (hpw'.1 q hql).symm
            · exact ihl hpw'.2 hql hpl hne
        exact hfind S1 hpw hqS1 hpS1 hqp
    have hleft_pq : rightExt = false → 2 ^ p.2 ≤ t ∧ 2 ^ q.2 ≤ t := fun h =>
      ⟨hleft_ok h p hpS1, hleft_ok h q hqS1⟩
    obtain ⟨hlo, hhi⟩ := dyadic_vitali_contain t rightExt p q hqp_le hleft_pq hdisj_or_eq hhit
    simp only [IvZ, BigZ, Finset.mem_Ico] at hxq ⊢
    exact ⟨p, hpP, by omega, by omega⟩
  have hcard_le := Finset.card_le_card hsub_union
  rw [hU_card S1 hpwZ] at hcard_le
  have hB := hB_card P
  have hsum_mul2 : ∀ (M : List (ℕ × ℕ)),
      (M.map (fun q => 2 * 2 ^ q.2)).sum = 2 * (M.map (fun q => 2 ^ q.2)).sum := by
    intro M; induction M with
    | nil => simp
    | cons a l ih => simp [ih]; ring
  have hsum_mul6 : ∀ (M : List (ℕ × ℕ)),
      (M.map (fun p => 6 * 2 ^ p.2)).sum = 6 * (M.map (fun p => 2 ^ p.2)).sum := by
    intro M; induction M with
    | nil => simp
    | cons a l ih => simp [ih]; ring
  rw [hsum_mul2] at hcard_le
  rw [hsum_mul6] at hB
  omega

/-! ### Helper Lemmas for Proposition 6 -/

/-- Total block weight `∑_{p ∈ L} 2^{p.2}` as a natural number (avoids `ℕ → ℝ` cast ambiguity). -/
def dyadicWeight (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun p => 2 ^ p.2)).sum

/-- Step A of Proposition 6: clean/dirty leaf bound on `S₂`. -/
private lemma s2_sq_lower_bound {m J t g_out s0_exp : ℕ} (χ : EdgeColoring m)
    (ht_end : t + 2 * 2 ^ J ≤ m)
    (hg_pos : 1 ≤ g_out)
    (hg_par : t = 0 ∨ 2 ≤ g_out)
    {τ : ℝ} (hs0_le_J : s0_exp ≤ J) :
    let S2 := collectS2 χ t τ s0_exp 0 J
    (dyadicWeight S2 : ℝ) -
      (7 / 2 : ℝ) * ((2 ^ s0_exp : ℕ) : ℝ) * ((Delta0 χ : ℝ) + (g_out : ℝ)) ≤
    ((S2.map (fun p => ((2 ^ p.2 : ℕ) : ℝ) * (dyadicAvg χ t p.1 p.2) ^ 2)).sum) := by
  classical
  intro S2
  set N2 : ℕ := 2 ^ J
  set s0 : ℕ := 2 ^ s0_exp
  obtain ⟨hS2_mem, hS2_pw⟩ := collectS2_props χ t τ s0_exp J 0 hs0_le_J
  have hW_start : dyadicStart t 0 J = t := by simp [dyadicStart]
  have hW_end : dyadicEnd t 0 J = t + 2 * N2 := by simp [dyadicEnd, N2]
  have hΔW_le : Delta_int χ t (t + 2 * N2) ≤ Delta0 χ + (g_out : ℤ) := by
    rcases hg_par with rfl | hg2
    · have := Delta_int_zero_le_Delta0_add_one χ (by omega : 0 + 2 * N2 ≤ m); omega
    · have := Delta_int_le_Delta0_add_two χ (a := t) (b := t + 2 * N2) (by omega) ht_end; omega
  let S2_iv := S2.map (fun p => (dyadicStart t p.1 p.2, dyadicEnd t p.1 p.2))
  let S2_badW := S2.filter (fun p => ¬ Disjoint (Finset.Ico (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2)) (W_bad χ))
  let S2_badΔ := S2.filter (fun p => Delta_int χ (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2) ≠ 0)
  have hbadW_card : S2_badW.length ≤ (W_bad χ).card := by
    have hpw_iv : S2_iv.Pairwise (fun a b => Disjoint (Finset.Ico a.1 a.2) (Finset.Ico b.1 b.2)) :=
      List.pairwise_map.mpr hS2_pw
    have h1 := count_intersecting_le_card (W_bad χ) S2_iv hpw_iv
    have hlen_eq : (S2_iv.filter (fun p => ¬ Disjoint (Finset.Ico p.1 p.2) (W_bad χ))).length =
        S2_badW.length := by
      simp only [S2_iv, S2_badW, List.filter_map, List.length_map]; rfl
    omega
  have hbadΔ_card : 2 * (S2_badΔ.length : ℤ) ≤ Delta_int χ t (t + 2 * N2) := by
    have hmem_iv : ∀ iv ∈ S2_iv, t ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ t + 2 * N2 ∧
        iv.1 % 2 = t % 2 ∧ iv.2 % 2 = t % 2 := by
      intro iv hiv
      rw [List.mem_map] at hiv
      rcases hiv with ⟨p, hp, rfl⟩
      obtain ⟨_, h1, h2⟩ := hS2_mem p hp
      rw [hW_start] at h1; rw [hW_end] at h2
      have hpow : 1 ≤ 2 ^ p.2 := Nat.one_le_pow _ _ (by norm_num)
      have hend := dyadicEnd_eq t p.1 p.2
      exact ⟨h1, by omega, h2, dyadicStart_mod2 t p.1 p.2, dyadicEnd_mod2 t p.1 p.2⟩
    have hpw_iv : S2_iv.Pairwise (fun a b => Disjoint (Finset.Ico a.1 a.2) (Finset.Ico b.1 b.2)) :=
      List.pairwise_map.mpr hS2_pw
    have hsum_le := sum_Delta_disjoint_parity χ S2_iv t (t + 2 * N2) (by omega) hmem_iv hpw_iv
    have hpar_W : t % 2 = (t + 2 * N2) % 2 := by omega
    rw [if_pos hpar_W, add_zero] at hsum_le
    have hterm_ge : ∀ (L : List (ℕ × ℕ)),
        (∀ p ∈ L, 0 ≤ Delta_int χ (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2) ∧
          Even (Delta_int χ (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2))) →
        2 * ((L.filter (fun p => Delta_int χ (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2) ≠ 0)).length : ℤ) ≤
          (L.map (fun p => Delta_int χ (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2))).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a l ih =>
        intro hall
        have ha := hall a List.mem_cons_self
        have hl := ih (fun p hp => hall p (List.mem_cons_of_mem _ hp))
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        split_ifs with hne
        · simp only [decide_eq_true_eq] at hne
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          rcases ha.2 with ⟨k, hk⟩
          omega
        · omega
    have hall_S2 : ∀ p ∈ S2, 0 ≤ Delta_int χ (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2) ∧
        Even (Delta_int χ (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2)) := by
      intro p _
      have hend := dyadicEnd_eq t p.1 p.2
      have hev_len : Even (dyadicEnd t p.1 p.2 - dyadicStart t p.1 p.2) :=
        ⟨2 ^ p.2, by omega⟩
      have hge := Delta_int_nonneg_of_even χ (by omega) hev_len
      have hev_Δ : Even (Delta_int χ (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2)) := by
        simp only [Delta_int]
        refine ⟨R_int χ (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2) +
                B_int χ (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2) - ((2 ^ p.2 : ℕ) : ℤ), ?_⟩
        have hdiff : (dyadicEnd t p.1 p.2 : ℤ) - (dyadicStart t p.1 p.2 : ℤ) = 2 * ((2 ^ p.2 : ℕ) : ℤ) := by
          omega
        omega
      exact ⟨hge, hev_Δ⟩
    have hge2 := hterm_ge S2 hall_S2
    have hmap_eq : (S2_iv.map (fun iv => Delta_int χ iv.1 iv.2)).sum =
        (S2.map (fun p => Delta_int χ (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2))).sum := by
      simp only [S2_iv, List.map_map]; rfl
    rw [hmap_eq] at hsum_le
    exact le_trans hge2 hsum_le
  have hS2_sq_lem : ∀ (L : List (ℕ × ℕ)),
      (∀ p ∈ L, p.2 = s0_exp ∧ dyadicEnd t p.1 p.2 ≤ m) →
      (dyadicWeight L : ℝ) -
      (s0 : ℝ) * (((L.filter (fun p => ¬ Disjoint (Finset.Ico (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2)) (W_bad χ))).length : ℝ) +
                  ((L.filter (fun p => Delta_int χ (dyadicStart t p.1 p.2) (dyadicEnd t p.1 p.2) ≠ 0)).length : ℝ)) ≤
      ((L.map (fun p => ((2 ^ p.2 : ℕ) : ℝ) * (dyadicAvg χ t p.1 p.2) ^ 2)).sum) := by
    intro L
    induction L with
    | nil => intro _; simp [dyadicWeight]
    | cons a l ih =>
      intro hall
      have ha := hall a List.mem_cons_self
      have hl := ih (fun p hp => hall p (List.mem_cons_of_mem _ hp))
      have hs0_nn : (0 : ℝ) ≤ (s0 : ℝ) := by positivity
      have ha_pow : ((2 ^ a.2 : ℕ) : ℝ) = (s0 : ℝ) := by rw [ha.1]
      have hsq_nn : (0 : ℝ) ≤ (s0 : ℝ) * (dyadicAvg χ t a.1 a.2) ^ 2 := by positivity
      have hw_cons : (dyadicWeight (a :: l) : ℝ) = (s0 : ℝ) + (dyadicWeight l : ℝ) := by
        simp only [dyadicWeight, List.map_cons, List.sum_cons, Nat.cast_add, ha_pow]
      rw [hw_cons]
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ha_pow]
      by_cases hW : Disjoint (Finset.Ico (dyadicStart t a.1 a.2) (dyadicEnd t a.1 a.2)) (W_bad χ)
      · by_cases hΔ : Delta_int χ (dyadicStart t a.1 a.2) (dyadicEnd t a.1 a.2) = 0
        · have havg1 : (dyadicAvg χ t a.1 a.2) ^ 2 = 1 := by
            have ha_end : dyadicEnd t a.1 s0_exp ≤ m := by rw [← ha.1]; exact ha.2
            have hW' : Disjoint (Finset.Ico (dyadicStart t a.1 s0_exp) (dyadicEnd t a.1 s0_exp)) (W_bad χ) := by
              rw [← ha.1]; exact hW
            have hΔ' : Delta_int χ (dyadicStart t a.1 s0_exp) (dyadicEnd t a.1 s0_exp) = 0 := by
              rw [← ha.1]; exact hΔ
            rw [ha.1]
            exact clean_leaf_avg_sq_eq_one χ ha_end hW' hΔ'
          simp only [hW, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hΔ, ne_eq]
          rw [havg1, mul_one]; linarith
        · simp only [hW, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
            hΔ, ne_eq, not_false_eq_true, decide_true, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
      · simp only [hW, not_false_eq_true, decide_true, ↓reduceIte,
          List.length_cons, Nat.cast_add, Nat.cast_one]
        split_ifs
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
        · linarith
  have hS2_sq := hS2_sq_lem S2 (fun p hp => by
    obtain ⟨h1, _, h2⟩ := hS2_mem p hp
    rw [hW_end] at h2
    exact ⟨h1, by omega⟩)
  have hdirty_bound : (S2_badW.length : ℝ) + (S2_badΔ.length : ℝ) ≤
      (7 / 2 : ℝ) * ((Delta0 χ : ℝ) + (g_out : ℝ)) := by
    have hW_le := W_bad_card_le χ
    have h1 : (S2_badW.length : ℤ) ≤ 3 * Delta0 χ + 3 := by omega
    have h2 : 2 * (S2_badΔ.length : ℤ) ≤ Delta0 χ + (g_out : ℤ) := le_trans hbadΔ_card hΔW_le
    have h1R : (S2_badW.length : ℝ) ≤ 3 * (Delta0 χ : ℝ) + 3 := by exact_mod_cast h1
    have h2R : 2 * (S2_badΔ.length : ℝ) ≤ (Delta0 χ : ℝ) + (g_out : ℝ) := by exact_mod_cast h2
    have hgR : (1 : ℝ) ≤ (g_out : ℝ) := by exact_mod_cast hg_pos
    linarith
  have hs0_nn : (0 : ℝ) ≤ (s0 : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hdirty_bound hs0_nn
  linarith

/-- Step B of Proposition 6: Vitali covering + Lemma 5 gives `∑_{S1} |I| ≤ (18 / τ) * (Δ₀ + g_out)`. -/
private lemma s1_vitali_upper_bound {m J t g_out s0_exp : ℕ} (χ : EdgeColoring m)
    (ht_end : t + 2 * 2 ^ J ≤ m)
    (hext : t + 3 * 2 ^ J ≤ m ∨ 2 ^ J ≤ t)
    (hg_pos : 1 ≤ g_out)
    (hg_par : t = 0 ∨ 2 ≤ g_out)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hs0_lo : 2 / τ ≤ ((2 ^ s0_exp : ℕ) : ℝ))
    (hs0_le : s0_exp + 1 ≤ J) :
    let S1 := collectS1 χ t τ s0_exp 0 J
    (dyadicWeight S1 : ℝ) ≤
      (18 / τ) * ((Delta0 χ : ℝ) + (g_out : ℝ)) := by
  intro S1
  set N2 : ℕ := 2 ^ J
  set s0 : ℕ := 2 ^ s0_exp
  obtain ⟨hS1_mem, hS1_pw⟩ := collectS1_props χ t τ s0_exp J 0 (by omega)
  have hW_start : dyadicStart t 0 J = t := by simp [dyadicStart]
  have hW_end : dyadicEnd t 0 J = t + 2 * N2 := by simp [dyadicEnd, N2]
  let rightExt : Bool := decide (t + 3 * N2 ≤ m)
  set P := vitaliGreedy t rightExt S1
  obtain ⟨hP_sub, hP_pw, _⟩ := vitaliGreedy_spec t rightExt S1
  have hleft_ok : rightExt = false → ∀ p ∈ S1, 2 ^ p.2 ≤ t := by
    intro hfalse p hp
    have hnotR : ¬ (t + 3 * N2 ≤ m) := by simpa [rightExt] using hfalse
    have hL : N2 ≤ t := by rcases hext with h | h; exact absurd h hnotR; exact h
    have hpe := (hS1_mem p hp).2.1
    have hpow_le : 2 ^ p.2 ≤ N2 := Nat.pow_le_pow_right (by norm_num) hpe
    omega
  have hvitali := dyadic_vitali_factor_three t rightExt S1 hleft_ok hS1_pw
  -- Bound Δ(T_p) ≥ (τ / 6) * 2^{p.2} for every p ∈ P using Lemma 5 (threeBlock_even)
  have hP_gain : ∀ p ∈ P,
      (τ / 6) * ((2 ^ p.2 : ℕ) : ℝ) ≤
        (Delta_int χ (tripleStart t rightExt p) (tripleEnd t rightExt p) : ℝ) := by
    intro p hp
    have hpS1 := hP_sub p hp
    obtain ⟨hp_lo, hp_hi, hp_jump, _, _⟩ := hS1_mem p hpS1
    set k := 2 ^ p.2
    have hk_even : Even k := ⟨2 ^ (p.2 - 1), by
      have : p.2 = (p.2 - 1) + 1 := by omega
      conv_lhs => rw [show k = 2 ^ p.2 from rfl, this, pow_succ]
      ring⟩
    have hk_ge_2s0 : 2 * s0 ≤ k := by
      have : 2 ^ (s0_exp + 1) ≤ 2 ^ p.2 := Nat.pow_le_pow_right (by norm_num) hp_lo
      simpa [s0, k, pow_succ, mul_comm] using this
    have h4_le : (4 : ℝ) ≤ τ * (k : ℝ) := by
      have h1 : (2 : ℝ) ≤ τ * (s0 : ℝ) := by
        have := (div_le_iff₀ hτ_pos).mp hs0_lo; linarith
      have h2 : 2 * (s0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_2s0
      nlinarith
    have hD_diff_eq := haarDetail_eq_D_diff χ t p.1 p.2 (by omega)
    have habs_ge : τ * (k : ℝ) ≤
        |(D_int χ (dyadicStart t (2 * p.1 + 1) (p.2 - 1)) (dyadicEnd t (2 * p.1 + 1) (p.2 - 1)) : ℝ) -
         (D_int χ (dyadicStart t (2 * p.1) (p.2 - 1)) (dyadicEnd t (2 * p.1) (p.2 - 1)) : ℝ)| := by
      rw [← hD_diff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ))]
      nlinarith
    have h3b_bound :
        |(D_int χ (dyadicStart t (2 * p.1 + 1) (p.2 - 1)) (dyadicEnd t (2 * p.1 + 1) (p.2 - 1)) : ℤ) -
         (D_int χ (dyadicStart t (2 * p.1) (p.2 - 1)) (dyadicEnd t (2 * p.1) (p.2 - 1)) : ℤ)| ≤
        3 * Delta_int χ (tripleStart t rightExt p) (tripleEnd t rightExt p) + 2 := by
      have hpow_half : 2 * 2 ^ (p.2 - 1) = k := by
        have : p.2 = (p.2 - 1) + 1 := by omega
        conv_rhs => rw [show k = 2 ^ p.2 from rfl, this, pow_succ]
        ring
      have hY_start : dyadicStart t (2 * p.1) (p.2 - 1) = dyadicStart t p.1 p.2 := by
        simp only [dyadicStart]
        calc t + 2 * (2 * p.1) * 2 ^ (p.2 - 1) = t + 2 * p.1 * (2 * 2 ^ (p.2 - 1)) := by ring
          _ = t + 2 * p.1 * k := by rw [hpow_half]
      have hY_end : dyadicEnd t (2 * p.1) (p.2 - 1) = dyadicStart t p.1 p.2 + k := by
        simp only [dyadicEnd, dyadicStart]
        calc t + 2 * (2 * p.1 + 1) * 2 ^ (p.2 - 1) = t + 2 * p.1 * (2 * 2 ^ (p.2 - 1)) + 2 * 2 ^ (p.2 - 1) := by ring
          _ = t + 2 * p.1 * k + k := by rw [hpow_half]
      have hZ_start : dyadicStart t (2 * p.1 + 1) (p.2 - 1) = dyadicStart t p.1 p.2 + k := by
        simp only [dyadicStart]
        calc t + 2 * (2 * p.1 + 1) * 2 ^ (p.2 - 1) = t + 2 * p.1 * (2 * 2 ^ (p.2 - 1)) + 2 * 2 ^ (p.2 - 1) := by ring
          _ = t + 2 * p.1 * k + k := by rw [hpow_half]
      have hZ_end : dyadicEnd t (2 * p.1 + 1) (p.2 - 1) = dyadicStart t p.1 p.2 + 2 * k := by
        simp only [dyadicEnd, dyadicStart]
        calc t + 2 * (2 * p.1 + 1 + 1) * 2 ^ (p.2 - 1) = t + 2 * p.1 * (2 * 2 ^ (p.2 - 1)) + 2 * (2 * 2 ^ (p.2 - 1)) := by ring
          _ = t + 2 * p.1 * k + 2 * k := by rw [hpow_half]
      rw [hY_start, hY_end, hZ_start, hZ_end]
      cases hr : rightExt
      · have hkt : k ≤ t := hleft_ok hr p hpS1
        have hle_a : k ≤ dyadicStart t p.1 p.2 := by simp only [dyadicStart]; omega
        set x0 := dyadicStart t p.1 p.2 - k
        have h3 := (threeBlock_even χ x0 k hk_even).1
        have h1 : x0 + k = dyadicStart t p.1 p.2 := by omega
        have h2 : x0 + 2 * k = dyadicStart t p.1 p.2 + k := by omega
        have h3e : x0 + 3 * k = dyadicStart t p.1 p.2 + 2 * k := by omega
        have hts : tripleStart t false p = x0 := rfl
        have hte : tripleEnd t false p = x0 + 3 * k := by
          simp only [tripleEnd, Bool.false_eq_true, ↓reduceIte]
          have := dyadicEnd_eq t p.1 p.2; omega
        rw [hts, hte]
        simpa only [h1, h2, h3e] using h3
      · set x0 := dyadicStart t p.1 p.2
        have h3 := (threeBlock_even χ x0 k hk_even).2
        have hts : tripleStart t true p = x0 := rfl
        have hte : tripleEnd t true p = x0 + 3 * k := rfl
        rw [hts, hte]
        exact h3
    have h3b_R : |(D_int χ (dyadicStart t (2 * p.1 + 1) (p.2 - 1)) (dyadicEnd t (2 * p.1 + 1) (p.2 - 1)) : ℝ) -
        (D_int χ (dyadicStart t (2 * p.1) (p.2 - 1)) (dyadicEnd t (2 * p.1) (p.2 - 1)) : ℝ)| ≤
        3 * (Delta_int χ (tripleStart t rightExt p) (tripleEnd t rightExt p) : ℝ) + 2 := by
      exact_mod_cast h3b_bound
    linarith
  -- Sum Δ(T_p) over P ≤ Δ₀ + g_out via parity-aligned packing
  have hP_sum_le : ((P.map (fun p => Delta_int χ (tripleStart t rightExt p) (tripleEnd t rightExt p))).sum : ℤ) ≤
      Delta0 χ + (g_out : ℤ) := by
    let P_iv := P.map (fun p => (tripleStart t rightExt p, tripleEnd t rightExt p))
    have hpw_P : P_iv.Pairwise (fun a b => Disjoint (Finset.Ico a.1 a.2) (Finset.Ico b.1 b.2)) :=
      List.pairwise_map.mpr hP_pw
    have hmap_eq : (P_iv.map (fun iv => Delta_int χ iv.1 iv.2)).sum =
        (P.map (fun p => Delta_int χ (tripleStart t rightExt p) (tripleEnd t rightExt p))).sum := by
      simp only [P_iv, List.map_map]; rfl
    rw [← hmap_eq]
    have hP_iv_props : ∀ iv ∈ P_iv,
        t % 2 ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ m ∧ iv.1 % 2 = t % 2 ∧ iv.2 % 2 = t % 2 := by
      intro iv hiv
      rw [List.mem_map] at hiv
      rcases hiv with ⟨p, hp, rfl⟩
      have hpS1 := hP_sub p hp
      obtain ⟨hp_lo, hp_hi, _, hstart, hend⟩ := hS1_mem p hpS1
      rw [hW_start] at hstart; rw [hW_end] at hend
      have hpow_even : 2 ^ p.2 % 2 = 0 := by
        have : p.2 = (p.2 - 1) + 1 := by omega
        rw [this, pow_succ]; omega
      have hpow_pos : 1 ≤ 2 ^ p.2 := Nat.one_le_pow _ _ (by norm_num)
      have hpow_le : 2 ^ p.2 ≤ N2 := Nat.pow_le_pow_right (by norm_num) hp_hi
      have hds_mod := dyadicStart_mod2 t p.1 p.2
      have hde_mod := dyadicEnd_mod2 t p.1 p.2
      have hde_eq := dyadicEnd_eq t p.1 p.2
      cases hr : rightExt
      · have hkt : 2 ^ p.2 ≤ t := hleft_ok hr p hpS1
        simp only [tripleStart, tripleEnd, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, by omega, hde_mod⟩
      · have hR_ext : t + 3 * N2 ≤ m := by simpa [rightExt] using hr
        simp only [tripleStart, tripleEnd, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, hds_mod, by omega⟩
    rcases hg_par with rfl | hg2
    · have hmem0 : ∀ iv ∈ P_iv, 0 ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ m ∧ iv.1 % 2 = 0 % 2 ∧ iv.2 % 2 = 0 % 2 := by
        intro iv hiv
        have := hP_iv_props iv hiv
        exact ⟨Nat.zero_le _, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩
      have hpack := sum_Delta_disjoint_parity χ P_iv 0 m (Nat.zero_le m) hmem0 hpw_P
      have hΔ0 : Delta_int χ 0 m = Delta0 χ := rfl
      rw [hΔ0] at hpack
      split_ifs at hpack <;> omega
    · by_cases hPnil : P_iv = []
      · rw [hPnil, List.map_nil, List.sum_nil]
        have := Delta_int_ge_neg_one χ (Nat.zero_le m)
        change -1 ≤ Delta0 χ at this
        omega
      · have hlo_le_m : t % 2 ≤ m := by
          rcases List.exists_mem_of_ne_nil P_iv hPnil with ⟨iv, hiv⟩
          have := hP_iv_props iv hiv; omega
        have hmem_t : ∀ iv ∈ P_iv, t % 2 ≤ iv.1 ∧ iv.1 < iv.2 ∧ iv.2 ≤ m ∧
            iv.1 % 2 = (t % 2) % 2 ∧ iv.2 % 2 = (t % 2) % 2 := by
          intro iv hiv
          have := hP_iv_props iv hiv
          exact ⟨this.1, this.2.1, this.2.2.1, by omega, by omega⟩
        have hpack := sum_Delta_disjoint_parity χ P_iv (t % 2) m hlo_le_m hmem_t hpw_P
        have hleft_gap := Delta_int_ge_neg_one χ (Nat.zero_le (t % 2))
        have hadd := Delta_int_add χ 0 (t % 2) m
        have hΔ0 : Delta_int χ 0 m = Delta0 χ := rfl
        split_ifs at hpack <;> omega
  have hP_gain_sum :
      (τ / 6) * (dyadicWeight P : ℝ) ≤
        ((P.map (fun p => Delta_int χ (tripleStart t rightExt p) (tripleEnd t rightExt p))).sum : ℝ) := by
    have haux : ∀ (L : List (ℕ × ℕ)),
        (∀ p ∈ L, (τ / 6) * ((2 ^ p.2 : ℕ) : ℝ) ≤
          (Delta_int χ (tripleStart t rightExt p) (tripleEnd t rightExt p) : ℝ)) →
        (τ / 6) * (dyadicWeight L : ℝ) ≤
          ((L.map (fun p => Delta_int χ (tripleStart t rightExt p) (tripleEnd t rightExt p))).sum : ℝ) := by
      intro L
      induction L with
      | nil => intro _; simp [dyadicWeight]
      | cons a l ih =>
        intro hall
        have ha := hall a List.mem_cons_self
        have hl := ih (fun p hp => hall p (List.mem_cons_of_mem _ hp))
        have hw : (dyadicWeight (a :: l) : ℝ) = ((2 ^ a.2 : ℕ) : ℝ) + (dyadicWeight l : ℝ) := by
          simp only [dyadicWeight, List.map_cons, List.sum_cons, Nat.cast_add]
        rw [hw]
        simp only [List.map_cons, List.sum_cons, Int.cast_add]
        linarith
    exact haux P hP_gain
  have hP_sum_R : ((P.map (fun p => Delta_int χ (tripleStart t rightExt p) (tripleEnd t rightExt p))).sum : ℝ) ≤
      (Delta0 χ : ℝ) + (g_out : ℝ) := by exact_mod_cast hP_sum_le
  have hvitali_R : (dyadicWeight S1 : ℝ) ≤ 3 * (dyadicWeight P : ℝ) := by
    have hcast : (dyadicWeight S1 : ℝ) ≤ ((3 * dyadicWeight P : ℕ) : ℝ) := Nat.cast_le.mpr hvitali
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  have h1 : (τ / 18) * (dyadicWeight S1 : ℝ) ≤ (Delta0 χ : ℝ) + (g_out : ℝ) := by
    nlinarith
  have h2 : (dyadicWeight S1 : ℝ) * τ ≤ 18 * ((Delta0 χ : ℝ) + (g_out : ℝ)) := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ_pos]
  linarith

/-! ### Proposition 6: Window Stopping-Time Engine -/

/-- Proposition 6 (Window Stopping-Time Engine):
    For a window `W = [t, t + 2 * 2^J) ⊆ [0, m)` (`J ≥ 5`) that is either right-extendable
    (`t + 3 * 2^J ≤ m`) or left-extendable (`2^J ≤ t`), with `g_out ≥ 1` (`g_out = 1` allowed
    when `t = 0`, else `g_out ≥ 2`), and threshold `τ > 0` with `s0 = 2^s0_exp ∈ [2/τ, 4/τ)`
    and `s0_exp + 1 ≤ J`:
    `Δ₀ + g_out > (τ / 32) * (V_W - J * N₂ * τ^2)`. -/
theorem window_stopping_engine {m J t g_out s0_exp : ℕ} (χ : EdgeColoring m)
    (_hJ : 5 ≤ J)
    (ht_end : t + 2 * 2 ^ J ≤ m)
    (hext : t + 3 * 2 ^ J ≤ m ∨ 2 ^ J ≤ t)
    (hg_pos : 1 ≤ g_out)
    (hg_par : t = 0 ∨ 2 ≤ g_out)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (hs0_exp_pos : 1 ≤ s0_exp)
    (hs0_lo : 2 / τ ≤ ((2 ^ s0_exp : ℕ) : ℝ))
    (hs0_hi : ((2 ^ s0_exp : ℕ) : ℝ) < 4 / τ)
    (hs0_le : s0_exp + 1 ≤ J)
    (_hV_gt : (J : ℝ) * ((2 ^ J : ℕ) : ℝ) * τ ^ 2 <
      ((2 ^ J : ℕ) : ℝ) * (1 - (dyadicAvg χ t 0 J) ^ 2)) :
    (τ / 32) * (((2 ^ J : ℕ) : ℝ) * (1 - (dyadicAvg χ t 0 J) ^ 2) -
      (J : ℝ) * ((2 ^ J : ℕ) : ℝ) * τ ^ 2) <
    (Delta0 χ : ℝ) + (g_out : ℝ) := by
  have hs0_le_J : s0_exp ≤ J := by omega
  have hOS := optional_stopping_identity χ t τ s0_exp J 0 hs0_le_J
  have hU_le := collectU_variance_le χ t τ (le_of_lt hτ_pos) s0_exp J 0 hs0_le_J
  have hsub_lt : ((J - s0_exp : ℕ) : ℝ) < (J : ℝ) := by
    exact_mod_cast (show J - s0_exp < J by omega)
  have hN2_pos : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := by positivity
  have hτ2_pos : (0 : ℝ) < τ ^ 2 := by positivity
  have hU_lt : ((collectU χ t τ s0_exp 0 J).map (fun p => ((2 ^ p.2 : ℕ) : ℝ) * (haarDetail χ t p.1 p.2) ^ 2)).sum <
      (J : ℝ) * ((2 ^ J : ℕ) : ℝ) * τ ^ 2 :=
    lt_of_le_of_lt hU_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hsub_lt hN2_pos) hτ2_pos)
  have hS1_sq_nn : 0 ≤ ((collectS1 χ t τ s0_exp 0 J).map
      (fun p => ((2 ^ p.2 : ℕ) : ℝ) * (dyadicAvg χ t p.1 p.2) ^ 2)).sum := by
    apply List.sum_nonneg
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨p, _, rfl⟩
    positivity
  have hsz : dyadicWeight (collectS1 χ t τ s0_exp 0 J) + dyadicWeight (collectS2 χ t τ s0_exp 0 J) = 2 ^ J :=
    collect_size_sum χ t τ s0_exp J 0 hs0_le_J
  have hszR : (dyadicWeight (collectS1 χ t τ s0_exp 0 J) : ℝ) +
      (dyadicWeight (collectS2 χ t τ s0_exp 0 J) : ℝ) = ((2 ^ J : ℕ) : ℝ) := by
    have hcast := congrArg (Nat.cast (R := ℝ)) hsz
    simpa only [Nat.cast_add] using hcast
  have hS2_lb := s2_sq_lower_bound χ ht_end hg_pos hg_par (τ := τ) hs0_le_J
  have hS1_ub := s1_vitali_upper_bound χ ht_end hext hg_pos hg_par hτ_pos hs0_lo hs0_le
  dsimp only at hS2_lb hS1_ub
  -- Abstract scalar quantities to keep linear arithmetic instantaneous
  generalize (dyadicWeight (collectS1 χ t τ s0_exp 0 J) : ℝ) = aS1 at hszR hS1_ub
  generalize (dyadicWeight (collectS2 χ t τ s0_exp 0 J) : ℝ) = aS2 at hszR hS2_lb
  generalize (((collectS1 χ t τ s0_exp 0 J).map (fun p => ((2 ^ p.2 : ℕ) : ℝ) * (dyadicAvg χ t p.1 p.2) ^ 2)).sum) = qS1 at hOS hS1_sq_nn
  generalize (((collectS2 χ t τ s0_exp 0 J).map (fun p => ((2 ^ p.2 : ℕ) : ℝ) * (dyadicAvg χ t p.1 p.2) ^ 2)).sum) = qS2 at hOS hS2_lb
  generalize (((collectU χ t τ s0_exp 0 J).map (fun p => ((2 ^ p.2 : ℕ) : ℝ) * (haarDetail χ t p.1 p.2) ^ 2)).sum) = qU at hOS hU_lt
  have hΔg_nonneg : (0 : ℝ) ≤ (Delta0 χ : ℝ) + (g_out : ℝ) := by
    have h1 : -1 ≤ Delta0 χ := Delta_int_ge_neg_one χ (Nat.zero_le m)
    have h2 : (1 : ℤ) ≤ (g_out : ℤ) := by exact_mod_cast hg_pos
    have h3 : (0 : ℤ) ≤ Delta0 χ + (g_out : ℤ) := by omega
    exact_mod_cast h3
  have hs0_term : (7 / 2 : ℝ) * ((2 ^ s0_exp : ℕ) : ℝ) * ((Delta0 χ : ℝ) + (g_out : ℝ)) ≤
      (14 / τ) * ((Delta0 χ : ℝ) + (g_out : ℝ)) := by
    have h14 : (7 / 2 : ℝ) * (4 / τ) = 14 / τ := by ring
    have h1 : (7 / 2 : ℝ) * ((2 ^ s0_exp : ℕ) : ℝ) ≤ 14 / τ := by linarith
    exact mul_le_mul_of_nonneg_right h1 hΔg_nonneg
  have hdist : ((2 ^ J : ℕ) : ℝ) * (1 - (dyadicAvg χ t 0 J) ^ 2) =
      ((2 ^ J : ℕ) : ℝ) - ((2 ^ J : ℕ) : ℝ) * (dyadicAvg χ t 0 J) ^ 2 := by ring
  have hcomb : ((2 ^ J : ℕ) : ℝ) * (1 - (dyadicAvg χ t 0 J) ^ 2) -
      (J : ℝ) * ((2 ^ J : ℕ) : ℝ) * τ ^ 2 <
      (32 / τ) * ((Delta0 χ : ℝ) + (g_out : ℝ)) := by
    have h32 : (18 / τ) * ((Delta0 χ : ℝ) + (g_out : ℝ)) +
               (14 / τ) * ((Delta0 χ : ℝ) + (g_out : ℝ)) =
               (32 / τ) * ((Delta0 χ : ℝ) + (g_out : ℝ)) := by ring
    linarith
  have hmul_τ : τ * (((2 ^ J : ℕ) : ℝ) * (1 - (dyadicAvg χ t 0 J) ^ 2) -
      (J : ℝ) * ((2 ^ J : ℕ) : ℝ) * τ ^ 2) <
      32 * ((Delta0 χ : ℝ) + (g_out : ℝ)) := by
    have := mul_lt_mul_of_pos_left hcomb hτ_pos
    have hrhs : τ * ((32 / τ) * ((Delta0 χ : ℝ) + (g_out : ℝ))) =
        32 * ((Delta0 χ : ℝ) + (g_out : ℝ)) := by
      field_simp [ne_of_gt hτ_pos]
    linarith
  linarith

end NonNestedRamsey
