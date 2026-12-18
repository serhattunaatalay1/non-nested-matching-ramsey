import NonNestedRamsey.SuperCrossing

/-!
# Lemma 3 (Threshold Cliques, Gap Identity, Bad-Vertex Bound) and Corollary 4

We formalize Lemma 3 using the sorted list `L = (A ∪ Bthr).sort (· ≤ ·)`:
- (i) Intervals avoiding `A` (resp. `Bthr`) have `μ_R = 0` (resp. `μ_B = 0`), and
  every open gap between consecutive elements of `A ∪ Bthr` has length `≤ 1`.
- (ii) Exact gap identity: `Delta0 χ = 2 * c + E - 1`.
- (iii) Bad-vertex bound: `|W_bad| ≤ 3 * Delta0 χ + 3` (and `|transIdx| ≤ 3 * E`).
- (iv) Every interval `Ico a b ⊆ [0, m)` disjoint from `W_bad` avoids `A` or avoids `Bthr`.
- Corollary 4 (Base Bound): For all `k, n ≥ 2` and `m ≥ 2n + 2k - 3`, every 2-coloring
  of `K_m` has `R(m) ≥ k` or `B(m) ≥ n`.
-/

namespace NonNestedRamsey

open Finset

/-- Red prefix threshold set `A = {x < m | R(x+1) = R(x) + 1}`. -/
noncomputable def A_thr {m : ℕ} (χ : EdgeColoring m) : Finset ℕ :=
  (Finset.range m).filter (fun x => R_pre χ (x + 1) = R_pre χ x + 1)

/-- Blue prefix threshold set `B_thr = {x < m | B(x+1) = B(x) + 1}`. -/
noncomputable def B_thr {m : ℕ} (χ : EdgeColoring m) : Finset ℕ :=
  (Finset.range m).filter (fun x => B_pre χ (x + 1) = B_pre χ x + 1)

/-- Shared prefix thresholds `C = A ∩ B_thr`. -/
noncomputable def C_thr {m : ℕ} (χ : EdgeColoring m) : Finset ℕ :=
  A_thr χ ∩ B_thr χ

/-- All prefix thresholds `U = A ∪ B_thr`. -/
noncomputable def U_thr {m : ℕ} (χ : EdgeColoring m) : Finset ℕ :=
  A_thr χ ∪ B_thr χ

lemma A_thr_swap {m : ℕ} (χ : EdgeColoring m) : A_thr χ.swap = B_thr χ := by
  ext x; simp [A_thr, B_thr, R_pre_swap]

lemma B_thr_swap {m : ℕ} (χ : EdgeColoring m) : B_thr χ.swap = A_thr χ := by
  ext x; simp [A_thr, B_thr, B_pre_swap]

lemma C_thr_swap {m : ℕ} (χ : EdgeColoring m) : C_thr χ.swap = C_thr χ := by
  simp [C_thr, A_thr_swap, B_thr_swap, Finset.inter_comm]

lemma U_thr_swap {m : ℕ} (χ : EdgeColoring m) : U_thr χ.swap = U_thr χ := by
  simp [U_thr, A_thr_swap, B_thr_swap, Finset.union_comm]

lemma R_int_eq_card_inter_A {m : ℕ} (χ : EdgeColoring m) {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    R_int χ a b = ((Finset.Ico a b ∩ A_thr χ).card : ℤ) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp [R_int]
  | succ b ih =>
    by_cases hab' : a = b + 1
    · subst hab'
      simp [R_int]
    · have hab_le : a ≤ b := by omega
      have hbm_le : b ≤ m := by omega
      have hih := ih hab_le hbm_le
      have hsplit : Finset.Ico a (b + 1) ∩ A_thr χ =
          (Finset.Ico a b ∩ A_thr χ) ∪ (if b ∈ A_thr χ then {b} else ∅) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_union]
        split_ifs with hb
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hax, hxb⟩, hxA⟩
            by_cases hxb' : x = b
            · right; exact hxb'
            · left; exact ⟨⟨hax, by omega⟩, hxA⟩
          · rintro (⟨⟨hax, hxb⟩, hxA⟩ | rfl)
            · exact ⟨⟨hax, by omega⟩, hxA⟩
            · exact ⟨⟨hab_le, by omega⟩, hb⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨⟨hax, hxb⟩, hxA⟩
            have hne : x ≠ b := fun h => hb (h ▸ hxA)
            exact ⟨⟨hax, by omega⟩, hxA⟩
          · rintro ⟨⟨hax, hxb⟩, hxA⟩
            exact ⟨⟨hax, by omega⟩, hxA⟩
      have hstep := R_pre_step χ b
      have hb_iff : b ∈ A_thr χ ↔ R_pre χ (b + 1) = R_pre χ b + 1 := by
        simp only [A_thr, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      have hadd : R_int χ a (b + 1) = R_int χ a b + ((R_pre χ (b + 1) : ℤ) - (R_pre χ b : ℤ)) := by
        simp [R_int]
      rw [hadd, hih, hsplit]
      split_ifs with hb
      · have hdisj : Disjoint (Finset.Ico a b ∩ A_thr χ) {b} := by
          rw [Finset.disjoint_singleton_right]
          intro hmem
          have := (Finset.mem_Ico.mp (Finset.mem_inter.mp hmem).1).2
          omega
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
        have hinc := hb_iff.mp hb
        push_cast; omega
      · rw [Finset.union_empty]
        have hnoinc : R_pre χ (b + 1) = R_pre χ b := by
          have := mt hb_iff.mpr hb
          omega
        omega

lemma B_int_eq_card_inter_B {m : ℕ} (χ : EdgeColoring m) {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    B_int χ a b = ((Finset.Ico a b ∩ B_thr χ).card : ℤ) := by
  simpa only [R_int_swap, A_thr_swap] using R_int_eq_card_inter_A χ.swap hab hbm

lemma A_thr_card {m : ℕ} (χ : EdgeColoring m) : (A_thr χ).card = R_pre χ m := by
  have h := R_int_eq_card_inter_A χ (Nat.zero_le m) (le_refl m)
  have hinter : Finset.Ico 0 m ∩ A_thr χ = A_thr χ := by
    rw [Finset.inter_eq_right]
    intro x hx
    exact Finset.mem_Ico.mpr ⟨Nat.zero_le x, Finset.mem_range.mp (Finset.mem_filter.mp hx).1⟩
  rw [hinter] at h
  simp only [R_int, R_pre_zero, Nat.cast_zero, sub_zero] at h
  omega

lemma B_thr_card {m : ℕ} (χ : EdgeColoring m) : (B_thr χ).card = B_pre χ m := by
  simpa only [A_thr_swap, R_pre_swap] using A_thr_card χ.swap

lemma U_thr_card_add_C {m : ℕ} (χ : EdgeColoring m) :
    (U_thr χ).card + (C_thr χ).card = R_pre χ m + B_pre χ m := by
  rw [U_thr, C_thr, Finset.card_union_add_card_inter, A_thr_card, B_thr_card]

/-- Lemma 3(i), part 1: intervals disjoint from `A` have `μ_R = 0`. -/
lemma mu_red_eq_zero_of_disjoint_A {m : ℕ} (χ : EdgeColoring m) {a b : ℕ}
    (hab : a ≤ b) (hbm : b ≤ m) (hdisj : Disjoint (Finset.Ico a b) (A_thr χ)) :
    mu χ .red (Finset.Ico a b) = 0 := by
  have h1 := mu_le_R_int χ hab
  rw [R_int_eq_card_inter_A χ hab hbm, Finset.disjoint_iff_inter_eq_empty.mp hdisj] at h1
  simp at h1
  omega

/-- Lemma 3(i), part 2: intervals disjoint from `B_thr` have `μ_B = 0`. -/
lemma mu_blue_eq_zero_of_disjoint_B {m : ℕ} (χ : EdgeColoring m) {a b : ℕ}
    (hab : a ≤ b) (hbm : b ≤ m) (hdisj : Disjoint (Finset.Ico a b) (B_thr χ)) :
    mu χ .blue (Finset.Ico a b) = 0 := by
  simpa only [mu_swap, Color.swap_red] using
    mu_red_eq_zero_of_disjoint_A χ.swap hab hbm (by simpa [A_thr_swap] using hdisj)

/-- Lemma 3(i), part 3: intervals disjoint from `A ∪ B_thr` have length `≤ 1`. -/
lemma length_le_one_of_disjoint_U {m : ℕ} (χ : EdgeColoring m) {a b : ℕ}
    (hab : a ≤ b) (hbm : b ≤ m) (hdisj : Disjoint (Finset.Ico a b) (U_thr χ)) :
    b - a ≤ 1 := by
  have hdisjA : Disjoint (Finset.Ico a b) (A_thr χ) :=
    Disjoint.mono_right Finset.subset_union_left hdisj
  have hdisjB : Disjoint (Finset.Ico a b) (B_thr χ) :=
    Disjoint.mono_right Finset.subset_union_right hdisj
  have hR := mu_red_eq_zero_of_disjoint_A χ hab hbm hdisjA
  have hB := mu_blue_eq_zero_of_disjoint_B χ hab hbm hdisjB
  have hpig := mu_pigeonhole χ a b
  omega

/-! ### Sorted Threshold List, Gaps, and Bad Vertices -/

/-- Sorted list of all prefix thresholds `A ∪ B_thr`. -/
noncomputable def thrList {m : ℕ} (χ : EdgeColoring m) : List ℕ :=
  (U_thr χ).sort (· ≤ ·)

lemma thrList_length {m : ℕ} (χ : EdgeColoring m) :
    (thrList χ).length = (U_thr χ).card :=
  Finset.length_sort (· ≤ ·)

lemma thrList_sorted {m : ℕ} (χ : EdgeColoring m) :
    (thrList χ).Pairwise (· < ·) :=
  finset_sort_pairwise_lt (U_thr χ)

lemma thrList_get_mem {m : ℕ} (χ : EdgeColoring m) {i : ℕ} (hi : i < (thrList χ).length) :
    (thrList χ)[i] ∈ U_thr χ :=
  (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)

lemma thrList_get_lt_m {m : ℕ} (χ : EdgeColoring m) {i : ℕ} (hi : i < (thrList χ).length) :
    (thrList χ)[i] < m := by
  have hmem := thrList_get_mem χ hi
  rw [U_thr, Finset.mem_union] at hmem
  rcases hmem with hA | hB
  · exact Finset.mem_range.mp (Finset.mem_filter.mp hA).1
  · exact Finset.mem_range.mp (Finset.mem_filter.mp hB).1

lemma thrList_get_strictMono {m : ℕ} (χ : EdgeColoring m) {i j : ℕ}
    (hi : i < (thrList χ).length) (hj : j < (thrList χ).length) (hij : i < j) :
    (thrList χ)[i] < (thrList χ)[j] :=
  List.pairwise_iff_getElem.mp (thrList_sorted χ) i j hi hj hij

/-- Start vertex of the `j`-th open gap (`0 ≤ j ≤ N`, where `N = |U_thr|`). -/
noncomputable def gapStart {m : ℕ} (χ : EdgeColoring m) (j : ℕ) : ℕ :=
  if j = 0 then 0 else (thrList χ).getD (j - 1) 0 + 1

/-- End vertex (exclusive) of the `j`-th open gap (`0 ≤ j ≤ N`). -/
noncomputable def gapEnd {m : ℕ} (χ : EdgeColoring m) (j : ℕ) : ℕ :=
  if j < (thrList χ).length then (thrList χ).getD j 0 else m

/-- Length of the `j`-th open gap. -/
noncomputable def gapLen {m : ℕ} (χ : EdgeColoring m) (j : ℕ) : ℕ :=
  gapEnd χ j - gapStart χ j

private lemma list_getD_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

lemma gapStart_le_gapEnd {m : ℕ} (χ : EdgeColoring m) {j : ℕ}
    (hj : j ≤ (thrList χ).length) :
    gapStart χ j ≤ gapEnd χ j ∧ gapEnd χ j ≤ m := by
  simp only [gapStart, gapEnd]
  by_cases hj0 : j = 0
  · subst hj0
    by_cases hlt : 0 < (thrList χ).length
    · simp only [↓reduceIte, hlt, list_getD_eq hlt]
      exact ⟨Nat.zero_le _, le_of_lt (thrList_get_lt_m χ hlt)⟩
    · simp [hlt]
  · simp only [hj0, ↓reduceIte]
    have hj1 : j - 1 < (thrList χ).length := by omega
    rw [list_getD_eq hj1]
    by_cases hlt : j < (thrList χ).length
    · simp only [hlt, ↓reduceIte, list_getD_eq hlt]
      have hstr := thrList_get_strictMono χ hj1 hlt (by omega)
      have hm := thrList_get_lt_m χ hlt
      omega
    · simp only [hlt, ↓reduceIte]
      have hm := thrList_get_lt_m χ hj1
      omega

lemma gap_disjoint_U {m : ℕ} (χ : EdgeColoring m) {j : ℕ}
    (hj : j ≤ (thrList χ).length) :
    Disjoint (Finset.Ico (gapStart χ j) (gapEnd χ j)) (U_thr χ) := by
  rw [Finset.disjoint_left]
  intro x hx hxU
  rw [Finset.mem_Ico] at hx
  have hxL : x ∈ thrList χ := (Finset.mem_sort (· ≤ ·)).mpr hxU
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxL
  by_cases hkj : k < j
  · have hj0 : j ≠ 0 := by omega
    have hj1 : j - 1 < (thrList χ).length := by omega
    have hgs : gapStart χ j = (thrList χ)[j - 1] + 1 := by
      simp only [gapStart, hj0, ↓reduceIte, list_getD_eq hj1]
    rw [hgs] at hx
    rcases eq_or_lt_of_le (show k ≤ j - 1 by omega) with rfl | hlt
    · omega
    · have := thrList_get_strictMono χ hk hj1 hlt
      omega
  · have hlt_j : j < (thrList χ).length := by omega
    have hge : gapEnd χ j = (thrList χ)[j] := by
      simp [gapEnd, hlt_j, list_getD_eq hlt_j]
    rw [hge] at hx
    rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | hlt
    · omega
    · have := thrList_get_strictMono χ hlt_j hk hlt
      omega

lemma gapLen_le_one {m : ℕ} (χ : EdgeColoring m) {j : ℕ}
    (hj : j ≤ (thrList χ).length) : gapLen χ j ≤ 1 := by
  have ⟨hle, hm⟩ := gapStart_le_gapEnd χ hj
  exact length_le_one_of_disjoint_U χ hle hm (gap_disjoint_U χ hj)

/-- Telescoping sum of gaps over a prefix `[0, k]`: `∑_{j=0}^{k} gapLen j + k = gapEnd k`. -/
lemma sum_gapLen_prefix {m : ℕ} (χ : EdgeColoring m) {k : ℕ} (hk : k ≤ (thrList χ).length) :
    (∑ j ∈ Finset.range (k + 1), gapLen χ j) + k = gapEnd χ k := by
  induction k with
  | zero =>
    simp [gapLen, gapStart]
  | succ k ih =>
    have hih := ih (by omega)
    rw [Finset.sum_range_succ]
    have hgs : gapStart χ (k + 1) = gapEnd χ k + 1 := by
      have hklt : k < (thrList χ).length := by omega
      simp [gapStart, gapEnd, hklt]
    have ⟨hle, _⟩ := gapStart_le_gapEnd χ hk
    have hstep : gapLen χ (k + 1) = gapEnd χ (k + 1) - gapStart χ (k + 1) := rfl
    omega

/-- Telescoping sum of gaps over any subrange `[a, b]`. -/
lemma sum_gapLen_Icc {m : ℕ} (χ : EdgeColoring m) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ (thrList χ).length) :
    (∑ j ∈ Finset.Icc a b, gapLen χ j) + (b - a) = gapEnd χ b - gapStart χ a := by
  have h1 := sum_gapLen_prefix χ hb
  by_cases ha : a = 0
  · subst ha
    have hIcc : Finset.Icc 0 b = Finset.range (b + 1) := by
      ext x; simp [Finset.mem_Icc, Finset.mem_range]
    rw [hIcc]
    simp only [gapStart, ↓reduceIte, Nat.sub_zero] at h1 ⊢
    exact h1
  · have h2 := sum_gapLen_prefix χ (show a - 1 ≤ (thrList χ).length by omega)
    have hsplit : Finset.range (b + 1) = Finset.range a ∪ Finset.Icc a b := by
      ext x; simp [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range a) (Finset.Icc a b) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
    rw [hsplit, Finset.sum_union hdisj] at h1
    have ha_eq : a - 1 + 1 = a := by omega
    rw [ha_eq] at h2
    have hgs : gapStart χ a = gapEnd χ (a - 1) + 1 := by
      have halt : a - 1 < (thrList χ).length := by omega
      simp [gapStart, gapEnd, ha, halt]
    have ⟨hle_a, _⟩ := gapStart_le_gapEnd χ (show a ≤ (thrList χ).length by omega)
    have hge_ab : gapStart χ a ≤ gapEnd χ b := by
      omega
    omega

/-- Set of empty gaps (`gapLen j = 0`) among the `|U_thr| + 1` gaps. -/
noncomputable def emptyGaps {m : ℕ} (χ : EdgeColoring m) : Finset ℕ :=
  (Finset.range ((thrList χ).length + 1)).filter (fun j => gapLen χ j = 0)

/-- Lemma 3(ii): Exact gap identity `Δ₀ = 2c + E - 1`. -/
theorem delta0_eq_gap_identity {m : ℕ} (χ : EdgeColoring m) :
    Delta0 χ = 2 * ((C_thr χ).card : ℤ) + ((emptyGaps χ).card : ℤ) - 1 := by
  set N := (thrList χ).length
  have hsum := sum_gapLen_prefix χ (le_refl N)
  have hgeN : gapEnd χ N = m := by simp [gapEnd, N]
  rw [hgeN] at hsum
  -- Sum of gapLen over range (N+1) plus emptyGaps.card equals N + 1
  have hones : (∑ j ∈ Finset.range (N + 1), gapLen χ j) + (emptyGaps χ).card = N + 1 := by
    have hpart : ∀ j ∈ Finset.range (N + 1),
        gapLen χ j + (if gapLen χ j = 0 then 1 else 0) = 1 := by
      intro j hj
      have hle := gapLen_le_one χ (show j ≤ N by have := Finset.mem_range.mp hj; omega)
      split_ifs <;> omega
    have htot := Finset.sum_congr rfl hpart
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at htot
    have hfilt : ∑ j ∈ Finset.range (N + 1), (if gapLen χ j = 0 then 1 else 0) =
        (emptyGaps χ).card := by
      rw [Finset.sum_boole, Nat.cast_id]
      rfl
    rw [hfilt] at htot
    exact htot
  have hU := U_thr_card_add_C χ
  have hN : N = (U_thr χ).card := thrList_length χ
  rw [Delta0_eq]
  omega

/-! ### Pure Thresholds, Transitions, and `W_bad` -/

/-- `x` is a pure Red threshold (`x ∈ A \ B_thr`). -/
def isPureRed {m : ℕ} (χ : EdgeColoring m) (x : ℕ) : Prop :=
  x ∈ A_thr χ ∧ x ∉ B_thr χ

/-- `x` is a pure Blue threshold (`x ∈ B_thr \ A`). -/
def isPureBlue {m : ℕ} (χ : EdgeColoring m) (x : ℕ) : Prop :=
  x ∈ B_thr χ ∧ x ∉ A_thr χ

/-- `x` and `y` are pure thresholds of the same color. -/
def samePure {m : ℕ} (χ : EdgeColoring m) (x y : ℕ) : Prop :=
  (isPureRed χ x ∧ isPureRed χ y) ∨ (isPureBlue χ x ∧ isPureBlue χ y)

/-- `x` and `y` are pure thresholds of opposite colors. -/
def oppositePure {m : ℕ} (χ : EdgeColoring m) (x y : ℕ) : Prop :=
  (isPureRed χ x ∧ isPureBlue χ y) ∨ (isPureBlue χ x ∧ isPureRed χ y)

/-- Transition indices `i ∈ [1, N)` where `L[i-1]` and `L[i]` are pure thresholds
    of opposite colors (equivalently, `min(R_{ℓ, j+1})` across all segments `Z_ℓ`). -/
noncomputable def transIdx {m : ℕ} (χ : EdgeColoring m) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 (thrList χ).length).filter
    (fun i => oppositePure χ ((thrList χ).getD (i - 1) 0) ((thrList χ).getD i 0))

/-- The set `W_bad` of shared thresholds `C` plus color-switch vertices. -/
noncomputable def W_bad {m : ℕ} (χ : EdgeColoring m) : Finset ℕ :=
  C_thr χ ∪ (transIdx χ).image (fun i => (thrList χ).getD i 0)

/-- Lemma 3(iv): Any interval `Ico a b ⊆ [0, m)` disjoint from `W_bad` avoids `A` or `B_thr`. -/
theorem interval_disjoint_W_bad {m : ℕ} (χ : EdgeColoring m) {a b : ℕ}
    (hbm : b ≤ m) (hdisj : Disjoint (Finset.Ico a b) (W_bad χ)) :
    Disjoint (Finset.Ico a b) (A_thr χ) ∨ Disjoint (Finset.Ico a b) (B_thr χ) := by
  classical
  by_contra hnot
  push_neg at hnot
  obtain ⟨hnotA, hnotB⟩ := hnot
  rw [Finset.not_disjoint_iff] at hnotA hnotB
  obtain ⟨x, hxI, hxA⟩ := hnotA
  obtain ⟨y, hyI, hyB⟩ := hnotB
  have hdisjC : Disjoint (Finset.Ico a b) (C_thr χ) :=
    Disjoint.mono_right Finset.subset_union_left hdisj
  have hnotC : ∀ z ∈ Finset.Ico a b, z ∉ C_thr χ := fun z hz =>
    Finset.disjoint_left.mp hdisjC hz
  have hxPure : isPureRed χ x := ⟨hxA, fun hxB => hnotC x hxI (Finset.mem_inter.mpr ⟨hxA, hxB⟩)⟩
  have hyPure : isPureBlue χ y := ⟨hyB, fun hyA => hnotC y hyI (Finset.mem_inter.mpr ⟨hyA, hyB⟩)⟩
  have hxU : x ∈ thrList χ := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ hxA)
  have hyU : y ∈ thrList χ := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right _ hyB)
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hxU
  obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hyU
  have hne_idx : ix ≠ iy := fun h => by
    subst h; exact hxPure.2 hyPure.1
  -- Helper: any index between min(ix,iy) and max(ix,iy) lies in Ico a b
  have hbetween : ∀ k (hk : k < (thrList χ).length),
      min ix iy ≤ k → k ≤ max ix iy → (thrList χ)[k] ∈ Finset.Ico a b := by
    intro k hk hlo hhi
    have hx_bounds := Finset.mem_Ico.mp hxI
    have hy_bounds := Finset.mem_Ico.mp hyI
    have hleft : min (thrList χ)[ix] (thrList χ)[iy] ≤ (thrList χ)[k] := by
      rcases le_or_gt ix iy with hle | hgt
      · rw [min_eq_left hle] at hlo
        have h1 : (thrList χ)[ix] ≤ (thrList χ)[k] := by
          rcases eq_or_lt_of_le hlo with rfl | hlt
          · exact le_refl _
          · exact le_of_lt (thrList_get_strictMono χ hix hk hlt)
        exact le_trans (min_le_left _ _) h1
      · rw [min_eq_right (le_of_lt hgt)] at hlo
        have h1 : (thrList χ)[iy] ≤ (thrList χ)[k] := by
          rcases eq_or_lt_of_le hlo with rfl | hlt
          · exact le_refl _
          · exact le_of_lt (thrList_get_strictMono χ hiy hk hlt)
        exact le_trans (min_le_right _ _) h1
    have hright : (thrList χ)[k] ≤ max (thrList χ)[ix] (thrList χ)[iy] := by
      rcases le_or_gt ix iy with hle | hgt
      · rw [max_eq_right hle] at hhi
        have h1 : (thrList χ)[k] ≤ (thrList χ)[iy] := by
          rcases eq_or_lt_of_le hhi with rfl | hlt
          · exact le_refl _
          · exact le_of_lt (thrList_get_strictMono χ hk hiy hlt)
        exact le_trans h1 (le_max_right _ _)
      · rw [max_eq_left (le_of_lt hgt)] at hhi
        have h1 : (thrList χ)[k] ≤ (thrList χ)[ix] := by
          rcases eq_or_lt_of_le hhi with rfl | hlt
          · exact le_refl _
          · exact le_of_lt (thrList_get_strictMono χ hk hix hlt)
        exact le_trans h1 (le_max_left _ _)
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  -- Find an adjacent switch between min(ix, iy) and max(ix, iy)
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · -- ix < iy: take largest k in [ix, iy) that is pure Red
    set S := (Finset.Ico ix iy).filter (fun k => isPureRed χ ((thrList χ).getD k 0))
    have hS_ne : S.Nonempty := ⟨ix, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl _, hlt⟩, by
      rwa [list_getD_eq hix]⟩⟩
    set k := S.max' hS_ne
    have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    have hk_range := Finset.mem_Ico.mp hk_mem.1
    have hk1_lt : k + 1 < (thrList χ).length := by omega
    have hk1_I : (thrList χ)[k + 1] ∈ Finset.Ico a b :=
      hbetween (k + 1) hk1_lt (by omega) (by omega)
    have hk1_notRed : ¬ isPureRed χ (thrList χ)[k + 1] := by
      by_cases hk1_eq : k + 1 = iy
      · have heq : (thrList χ)[k + 1] = (thrList χ)[iy] := by congr 1
        rw [heq]; intro h; exact h.2 hyPure.1
      · intro hred
        have hmemS : k + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by rwa [list_getD_eq hk1_lt]⟩
        have hle := Finset.le_max' S (k + 1) hmemS
        omega
    have hk1_Blue : isPureBlue χ (thrList χ)[k + 1] := by
      have hU := thrList_get_mem χ hk1_lt
      have hnotC1 := hnotC _ hk1_I
      rw [U_thr, Finset.mem_union] at hU
      rcases hU with hA | hB
      · exfalso
        apply hk1_notRed
        exact ⟨hA, fun hB => hnotC1 (Finset.mem_inter.mpr ⟨hA, hB⟩)⟩
      · exact ⟨hB, fun hA => hnotC1 (Finset.mem_inter.mpr ⟨hA, hB⟩)⟩
    have htrans : k + 1 ∈ transIdx χ := by
      simp only [transIdx, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, hk1_lt⟩, Or.inl ⟨?_, ?_⟩⟩
      · simpa using hk_mem.2
      · rwa [list_getD_eq hk1_lt]
    have hW : (thrList χ)[k + 1] ∈ W_bad χ := by
      apply Finset.mem_union_right
      rw [Finset.mem_image]
      exact ⟨k + 1, htrans, list_getD_eq hk1_lt⟩
    exact Finset.disjoint_left.mp hdisj hk1_I hW
  · -- iy < ix: take largest k in [iy, ix) that is pure Blue
    set S := (Finset.Ico iy ix).filter (fun k => isPureBlue χ ((thrList χ).getD k 0))
    have hS_ne : S.Nonempty := ⟨iy, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl _, hgt⟩, by
      rwa [list_getD_eq hiy]⟩⟩
    set k := S.max' hS_ne
    have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    have hk_range := Finset.mem_Ico.mp hk_mem.1
    have hk1_lt : k + 1 < (thrList χ).length := by omega
    have hk1_I : (thrList χ)[k + 1] ∈ Finset.Ico a b :=
      hbetween (k + 1) hk1_lt (by omega) (by omega)
    have hk1_notBlue : ¬ isPureBlue χ (thrList χ)[k + 1] := by
      by_cases hk1_eq : k + 1 = ix
      · have heq : (thrList χ)[k + 1] = (thrList χ)[ix] := by congr 1
        rw [heq]; intro h; exact hxPure.2 h.1
      · intro hblue
        have hmemS : k + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by rwa [list_getD_eq hk1_lt]⟩
        have hle := Finset.le_max' S (k + 1) hmemS
        omega
    have hk1_Red : isPureRed χ (thrList χ)[k + 1] := by
      have hU := thrList_get_mem χ hk1_lt
      have hnotC1 := hnotC _ hk1_I
      rw [U_thr, Finset.mem_union] at hU
      rcases hU with hA | hB
      · exact ⟨hA, fun hB => hnotC1 (Finset.mem_inter.mpr ⟨hA, hB⟩)⟩
      · exfalso
        apply hk1_notBlue
        exact ⟨hB, fun hA => hnotC1 (Finset.mem_inter.mpr ⟨hA, hB⟩)⟩
    have htrans : k + 1 ∈ transIdx χ := by
      simp only [transIdx, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, hk1_lt⟩, Or.inr ⟨?_, ?_⟩⟩
      · simpa using hk_mem.2
      · rwa [list_getD_eq hk1_lt]
    have hW : (thrList χ)[k + 1] ∈ W_bad χ := by
      apply Finset.mem_union_right
      rw [Finset.mem_image]
      exact ⟨k + 1, htrans, list_getD_eq hk1_lt⟩
    exact Finset.disjoint_left.mp hdisj hk1_I hW

/-- For each transition index `i`, the left monochromatic run starts at `runLo χ i`
    and the right monochromatic run ends at `runHi χ i`. -/
private noncomputable def runLoSet {m : ℕ} (χ : EdgeColoring m) (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range i).filter
    (fun l => ∀ t, l ≤ t → t < i → samePure χ ((thrList χ).getD t 0) ((thrList χ).getD (i - 1) 0))

private noncomputable def runHiSet {m : ℕ} (χ : EdgeColoring m) (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico i (thrList χ).length).filter
    (fun r => ∀ t, i ≤ t → t ≤ r → samePure χ ((thrList χ).getD t 0) ((thrList χ).getD i 0))

private noncomputable def runLo {m : ℕ} (χ : EdgeColoring m) (i : ℕ) : ℕ :=
  if h : (runLoSet χ i).Nonempty then (runLoSet χ i).min' h else i - 1

private noncomputable def runHi {m : ℕ} (χ : EdgeColoring m) (i : ℕ) : ℕ :=
  if h : (runHiSet χ i).Nonempty then (runHiSet χ i).max' h else i

private lemma runLo_spec {m : ℕ} (χ : EdgeColoring m) {i : ℕ} (hi : i ∈ transIdx χ) :
    runLo χ i ≤ i - 1 ∧
    (∀ t, runLo χ i ≤ t → t < i → samePure χ ((thrList χ).getD t 0) ((thrList χ).getD (i - 1) 0)) ∧
    (∀ l, l < i → (∀ t, l ≤ t → t < i → samePure χ ((thrList χ).getD t 0) ((thrList χ).getD (i - 1) 0)) →
      runLo χ i ≤ l) := by
  have hi_mem : i ∈ Finset.Ico 1 (thrList χ).length ∧
      oppositePure χ ((thrList χ).getD (i - 1) 0) ((thrList χ).getD i 0) := by
    simpa [transIdx] using hi
  have hi_range := Finset.mem_Ico.mp hi_mem.1
  have hself : samePure χ ((thrList χ).getD (i - 1) 0) ((thrList χ).getD (i - 1) 0) := by
    rcases hi_mem.2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl ⟨h1, h1⟩
    · exact Or.inr ⟨h1, h1⟩
  have hS_ne : (runLoSet χ i).Nonempty := by
    refine ⟨i - 1, ?_⟩
    simp only [runLoSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, fun t h1 h2 => by
      have ht : t = i - 1 := by omega
      subst ht; exact hself⟩
  have hdef : runLo χ i = (runLoSet χ i).min' hS_ne := by simp [runLo, hS_ne]
  rw [hdef]
  have hmin : (runLoSet χ i).min' hS_ne < i ∧
      ∀ t, (runLoSet χ i).min' hS_ne ≤ t → t < i →
        samePure χ ((thrList χ).getD t 0) ((thrList χ).getD (i - 1) 0) := by
    have hm := Finset.min'_mem (runLoSet χ i) hS_ne
    simpa [runLoSet] using hm
  refine ⟨by omega, hmin.2, fun l hl hprop => ?_⟩
  apply Finset.min'_le
  simpa [runLoSet] using ⟨hl, hprop⟩

private lemma runHi_spec {m : ℕ} (χ : EdgeColoring m) {i : ℕ} (hi : i ∈ transIdx χ) :
    i ≤ runHi χ i ∧ runHi χ i < (thrList χ).length ∧
    (∀ t, i ≤ t → t ≤ runHi χ i → samePure χ ((thrList χ).getD t 0) ((thrList χ).getD i 0)) := by
  have hi_mem : i ∈ Finset.Ico 1 (thrList χ).length ∧
      oppositePure χ ((thrList χ).getD (i - 1) 0) ((thrList χ).getD i 0) := by
    simpa [transIdx] using hi
  have hi_range := Finset.mem_Ico.mp hi_mem.1
  have hself : samePure χ ((thrList χ).getD i 0) ((thrList χ).getD i 0) := by
    rcases hi_mem.2 with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inr ⟨h2, h2⟩
    · exact Or.inl ⟨h2, h2⟩
  have hS_ne : (runHiSet χ i).Nonempty := by
    refine ⟨i, ?_⟩
    simp only [runHiSet, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨le_refl _, hi_range.2⟩, fun t h1 h2 => by
      have ht : t = i := by omega
      subst ht; exact hself⟩
  have hdef : runHi χ i = (runHiSet χ i).max' hS_ne := by simp [runHi, hS_ne]
  rw [hdef]
  have hmax : (i ≤ (runHiSet χ i).max' hS_ne ∧ (runHiSet χ i).max' hS_ne < (thrList χ).length) ∧
      ∀ t, i ≤ t → t ≤ (runHiSet χ i).max' hS_ne →
        samePure χ ((thrList χ).getD t 0) ((thrList χ).getD i 0) := by
    have hm := Finset.max'_mem (runHiSet χ i) hS_ne
    simpa [runHiSet] using hm
  exact ⟨hmax.1.1, hmax.1.2, hmax.2⟩

/-- Helper: every element of `U_thr` inside `[gapStart a, gapEnd b)` corresponds to
    an index `t ∈ [a, b)`. -/
private lemma mem_Ico_gap_inter_U_iff {m : ℕ} (χ : EdgeColoring m) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ (thrList χ).length) (x : ℕ) :
    x ∈ Finset.Ico (gapStart χ a) (gapEnd χ b) ∩ U_thr χ ↔
      ∃ t, a ≤ t ∧ t < b ∧ (thrList χ).getD t 0 = x := by
  rw [Finset.mem_inter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hxU⟩
    have hxL : x ∈ thrList χ := (Finset.mem_sort (· ≤ ·)).mpr hxU
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hxL
    refine ⟨t, ?_, ?_, list_getD_eq ht⟩
    · by_contra hlt
      push Not at hlt
      have ha0 : a ≠ 0 := by omega
      have ha1 : a - 1 < (thrList χ).length := by omega
      have hgs : gapStart χ a = (thrList χ)[a - 1] + 1 := by
        simp only [gapStart, ha0, ↓reduceIte, list_getD_eq ha1]
      rw [hgs] at hlo
      rcases eq_or_lt_of_le (show t ≤ a - 1 by omega) with rfl | hlt'
      · omega
      · have := thrList_get_strictMono χ ht ha1 hlt'; omega
    · by_contra hge
      push Not at hge
      by_cases hblt : b < (thrList χ).length
      · have hge_end : gapEnd χ b = (thrList χ)[b] := by
          simp [gapEnd, hblt, list_getD_eq hblt]
        rw [hge_end] at hhi
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · omega
        · have := thrList_get_strictMono χ hblt ht hlt'; omega
      · omega
  · rintro ⟨t, hat, htb, rfl⟩
    have ht : t < (thrList χ).length := by omega
    rw [list_getD_eq ht]
    refine ⟨⟨?_, ?_⟩, thrList_get_mem χ ht⟩
    · by_cases ha0 : a = 0
      · subst ha0; simp [gapStart]
      · have ha1 : a - 1 < (thrList χ).length := by omega
        have hgs : gapStart χ a = (thrList χ)[a - 1] + 1 := by
          simp only [gapStart, ha0, ↓reduceIte, list_getD_eq ha1]
        rw [hgs]
        have := thrList_get_strictMono χ ha1 ht (by omega)
        omega
    · by_cases hblt : b < (thrList χ).length
      · have hge_end : gapEnd χ b = (thrList χ)[b] := by
          simp [gapEnd, hblt, list_getD_eq hblt]
        rw [hge_end]
        exact thrList_get_strictMono χ ht hblt htb
      · have hge_end : gapEnd χ b = m := by simp [gapEnd, hblt]
        rw [hge_end]
        exact thrList_get_lt_m χ ht

/-- Each adjacent pair of monochromatic runs around `i ∈ transIdx χ` contains
    at least one empty gap in `[runLo χ i, runHi χ i + 1]`. -/
private lemma exists_emptyGap_near_trans {m : ℕ} (χ : EdgeColoring m) {i : ℕ}
    (hi : i ∈ transIdx χ) :
    ∃ j ∈ emptyGaps χ, runLo χ i ≤ j ∧ j ≤ runHi χ i + 1 := by
  classical
  have hi_mem : i ∈ Finset.Ico 1 (thrList χ).length ∧
      oppositePure χ ((thrList χ).getD (i - 1) 0) ((thrList χ).getD i 0) := by
    simpa [transIdx] using hi
  have hi_range := Finset.mem_Ico.mp hi_mem.1
  obtain ⟨hlo_le, hlo_same, _⟩ := runLo_spec χ hi
  obtain ⟨hi_le, hhi_lt, hhi_same⟩ := runHi_spec χ hi
  set l := runLo χ i
  set r := runHi χ i
  set p := i - l
  set q := r + 1 - i
  have hp : 1 ≤ p := by omega
  have hq : 1 ≤ q := by omega
  -- Helper proving the claim assuming L[i-1] is pure Red and L[i] is pure Blue
  have hcore : ∀ (χ' : EdgeColoring m),
      thrList χ' = thrList χ →
      (∀ t, l ≤ t → t < i → isPureRed χ' ((thrList χ').getD t 0)) →
      (∀ t, i ≤ t → t ≤ r → isPureBlue χ' ((thrList χ').getD t 0)) →
      ∃ j ∈ emptyGaps χ', l ≤ j ∧ j ≤ r + 1 := by
    intro χ' hL_eq hRed hBlue
    have hi_lt' : i < (thrList χ').length := by rw [hL_eq]; exact hi_range.2
    have hr1_le' : r + 1 ≤ (thrList χ').length := by rw [hL_eq]; omega
    set a := gapStart χ' l
    set mid := gapEnd χ' i
    set b := gapEnd χ' (r + 1)
    have hmid_eq : mid = (thrList χ').getD i 0 := by simp [mid, gapEnd, hi_lt']
    have ha_le_mid : a ≤ mid := by
      have h1 := (mem_Ico_gap_inter_U_iff χ' (show l ≤ i by omega) (by omega) ((thrList χ').getD l 0)).mpr
        ⟨l, le_refl _, by omega, rfl⟩
      have := Finset.mem_Ico.mp (Finset.mem_inter.mp h1).1
      omega
    have hmid_le_b : mid ≤ b := by
      have h1 := (mem_Ico_gap_inter_U_iff χ' (show i ≤ r + 1 by omega) hr1_le' ((thrList χ').getD i 0)).mpr
        ⟨i, le_refl _, by omega, rfl⟩
      have := Finset.mem_Ico.mp (Finset.mem_inter.mp h1).1
      rw [hmid_eq]; omega
    have hb_le_m : b ≤ m := (gapStart_le_gapEnd χ' hr1_le').2
    -- U = [a, mid) avoids B_thr; V = [mid, b) avoids A_thr
    have hU_disj : Disjoint (Finset.Ico a mid) (B_thr χ') := by
      rw [Finset.disjoint_left]
      intro x hx hxB
      have hxU : x ∈ Finset.Ico a mid ∩ U_thr χ' :=
        Finset.mem_inter.mpr ⟨hx, Finset.mem_union_right _ hxB⟩
      obtain ⟨t, hlt, hti, rfl⟩ := (mem_Ico_gap_inter_U_iff χ' (show l ≤ i by omega) (by omega) x).mp hxU
      exact (hRed t hlt hti).2 hxB
    have hV_disj : Disjoint (Finset.Ico mid b) (A_thr χ') := by
      rw [Finset.disjoint_left]
      intro x hx hxA
      have hgs_i : gapStart χ' i ≤ mid := (gapStart_le_gapEnd χ' (by omega)).1
      have hx_in : x ∈ Finset.Ico (gapStart χ' i) b ∩ U_thr χ' := by
        rw [Finset.mem_inter, Finset.mem_Ico]
        have := Finset.mem_Ico.mp hx
        exact ⟨⟨by omega, this.2⟩, Finset.mem_union_left _ hxA⟩
      obtain ⟨t, hit, htr, rfl⟩ := (mem_Ico_gap_inter_U_iff χ' (show i ≤ r + 1 by omega) hr1_le' x).mp hx_in
      exact (hBlue t hit (by omega)).2 hxA
    have hmuB_U : mu χ' .blue (Finset.Ico a mid) = 0 :=
      mu_blue_eq_zero_of_disjoint_B χ' ha_le_mid (by omega) hU_disj
    have hmuR_V : mu χ' .red (Finset.Ico mid b) = 0 :=
      mu_red_eq_zero_of_disjoint_A χ' hmid_le_b hb_le_m hV_disj
    -- Count A_thr and B_thr in U ∪ V = Ico a b
    have hcard_A : (Finset.Ico a b ∩ A_thr χ').card ≤ p := by
      have hsub : Finset.Ico a b ∩ A_thr χ' ⊆ (Finset.Ico l i).image (fun t => (thrList χ').getD t 0) := by
        intro x hx
        have hxU : x ∈ Finset.Ico a b ∩ U_thr χ' :=
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_union_left _ (Finset.mem_inter.mp hx).2⟩
        obtain ⟨t, hlt, htr, rfl⟩ := (mem_Ico_gap_inter_U_iff χ' (show l ≤ r + 1 by omega) hr1_le' x).mp hxU
        have hti : t < i := by
          by_contra hge; push_neg at hge
          exact (hBlue t hge (by omega)).2 (Finset.mem_inter.mp hx).2
        exact Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨hlt, hti⟩, rfl⟩
      calc (Finset.Ico a b ∩ A_thr χ').card
          ≤ ((Finset.Ico l i).image (fun t => (thrList χ').getD t 0)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Ico l i).card := Finset.card_image_le
        _ = p := by rw [Nat.card_Ico]
    have hcard_B : (Finset.Ico a b ∩ B_thr χ').card ≤ q := by
      have hsub : Finset.Ico a b ∩ B_thr χ' ⊆ (Finset.Ico i (r + 1)).image (fun t => (thrList χ').getD t 0) := by
        intro x hx
        have hxU : x ∈ Finset.Ico a b ∩ U_thr χ' :=
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, Finset.mem_union_right _ (Finset.mem_inter.mp hx).2⟩
        obtain ⟨t, hlt, htr, rfl⟩ := (mem_Ico_gap_inter_U_iff χ' (show l ≤ r + 1 by omega) hr1_le' x).mp hxU
        have hit : i ≤ t := by
          by_contra hlt'; push_neg at hlt'
          exact (hRed t hlt hlt').2 (Finset.mem_inter.mp hx).2
        exact Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨hit, htr⟩, rfl⟩
      calc (Finset.Ico a b ∩ B_thr χ').card
          ≤ ((Finset.Ico i (r + 1)).image (fun t => (thrList χ').getD t 0)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Ico i (r + 1)).card := Finset.card_image_le
        _ = q := by rw [Nat.card_Ico]
    have hmuR_UV : mu χ' .red (Finset.Ico a b) ≤ p := by
      have h1 := mu_le_R_int χ' (show a ≤ b by omega)
      rw [R_int_eq_card_inter_A χ' (by omega) hb_le_m] at h1
      omega
    have hmuB_UV : mu χ' .blue (Finset.Ico a b) ≤ q := by
      have h1 := mu_le_B_int χ' (show a ≤ b by omega)
      rw [B_int_eq_card_inter_B χ' (by omega) hb_le_m] at h1
      omega
    -- Apply Lemma 2 (superCrossing_bound) to U = [a, mid), V = [mid, b)
    have hsc := superCrossing_bound χ' a (mid - a) (b - mid)
    dsimp only at hsc
    have h1 : a + (mid - a) + (b - mid) = b := by omega
    have h2 : a + (mid - a) = mid := by omega
    rw [h1, h2, hmuB_U, hmuR_V, add_zero, add_zero] at hsc
    have hlen_bound : b - a ≤ 2 * (p + q) := by omega
    -- Compare with gap sum on [l, r + 1]
    have hgap_sum := sum_gapLen_Icc χ' (show l ≤ r + 1 by omega) hr1_le'
    -- hgap_sum : ∑ j ∈ Icc l (r+1), gapLen χ' j + (r + 1 - l) = b - a
    -- Notice r + 1 - l = p + q, so ∑ gapLen ≤ p + q < p + q + 1 = |Icc l (r+1)|
    by_contra hno_empty
    push Not at hno_empty
    have hge1 : ∀ j ∈ Finset.Icc l (r + 1), 1 ≤ gapLen χ' j := by
      intro j hj
      have hj_bounds := Finset.mem_Icc.mp hj
      have hj_not : j ∉ emptyGaps χ' := fun hem => by
        have := hno_empty j hem hj_bounds.1; omega
      simp only [emptyGaps, Finset.mem_filter, Finset.mem_range] at hj_not
      push Not at hj_not
      have := hj_not (by omega)
      omega
    have hsum_ge : (Finset.Icc l (r + 1)).card ≤ ∑ j ∈ Finset.Icc l (r + 1), gapLen χ' j := by
      calc (Finset.Icc l (r + 1)).card = ∑ _j ∈ Finset.Icc l (r + 1), 1 := by simp
        _ ≤ ∑ j ∈ Finset.Icc l (r + 1), gapLen χ' j := Finset.sum_le_sum hge1
    rw [Nat.card_Icc] at hsum_ge
    omega
  -- Dispatch the two color orientations via swap
  rcases hi_mem.2 with ⟨hRed0, hBlue0⟩ | ⟨hBlue0, hRed0⟩
  · refine hcore χ rfl ?_ ?_
    · intro t hlt hti
      rcases hlo_same t hlt hti with ⟨htR, _⟩ | ⟨_, hB⟩
      · exact htR
      · exfalso; exact hRed0.2 hB.1
    · intro t hit htr
      rcases hhi_same t hit htr with ⟨_, hR⟩ | ⟨htB, _⟩
      · exfalso; exact hBlue0.2 hR.1
      · exact htB
  · have hL_swap : thrList χ.swap = thrList χ := by simp [thrList, U_thr_swap]
    have hEG_swap : emptyGaps χ.swap = emptyGaps χ := by
      ext j
      simp [emptyGaps, gapLen, gapStart, gapEnd, hL_swap]
    rw [← hEG_swap]
    refine hcore χ.swap hL_swap ?_ ?_
    · intro t hlt hti
      rw [hL_swap]
      have hB : isPureBlue χ ((thrList χ).getD t 0) := by
        rcases hlo_same t hlt hti with ⟨_, hR⟩ | ⟨htB, _⟩
        · exfalso; exact hBlue0.2 hR.1
        · exact htB
      exact ⟨by rw [A_thr_swap]; exact hB.1, by rw [B_thr_swap]; exact hB.2⟩
    · intro t hit htr
      rw [hL_swap]
      have hR : isPureRed χ ((thrList χ).getD t 0) := by
        rcases hhi_same t hit htr with ⟨htR, _⟩ | ⟨_, hB⟩
        · exact htR
        · exfalso; exact hRed0.2 hB.1
      exact ⟨by rw [B_thr_swap]; exact hR.1, by rw [A_thr_swap]; exact hR.2⟩

/-- Key bound in Lemma 3(iii): `|transIdx| ≤ 3 * E`. -/
theorem transIdx_card_le_three_emptyGaps {m : ℕ} (χ : EdgeColoring m) :
    (transIdx χ).card ≤ 3 * (emptyGaps χ).card := by
  classical
  -- Choose for each i ∈ transIdx an empty gap f(i) ∈ [runLo i, runHi i + 1]
  have hex : ∀ i, i ∈ transIdx χ → ∃ j ∈ emptyGaps χ, runLo χ i ≤ j ∧ j ≤ runHi χ i + 1 :=
    fun i hi => exists_emptyGap_near_trans χ hi
  let f : ℕ → ℕ := fun i =>
    if h : i ∈ transIdx χ then Classical.choose (hex i h) else 0
  have hf_spec : ∀ i (h : i ∈ transIdx χ),
      f i ∈ emptyGaps χ ∧ runLo χ i ≤ f i ∧ f i ≤ runHi χ i + 1 := by
    intro i h
    simp only [f, h, ↓reduceDIte]
    exact Classical.choose_spec (hex i h)
  -- Each fiber over j ∈ emptyGaps has cardinality ≤ 3
  have hfiber : ∀ j ∈ emptyGaps χ, ((transIdx χ).filter (fun i => f i = j)).card ≤ 3 := by
    intro j _
    set F := (transIdx χ).filter (fun i => f i = j)
    by_contra hgt
    push_neg at hgt
    -- Take the sorted list of F (length ≥ 4) and inspect indices 0 < 1 < 2 < 3
    set S := F.sort (· ≤ ·)
    have hS_len : 4 ≤ S.length := by rw [Finset.length_sort]; omega
    have hS_sorted : S.Pairwise (· < ·) := finset_sort_pairwise_lt F
    set i0 := S[0]'(by omega)
    set i1 := S[1]'(by omega)
    set i2 := S[2]'(by omega)
    set i3 := S[3]'(by omega)
    have h01 : i0 < i1 := List.pairwise_iff_getElem.mp hS_sorted 0 1 (by omega) (by omega) (by omega)
    have h12 : i1 < i2 := List.pairwise_iff_getElem.mp hS_sorted 1 2 (by omega) (by omega) (by omega)
    have h23 : i2 < i3 := List.pairwise_iff_getElem.mp hS_sorted 2 3 (by omega) (by omega) (by omega)
    have hm0 := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (show i0 ∈ S from List.getElem_mem (by omega)))
    have hm1 := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (show i1 ∈ S from List.getElem_mem (by omega)))
    have hm2 := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (show i2 ∈ S from List.getElem_mem (by omega)))
    have hm3 := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp (show i3 ∈ S from List.getElem_mem (by omega)))
    have hj_le : j ≤ runHi χ i0 + 1 := by
      have := (hf_spec i0 hm0.1).2.2; rw [hm0.2] at this; exact this
    have hlo_le : runLo χ i3 ≤ j := by
      have := (hf_spec i3 hm3.1).2.1; rw [hm3.2] at this; exact this
    -- Show runHi i0 ≤ i1 - 1
    have hhi0 : runHi χ i0 ≤ i1 - 1 := by
      by_contra hge; push_neg at hge
      have ⟨_, _, hsame⟩ := runHi_spec χ hm0.1
      have hs1 := hsame (i1 - 1) (by omega) (by omega)
      have hs2 := hsame i1 (by omega) (by omega)
      have hopp : oppositePure χ ((thrList χ).getD (i1 - 1) 0) ((thrList χ).getD i1 0) :=
        (by simpa [transIdx] using hm1.1 : _ ∧ _).2
      rcases hs1 with ⟨h1R, h0R⟩ | ⟨h1B, h0B⟩ <;> rcases hs2 with ⟨h2R, h0R'⟩ | ⟨h2B, h0B'⟩
      · rcases hopp with ⟨_, h⟩ | ⟨h, _⟩
        · exact h.2 h2R.1
        · exact h.2 h1R.1
      · exact h0R.2 h0B'.1
      · exact h0B.2 h0R'.1
      · rcases hopp with ⟨h, _⟩ | ⟨_, h⟩
        · exact h.2 h1B.1
        · exact h.2 h2B.1
    -- Show i2 ≤ runLo i3
    have hlo3 : i2 ≤ runLo χ i3 := by
      by_contra hlt; push_neg at hlt
      have ⟨_, hsame, _⟩ := runLo_spec χ hm3.1
      have hs1 := hsame (i2 - 1) (by omega) (by omega)
      have hs2 := hsame i2 (by omega) (by omega)
      have hopp : oppositePure χ ((thrList χ).getD (i2 - 1) 0) ((thrList χ).getD i2 0) :=
        (by simpa [transIdx] using hm2.1 : _ ∧ _).2
      rcases hs1 with ⟨h1R, h3R⟩ | ⟨h1B, h3B⟩ <;> rcases hs2 with ⟨h2R, h3R'⟩ | ⟨h2B, h3B'⟩
      · rcases hopp with ⟨_, h⟩ | ⟨h, _⟩
        · exact h.2 h2R.1
        · exact h.2 h1R.1
      · exact h3R.2 h3B'.1
      · exact h3B.2 h3R'.1
      · rcases hopp with ⟨h, _⟩ | ⟨_, h⟩
        · exact h.2 h1B.1
        · exact h.2 h2B.1
    omega
  -- Sum over fibers
  calc (transIdx χ).card
      = ∑ j ∈ emptyGaps χ, ((transIdx χ).filter (fun i => f i = j)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (fun i hi => (hf_spec i hi).1)]
    _ ≤ ∑ _j ∈ emptyGaps χ, 3 := Finset.sum_le_sum hfiber
    _ = 3 * (emptyGaps χ).card := by simp [mul_comm]

/-- Lemma 3(iii): `|W_bad| ≤ 3 Δ₀ + 3`. -/
theorem W_bad_card_le {m : ℕ} (χ : EdgeColoring m) :
    ((W_bad χ).card : ℤ) ≤ 3 * Delta0 χ + 3 := by
  have hW : (W_bad χ).card ≤ (C_thr χ).card + (transIdx χ).card := by
    calc (W_bad χ).card
        ≤ (C_thr χ).card + ((transIdx χ).image (fun i => (thrList χ).getD i 0)).card :=
          Finset.card_union_le _ _
      _ ≤ (C_thr χ).card + (transIdx χ).card := Nat.add_le_add_left Finset.card_image_le _
  have htr := transIdx_card_le_three_emptyGaps χ
  have hΔ := delta0_eq_gap_identity χ
  omega

/-- Helper: whenever both `R(m) ≥ 1` and `B(m) ≥ 1`, we have `Δ₀ ≥ 0`. -/
lemma Delta0_nonneg_of_pos {m : ℕ} (χ : EdgeColoring m)
    (hR : 1 ≤ R_pre χ m) (hB : 1 ≤ B_pre χ m) :
    0 ≤ Delta0 χ := by
  by_contra hlt
  push_neg at hlt
  have hΔ := delta0_eq_gap_identity χ
  have hC0 : (C_thr χ).card = 0 := by omega
  have hE0 : (emptyGaps χ).card = 0 := by omega
  have htr0 : (transIdx χ).card = 0 := by
    have := transIdx_card_le_three_emptyGaps χ; omega
  have hW_empty : W_bad χ = ∅ := by
    have hcard : (W_bad χ).card = 0 := by
      have h1 : (W_bad χ).card ≤ (C_thr χ).card + (transIdx χ).card := by
        calc (W_bad χ).card
            ≤ (C_thr χ).card + ((transIdx χ).image (fun i => (thrList χ).getD i 0)).card :=
              Finset.card_union_le _ _
          _ ≤ (C_thr χ).card + (transIdx χ).card := Nat.add_le_add_left Finset.card_image_le _
      omega
    exact Finset.card_eq_zero.mp hcard
  have hdisj : Disjoint (Finset.Ico 0 m) (W_bad χ) := by rw [hW_empty]; simp
  rcases interval_disjoint_W_bad χ (le_refl m) hdisj with hA0 | hB0
  · have hA_empty : A_thr χ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hxI : x ∈ Finset.Ico 0 m :=
        Finset.mem_Ico.mpr ⟨Nat.zero_le _, Finset.mem_range.mp (Finset.mem_filter.mp hx).1⟩
      exact Finset.disjoint_left.mp hA0 hxI hx
    have := A_thr_card χ
    rw [hA_empty, Finset.card_empty] at this
    omega
  · have hB_empty : B_thr χ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hxI : x ∈ Finset.Ico 0 m :=
        Finset.mem_Ico.mpr ⟨Nat.zero_le _, Finset.mem_range.mp (Finset.mem_filter.mp hx).1⟩
      exact Finset.disjoint_left.mp hB0 hxI hx
    have := B_thr_card χ
    rw [hB_empty, Finset.card_empty] at this
    omega

/-- Corollary 4 (Base Bound): For all `k, n ≥ 2` and `m ≥ 2n + 2k - 3`, every 2-coloring
    of `K_m` contains a Red non-nested `k`-matching or a Blue non-nested `n`-matching. -/
theorem base_ramsey_bound {k n m : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (hm : 2 * n + 2 * k - 3 ≤ m) (χ : EdgeColoring m) :
    k ≤ R_pre χ m ∨ n ≤ B_pre χ m := by
  by_contra hnot
  push_neg at hnot
  obtain ⟨hR, hB⟩ := hnot
  have hpig := mu_pigeonhole χ 0 m
  have hIco : Finset.Ico 0 m = Finset.range m := by
    ext x; simp [Finset.mem_Ico, Finset.mem_range]
  rw [hIco] at hpig
  -- From m ≥ 2n + 2k - 3 and R ≤ k - 1, B ≤ n - 1:
  have hR_pos : 1 ≤ R_pre χ m := by
    simp only [R_pre, B_pre] at hR hB ⊢; omega
  have hB_pos : 1 ≤ B_pre χ m := by
    simp only [R_pre, B_pre] at hR hB ⊢; omega
  have hΔ_nonneg := Delta0_nonneg_of_pos χ hR_pos hB_pos
  rw [Delta0_eq] at hΔ_nonneg
  omega

end NonNestedRamsey
