import NonNestedRamsey.Basic

/-!
# Lemma 2 (Super-Crossing Matching Lemma) and Corollary 2.1

We formalize:
- `superCrossing_red` (eq:sc-r):
  `r + min (u - k) ((u - r) / 2) ≤ mu χ .red (Ico a (a + u + v)) + mu χ .blue (Ico a (a + u))`
- `superCrossing_blue` (eq:sc-b):
  `b + min (v - k) ((v - b) / 2) ≤ mu χ .blue (Ico a (a + u + v)) + mu χ .red (Ico (a + u) (a + u + v))`
- `superCrossing_bound` (eq:sc-bound):
  `u + v ≤ 2 * max P Q + min P Q + 1`
- `global_superCrossing_gain` (Corollary 2.1):
  `Delta0 χ + 1 ≥ max (min r1 b2 - b1 - r2) (min b1 r2 - r1 - b2)`
-/

namespace NonNestedRamsey

open Finset

/-- The `k` shifted crossing edges between the last `k` vertices of `Ico a (a + u)`
    and the first `k` vertices of `Ico (a + u) (a + u + v)`. -/
def crossingEdges (a u k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range k).image (fun i => (a + u - k + i, a + u + i))

lemma crossingEdges_card (a u k : ℕ) : (crossingEdges a u k).card = k := by
  have hinj : Set.InjOn (fun i => (a + u - k + i, a + u + i)) (Finset.range k : Set ℕ) := by
    intro i _ j _ heq
    have := congrArg Prod.snd heq
    simp only at this
    omega
  rw [crossingEdges, Finset.card_image_of_injOn hinj, Finset.card_range]

lemma crossingEdges_mem_iff {a u k : ℕ} {e : ℕ × ℕ} :
    e ∈ crossingEdges a u k ↔ ∃ i < k, e = (a + u - k + i, a + u + i) := by
  simp only [crossingEdges, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

/-- Any monochromatic subset of `crossingEdges a u k` is a valid non-nested matching
    in `Ico a (a + u + v)`. -/
lemma crossingEdges_subset_isNonNested {m : ℕ} (χ : EdgeColoring m) (c : Color)
    {a u v k : ℕ} (hku : k ≤ u) (hkv : k ≤ v) {G : Finset (ℕ × ℕ)}
    (hG : G ⊆ crossingEdges a u k) (hcol : ∀ e ∈ G, χ.color e.1 e.2 = c) :
    IsNonNestedMatching χ c (Finset.Ico a (a + u + v)) G := by
  constructor
  · intro e he
    obtain ⟨i, hi, rfl⟩ := crossingEdges_mem_iff.mp (hG he)
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, hcol _ he⟩
  · intro e he f hf hne
    obtain ⟨i, hi, rfl⟩ := crossingEdges_mem_iff.mp (hG he)
    obtain ⟨j, hj, rfl⟩ := crossingEdges_mem_iff.mp (hG hf)
    have hij : i ≠ j := fun h => hne (by rw [h])
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

/-- Helper: if `S` is a finite set of naturals containing `Ico a (a + w)` and `L = S.sort (· ≤ ·)`,
    then `L[i] < a + w` whenever `i < w` (and `i < L.length`). -/
private lemma sort_get_lt_of_Ico_subset {S : Finset ℕ} {a w : ℕ}
    (hsub : Finset.Ico a (a + w) ⊆ S) (hge : ∀ x ∈ S, a ≤ x)
    {i : ℕ} (hi : i < (S.sort (· ≤ ·)).length) (hiw : i < w) :
    (S.sort (· ≤ ·))[i] < a + w := by
  set L := S.sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := finset_sort_pairwise_lt S
  change L[i] < a + w
  by_contra hnot
  push Not at hnot
  -- Every element of `Ico a (a + w)` is in `S` and strictly less than `L[i]`,
  -- so it must appear in `L` at some index `< i`.
  have hcard : (Finset.Ico a (a + w)).card ≤ i := by
    have hmap : Finset.Ico a (a + w) ⊆ (Finset.range i).image
        (fun j => if hj : j < L.length then L[j] else 0) := by
      intro x hx
      have hxS : x ∈ S := hsub hx
      have hxL : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hxS
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxL
      have hji : j < i := by
        by_contra hge_ji
        push Not at hge_ji
        have hlt_x : L[j] < a + w := (Finset.mem_Ico.mp hx).2
        rcases eq_or_lt_of_le hge_ji with rfl | hlt_ij
        · omega
        · have := List.pairwise_iff_getElem.mp hsorted i j hi hj hlt_ij
          omega
      rw [Finset.mem_image]
      exact ⟨j, Finset.mem_range.mpr hji, by simp [hj]⟩
    calc (Finset.Ico a (a + w)).card
        ≤ ((Finset.range i).image (fun j => if hj : j < L.length then L[j] else 0)).card :=
          Finset.card_le_card hmap
      _ ≤ (Finset.range i).card := Finset.card_image_le
      _ = i := Finset.card_range i
  rw [Nat.card_Ico] at hcard
  omega

/-- Lemma 2 (eq:sc-r): Super-Crossing Red bound. -/
lemma superCrossing_red {m : ℕ} (χ : EdgeColoring m) {a u v k : ℕ}
    (hku : k ≤ u) (hkv : k ≤ v) :
    let F_R := (crossingEdges a u k).filter (fun e => χ.color e.1 e.2 = .red)
    let r := F_R.card
    r + min (u - k) ((u - r) / 2) ≤
      mu χ .red (Finset.Ico a (a + u + v)) + mu χ .blue (Finset.Ico a (a + u)) := by
  intro F_R r
  set U := Finset.Ico a (a + u)
  set UV := Finset.Ico a (a + u + v)
  set S_R := F_R.image Prod.fst
  have hFR_sub : F_R ⊆ crossingEdges a u k := Finset.filter_subset _ _
  have hSR_card : S_R.card = r := by
    apply Finset.card_image_of_injOn
    intro e he f hf heq
    obtain ⟨i, hi, rfl⟩ := crossingEdges_mem_iff.mp (hFR_sub he)
    obtain ⟨j, hj, rfl⟩ := crossingEdges_mem_iff.mp (hFR_sub hf)
    simp only at heq
    have : i = j := by omega
    subst this; rfl
  have hSR_sub : S_R ⊆ U := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨e, he, rfl⟩
    obtain ⟨i, hi, rfl⟩ := crossingEdges_mem_iff.mp (hFR_sub he)
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hSR_ge : ∀ x ∈ S_R, a + u - k ≤ x := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨e, he, rfl⟩
    obtain ⟨i, hi, rfl⟩ := crossingEdges_mem_iff.mp (hFR_sub he)
    simp only; omega
  have hr_le_k : r ≤ k := by
    calc r = F_R.card := rfl
      _ ≤ (crossingEdges a u k).card := Finset.card_le_card hFR_sub
      _ = k := crossingEdges_card a u k
  set U' := U \ S_R
  have hU'_card : U'.card = u - r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSR_sub, Nat.card_Ico, hSR_card]
    omega
  set L := U'.sort (· ≤ ·)
  have hL_len : L.length = u - r := by
    rw [Finset.length_sort, hU'_card]
  have hL_sorted : L.Pairwise (· < ·) := finset_sort_pairwise_lt U'
  have hL_mem : ∀ j (hj : j < L.length), L[j] ∈ U' := fun j hj =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
  have hIco_sub_U' : Finset.Ico a (a + (u - k)) ⊆ U' := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    intro hxS
    have := hSR_ge x hxS
    omega
  set t := min (u - k) ((u - r) / 2)
  have ht_le1 : t ≤ u - k := min_le_left _ _
  have ht_le2 : 2 * t ≤ u - r := by
    have : t ≤ (u - r) / 2 := min_le_right _ _
    omega
  -- Construct shifted matching M_U inside U' using sorted list L
  let mkEdge : ℕ → ℕ × ℕ := fun i =>
    if h1 : i < L.length then
      if h2 : u - r - t + i < L.length then (L[i], L[u - r - t + i])
      else (0, 0)
    else (0, 0)
  set M_U := (Finset.range t).image mkEdge
  have hmk_eq : ∀ i, i < t →
      ∃ (h1 : i < L.length) (h2 : u - r - t + i < L.length),
        mkEdge i = (L[i], L[u - r - t + i]) := by
    intro i hi
    have h1 : i < L.length := by omega
    have h2 : u - r - t + i < L.length := by omega
    exact ⟨h1, h2, by simp [mkEdge, h1, h2]⟩
  have hMU_card : M_U.card = t := by
    have hinj : Set.InjOn mkEdge (Finset.range t : Set ℕ) := by
      intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      obtain ⟨h1i, h2i, hmi⟩ := hmk_eq i hi
      obtain ⟨h1j, h2j, hmj⟩ := hmk_eq j hj
      rw [hmi, hmj] at heq
      have hfst : L[i] = L[j] := congrArg Prod.fst heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := List.pairwise_iff_getElem.mp hL_sorted i j h1i h1j hlt; omega
      · have := List.pairwise_iff_getElem.mp hL_sorted j i h1j h1i hgt; omega
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  set M_UR := M_U.filter (fun e => χ.color e.1 e.2 = .red)
  set M_UB := M_U.filter (fun e => χ.color e.1 e.2 = .blue)
  have hMU_part : M_UR.card + M_UB.card = t := by
    have hdisj : Disjoint M_UR M_UB := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
    have hunion : M_UR ∪ M_UB = M_U := by
      ext e
      simp only [M_UR, M_UB, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        rcases (χ.color e.1 e.2).eq_red_or_blue with hc | hc
        · exact Or.inl ⟨he, hc⟩
        · exact Or.inr ⟨he, hc⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hMU_card]
  -- Core properties of edges in M_U
  have hMU_props : ∀ e ∈ M_U,
      e.1 ∈ U' ∧ e.2 ∈ U' ∧ e.1 < e.2 ∧ e.1 < a + u - k := by
    intro e he
    rw [Finset.mem_image] at he
    rcases he with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    obtain ⟨h1, h2, hm⟩ := hmk_eq i hi
    rw [hm]
    have hlt_idx : i < u - r - t + i := by omega
    have hlt_val : L[i] < L[u - r - t + i] :=
      List.pairwise_iff_getElem.mp hL_sorted i (u - r - t + i) h1 h2 hlt_idx
    have hge_U' : ∀ x ∈ U', a ≤ x := fun x hx =>
      (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hx).1).1
    have hlt_left : L[i] < a + (u - k) :=
      sort_get_lt_of_Ico_subset hIco_sub_U' hge_U' h1 (by omega)
    exact ⟨hL_mem i h1, hL_mem (u - r - t + i) h2, hlt_val, by omega⟩
  have hMU_compat : ∀ e ∈ M_U, ∀ f ∈ M_U, e ≠ f →
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 ∧
      ((e.1 < f.1 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ f.2 < e.2)) := by
    intro e he f hf hne
    rw [Finset.mem_image] at he hf
    rcases he with ⟨i, hi, rfl⟩
    rcases hf with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hi hj
    have hij : i ≠ j := fun h => hne (by rw [h])
    obtain ⟨h1i, h2i, hmi⟩ := hmk_eq i hi
    obtain ⟨h1j, h2j, hmj⟩ := hmk_eq j hj
    rw [hmi, hmj]
    have hlt_i_qj : i < u - r - t + j := by omega
    have hlt_j_qi : j < u - r - t + i := by omega
    have hv1 := List.pairwise_iff_getElem.mp hL_sorted i (u - r - t + j) h1i h2j hlt_i_qj
    have hv2 := List.pairwise_iff_getElem.mp hL_sorted j (u - r - t + i) h1j h2i hlt_j_qi
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have h1 := List.pairwise_iff_getElem.mp hL_sorted i j h1i h1j hlt
      have h2 := List.pairwise_iff_getElem.mp hL_sorted (u - r - t + i) (u - r - t + j) h2i h2j (by omega)
      exact ⟨by omega, by omega, by omega, by omega, Or.inl ⟨h1, h2⟩⟩
    · have h1 := List.pairwise_iff_getElem.mp hL_sorted j i h1j h1i hgt
      have h2 := List.pairwise_iff_getElem.mp hL_sorted (u - r - t + j) (u - r - t + i) h2j h2i (by omega)
      exact ⟨by omega, by omega, by omega, by omega, Or.inr ⟨h1, h2⟩⟩
  -- M_UB is a Blue non-nested matching in U
  have hMUB_valid : IsNonNestedMatching χ .blue U M_UB := by
    constructor
    · intro e he
      have heM := (Finset.mem_filter.mp he).1
      have hcol := (Finset.mem_filter.mp he).2
      obtain ⟨h1, h2, hlt, _⟩ := hMU_props e heM
      exact ⟨(Finset.mem_sdiff.mp h1).1, (Finset.mem_sdiff.mp h2).1, hlt, hcol⟩
    · intro e he f hf hne
      exact hMU_compat e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hne
  have hMUB_le : M_UB.card ≤ mu χ .blue U := card_le_mu hMUB_valid
  -- M_UR ∪ F_R is a Red non-nested matching in UV, and disjoint
  have hFR_valid : IsNonNestedMatching χ .red UV F_R :=
    crossingEdges_subset_isNonNested χ .red hku hkv hFR_sub
      (fun e he => (Finset.mem_filter.mp he).2)
  have hdisj_RF : Disjoint M_UR F_R := by
    rw [Finset.disjoint_left]
    intro e heM heF
    have h1 := (hMU_props e (Finset.mem_filter.mp heM).1).2.2.2
    obtain ⟨i, hi, heq⟩ := crossingEdges_mem_iff.mp (hFR_sub heF)
    rw [heq] at h1; simp only at h1; omega
  have hMURF_valid : IsNonNestedMatching χ .red UV (M_UR ∪ F_R) := by
    constructor
    · intro e he
      rw [Finset.mem_union] at he
      rcases he with he | he
      · have heM := (Finset.mem_filter.mp he).1
        have hcol := (Finset.mem_filter.mp he).2
        obtain ⟨h1, h2, hlt, _⟩ := hMU_props e heM
        have h1U := Finset.mem_Ico.mp (Finset.mem_sdiff.mp h1).1
        have h2U := Finset.mem_Ico.mp (Finset.mem_sdiff.mp h2).1
        exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hlt, hcol⟩
      · exact hFR_valid.1 e he
    · intro e he f hf hne
      rw [Finset.mem_union] at he hf
      rcases he with he | he <;> rcases hf with hf | hf
      · exact hMU_compat e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 hne
      · obtain ⟨h1, h2, _, hlt_left⟩ := hMU_props e (Finset.mem_filter.mp he).1
        have h2U := Finset.mem_Ico.mp (Finset.mem_sdiff.mp h2).1
        have hf1_SR : f.1 ∈ S_R := Finset.mem_image_of_mem Prod.fst hf
        have h2_ne_f1 : e.2 ≠ f.1 := fun h => (Finset.mem_sdiff.mp h2).2 (h ▸ hf1_SR)
        obtain ⟨i, hi, hfeq⟩ := crossingEdges_mem_iff.mp (hFR_sub hf)
        have hf1_ge : a + u - k ≤ f.1 := by rw [hfeq]; dsimp only; omega
        have hf2_ge : a + u ≤ f.2 := by rw [hfeq]; dsimp only; omega
        exact ⟨by omega, by omega, h2_ne_f1, by omega, Or.inl ⟨by omega, by omega⟩⟩
      · obtain ⟨h1, h2, _, hlt_left⟩ := hMU_props f (Finset.mem_filter.mp hf).1
        have h2U := Finset.mem_Ico.mp (Finset.mem_sdiff.mp h2).1
        have he1_SR : e.1 ∈ S_R := Finset.mem_image_of_mem Prod.fst he
        have he1_ne_f2 : e.1 ≠ f.2 := fun h => (Finset.mem_sdiff.mp h2).2 (h ▸ he1_SR)
        obtain ⟨i, hi, heeq⟩ := crossingEdges_mem_iff.mp (hFR_sub he)
        have he1_ge : a + u - k ≤ e.1 := by rw [heeq]; dsimp only; omega
        have he2_ge : a + u ≤ e.2 := by rw [heeq]; dsimp only; omega
        exact ⟨by omega, he1_ne_f2, by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
      · exact hFR_valid.2 e he f hf hne
  have hMURF_le : M_UR.card + r ≤ mu χ .red UV := by
    rw [← Finset.card_union_of_disjoint hdisj_RF]
    exact card_le_mu hMURF_valid
  omega

/-- Helper: image of `Ico p q` under `x ↦ N - x` when `q ≤ N + 1`. -/
lemma image_sub_Ico {p q N : ℕ} (hq : q ≤ N + 1) :
    (Finset.Ico p q).image (fun x => N - x) = Finset.Ico (N + 1 - q) (N + 1 - p) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨x, ⟨hpx, hxq⟩, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨N - y, ⟨by omega, by omega⟩, by omega⟩

/-- Lemma 2 (eq:sc-b): Super-Crossing Blue bound, obtained by order-reversal and color-swap. -/
lemma superCrossing_blue {m : ℕ} (χ : EdgeColoring m) {a u v k : ℕ}
    (hku : k ≤ u) (hkv : k ≤ v) :
    let F_B := (crossingEdges a u k).filter (fun e => χ.color e.1 e.2 = .blue)
    let b := F_B.card
    b + min (v - k) ((v - b) / 2) ≤
      mu χ .blue (Finset.Ico a (a + u + v)) + mu χ .red (Finset.Ico (a + u) (a + u + v)) := by
  intro F_B b
  by_cases huv : u + v = 0
  · have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    have hk : k = 0 := by omega
    subst hu; subst hv; subst hk
    have hb0 : b = 0 := by
      have : F_B.card ≤ (crossingEdges a 0 0).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [crossingEdges_card] at this
      omega
    simp [hb0]
  · set N := 2 * a + u + v - 1
    set χ' := (χ.reverse N).swap
    have hred := superCrossing_red χ' (a := a) (u := v) (v := u) (k := k) hkv hku
    -- Match the crossing edge counts: F'_R has cardinality equal to F_B
    set F'_R := (crossingEdges a v k).filter (fun e => χ'.color e.1 e.2 = .red)
    have hcard_eq : F'_R.card = F_B.card := by
      refine Finset.card_bij (fun e _ => (N - e.2, N - e.1)) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        obtain ⟨i, hi, rfl⟩ := crossingEdges_mem_iff.mp he.1
        refine ⟨crossingEdges_mem_iff.mpr ⟨k - 1 - i, by omega, ?_⟩, ?_⟩
        · ext <;> simp only [N] <;> omega
        · have hcol := he.2
          simp only [χ', EdgeColoring.swap_color, EdgeColoring.reverse_color] at hcol
          rw [χ.symm] at hcol
          cases hc : χ.color (N - (a + v + i)) (N - (a + v - k + i))
          · rw [hc] at hcol; simp at hcol
          · rfl
      · intro e₁ he₁ e₂ he₂ heq
        obtain ⟨i₁, hi₁, rfl⟩ := crossingEdges_mem_iff.mp (Finset.mem_filter.mp he₁).1
        obtain ⟨i₂, hi₂, rfl⟩ := crossingEdges_mem_iff.mp (Finset.mem_filter.mp he₂).1
        have h1 := congrArg Prod.fst heq
        simp only [N] at h1
        have : i₁ = i₂ := by omega
        subst this; rfl
      · intro f hf
        rw [Finset.mem_filter] at hf
        obtain ⟨j, hj, rfl⟩ := crossingEdges_mem_iff.mp hf.1
        refine ⟨(a + v - k + (k - 1 - j), a + v + (k - 1 - j)), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨crossingEdges_mem_iff.mpr ⟨k - 1 - j, by omega, rfl⟩, ?_⟩
          simp only [χ', EdgeColoring.swap_color, EdgeColoring.reverse_color]
          have h1 : N - (a + v - k + (k - 1 - j)) = a + u + j := by omega
          have h2 : N - (a + v + (k - 1 - j)) = a + u - k + j := by omega
          rw [h1, h2, χ.symm, hf.2]; rfl
        · ext <;> simp only [N] <;> omega
    -- Match the mu terms via swap + reverse
    have hmu1 : mu χ' .red (Finset.Ico a (a + v + u)) =
        mu χ .blue (Finset.Ico a (a + u + v)) := by
      have hswap : mu χ' .red (Finset.Ico a (a + v + u)) =
          mu (χ.reverse N) .blue (Finset.Ico a (a + u + v)) := by
        have : a + v + u = a + u + v := by omega
        rw [this]; exact mu_swap (χ.reverse N) .red _
      rw [hswap]
      have himg : (Finset.Ico a (a + u + v)).image (fun x => N - x) =
          Finset.Ico a (a + u + v) := by
        rw [image_sub_Ico (by omega)]
        congr 1 <;> omega
      conv_lhs => rw [← himg]
      exact mu_reverse χ .blue (Finset.Ico a (a + u + v)) N
        (fun x hx => by have := Finset.mem_Ico.mp hx; omega)
    have hmu2 : mu χ' .blue (Finset.Ico a (a + v)) =
        mu χ .red (Finset.Ico (a + u) (a + u + v)) := by
      have hswap : mu χ' .blue (Finset.Ico a (a + v)) =
          mu (χ.reverse N) .red (Finset.Ico a (a + v)) :=
        mu_swap (χ.reverse N) .blue _
      rw [hswap]
      have himg : (Finset.Ico (a + u) (a + u + v)).image (fun x => N - x) =
          Finset.Ico a (a + v) := by
        rw [image_sub_Ico (by omega)]
        congr 1 <;> omega
      rw [← himg]
      exact mu_reverse χ .red (Finset.Ico (a + u) (a + u + v)) N
        (fun x hx => by have := Finset.mem_Ico.mp hx; omega)
    dsimp only at hred
    rw [hcard_eq, hmu1, hmu2] at hred
    exact hred

/-- Lemma 2 (eq:sc-bound): `u + v ≤ 2 * max P Q + min P Q + 1`. -/
theorem superCrossing_bound {m : ℕ} (χ : EdgeColoring m) (a u v : ℕ) :
    let P := mu χ .red (Finset.Ico a (a + u + v)) + mu χ .blue (Finset.Ico a (a + u))
    let Q := mu χ .blue (Finset.Ico a (a + u + v)) + mu χ .red (Finset.Ico (a + u) (a + u + v))
    u + v ≤ 2 * max P Q + min P Q + 1 := by
  intro P Q
  by_contra hlt
  push Not at hlt
  -- hlt : 2 * max P Q + min P Q + 1 < u + v
  -- Note 2 * max P Q + min P Q = P + Q + max P Q
  have hgt : P + Q + max P Q + 2 ≤ u + v := by omega
  set k := min (min u v) (u + v - P - Q - 1)
  have hku : k ≤ u := le_trans (min_le_left _ _) (min_le_left _ _)
  have hkv : k ≤ v := le_trans (min_le_left _ _) (min_le_right _ _)
  have hk_le : k ≤ u + v - P - Q - 1 := min_le_right _ _
  set F := crossingEdges a u k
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
  have hR : r + min (u - k) ((u - r) / 2) ≤ P := superCrossing_red χ hku hkv
  have hB : b + min (v - k) ((v - b) / 2) ≤ Q := superCrossing_blue χ hku hkv
  -- Now pure integer case analysis (3 cases of Lemma 2)
  by_cases h1 : u - b ≤ P
  · by_cases h2 : v - r ≤ Q
    · omega
    · -- Case 2: v - r > Q and u - b ≤ P
      have h2' : b + (v - b) / 2 ≤ Q := by omega
      omega
  · by_cases h2 : v - r ≤ Q
    · -- Case 1: u - b > P and v - r ≤ Q
      have h1' : r + (u - r) / 2 ≤ P := by omega
      omega
    · -- Case 3: u - b > P and v - r > Q
      have h1' : r + (u - r) / 2 ≤ P := by omega
      have h2' : b + (v - b) / 2 ≤ Q := by omega
      have hku_lt : k < u := by omega
      have hkv_lt : k < v := by omega
      have hk_eq : k = u + v - P - Q - 1 := by omega
      omega

/-- Corollary 2.1 (Global Super-Crossing Gain) — Red-left/Blue-right direction. -/
theorem global_superCrossing_gain_rb {m : ℕ} (χ : EdgeColoring m) {u : ℕ} (hum : u ≤ m) :
    let r1 : ℤ := R_pre χ u
    let b1 : ℤ := B_pre χ u
    let r2 : ℤ := (R_pre χ m : ℤ) - r1
    let b2 : ℤ := (B_pre χ m : ℤ) - b1
    min r1 b2 - b1 - r2 ≤ Delta0 χ + 1 := by
  intro r1 b1 r2 b2
  have hsc := superCrossing_bound χ 0 u (m - u)
  dsimp only at hsc
  have hIco_uv : Finset.Ico 0 (0 + u + (m - u)) = Finset.range m := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_range]; omega
  have hIco_u : Finset.Ico 0 (0 + u) = Finset.range u := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_range]; omega
  have hIco_v : Finset.Ico (0 + u) (0 + u + (m - u)) = Finset.Ico u m := by
    ext x; simp only [Finset.mem_Ico]; omega
  rw [hIco_uv, hIco_u, hIco_v] at hsc
  have hR_v : (mu χ .red (Finset.Ico u m) : ℤ) ≤ r2 := by
    simpa [r2, r1, R_int] using mu_le_R_int χ hum
  have hP : (mu χ .red (Finset.range m) + mu χ .blue (Finset.range u) : ℤ) = r1 + r2 + b1 := by
    simp only [r1, r2, b1, R_pre, B_pre]; ring
  have hQ : (mu χ .blue (Finset.range m) + mu χ .red (Finset.Ico u m) : ℤ) ≤ b1 + b2 + r2 := by
    have : (mu χ .blue (Finset.range m) : ℤ) = b1 + b2 := by
      simp only [b1, b2, B_pre]; ring
    linarith
  have hΔ : Delta0 χ = 2 * (r1 + r2 + b1 + b2) - (m : ℤ) := by
    rw [Delta0_eq]
    simp only [r1, r2, b1, b2]; ring
  have hscZ : (u : ℤ) + ((m - u : ℕ) : ℤ) ≤
      2 * max ((mu χ .red (Finset.range m) + mu χ .blue (Finset.range u) : ℕ) : ℤ)
              ((mu χ .blue (Finset.range m) + mu χ .red (Finset.Ico u m) : ℕ) : ℤ) +
          min ((mu χ .red (Finset.range m) + mu χ .blue (Finset.range u) : ℕ) : ℤ)
              ((mu χ .blue (Finset.range m) + mu χ .red (Finset.Ico u m) : ℕ) : ℤ) + 1 := by
    exact_mod_cast hsc
  have hm_eq : (u : ℤ) + ((m - u : ℕ) : ℤ) = (m : ℤ) := by omega
  rw [hm_eq] at hscZ
  have hP' : ((mu χ .red (Finset.range m) + mu χ .blue (Finset.range u) : ℕ) : ℤ) = r1 + r2 + b1 := by
    push_cast; exact hP
  have hQ' : ((mu χ .blue (Finset.range m) + mu χ .red (Finset.Ico u m) : ℕ) : ℤ) ≤ b1 + b2 + r2 := by
    push_cast; exact hQ
  omega

/-- Corollary 2.1 (Global Super-Crossing Gain) — Full symmetric statement. -/
theorem global_superCrossing_gain {m : ℕ} (χ : EdgeColoring m) {u : ℕ} (hum : u ≤ m) :
    let r1 : ℤ := R_pre χ u
    let b1 : ℤ := B_pre χ u
    let r2 : ℤ := (R_pre χ m : ℤ) - r1
    let b2 : ℤ := (B_pre χ m : ℤ) - b1
    max (min r1 b2 - b1 - r2) (min b1 r2 - r1 - b2) ≤ Delta0 χ + 1 := by
  intro r1 b1 r2 b2
  apply max_le
  · exact global_superCrossing_gain_rb χ hum
  · have h := global_superCrossing_gain_rb χ.swap hum
    simpa only [R_pre_swap, B_pre_swap, Delta0_swap] using h

end NonNestedRamsey
