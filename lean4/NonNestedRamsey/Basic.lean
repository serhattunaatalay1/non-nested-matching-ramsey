import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Basic Definitions and Lemma 1 (Basic Prefix Properties)

This file defines 2-colorings of ordered complete graphs `K_m` (on 0-indexed
vertices `0, 1, ..., m - 1`), non-nested matchings, the monochromatic maximum
matching number `mu`, prefix matching counts `R_pre` / `B_pre`, interval
differences `D_int`, and local/global deficits `Delta_int` / `Delta0`.

We prove Lemma 1 (Basic Prefix Properties) from the paper:
- Unit steps: `R(x+1) - R(x) ∈ {0, 1}` and `B(x+1) - B(x) ∈ {0, 1}`.
- Superadditivity on separated sets and intervals.
- Equal-length shifted-matching pigeonhole: `mu_R(I) + mu_B(I) ≥ |I| / 2`.
- Deficit additivity and lower bounds (`≥ 0` for even length, `≥ -1` always).
-/

namespace NonNestedRamsey

open Finset

/-- Edge colors in a 2-coloring of `K_m`. -/
inductive Color where
  | red
  | blue
  deriving DecidableEq, Repr

/-- Swap Red and Blue. -/
def Color.swap : Color → Color
  | .red => .blue
  | .blue => .red

@[simp] lemma Color.swap_red : Color.red.swap = Color.blue := rfl
@[simp] lemma Color.swap_blue : Color.blue.swap = Color.red := rfl

@[simp] lemma Color.swap_swap (c : Color) : c.swap.swap = c := by
  cases c <;> rfl

lemma Color.eq_red_or_blue (c : Color) : c = .red ∨ c = .blue := by
  cases c <;> simp

lemma Color.ne_red_iff (c : Color) : c ≠ .red ↔ c = .blue := by
  cases c <;> simp

lemma Color.ne_blue_iff (c : Color) : c ≠ .blue ↔ c = .red := by
  cases c <;> simp

/-- A symmetric 2-coloring of edges on ordered vertices `0, 1, ..., m - 1`. -/
structure EdgeColoring (m : ℕ) where
  color : ℕ → ℕ → Color
  symm : ∀ u v, color u v = color v u

/-- Swap the colors of an edge coloring. -/
def EdgeColoring.swap {m : ℕ} (χ : EdgeColoring m) : EdgeColoring m where
  color u v := (χ.color u v).swap
  symm u v := by rw [χ.symm]

@[simp] lemma EdgeColoring.swap_color {m : ℕ} (χ : EdgeColoring m) (u v : ℕ) :
    χ.swap.color u v = (χ.color u v).swap := rfl

@[simp] lemma EdgeColoring.swap_swap {m : ℕ} (χ : EdgeColoring m) :
    χ.swap.swap = χ := by
  cases χ; simp [EdgeColoring.swap]

/-- Order-reversed coloring around `N`: vertex `u` corresponds to `N - u`. -/
def EdgeColoring.reverse {m : ℕ} (χ : EdgeColoring m) (N : ℕ) : EdgeColoring m where
  color u v := χ.color (N - u) (N - v)
  symm u v := by rw [χ.symm]

@[simp] lemma EdgeColoring.reverse_color {m : ℕ} (χ : EdgeColoring m) (N u v : ℕ) :
    (χ.reverse N).color u v = χ.color (N - u) (N - v) := rfl

/-- `M` is a monochromatic `c`-colored non-nested matching with endpoints in `S`.
    Every edge `e = (u, v) ∈ M` has `u < v` in `S` and color `c`, and any two
    distinct edges are vertex-disjoint and non-nested (i.e., strictly monotone
    in both endpoints simultaneously). -/
def IsNonNestedMatching {m : ℕ} (χ : EdgeColoring m) (c : Color)
    (S : Finset ℕ) (M : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ M, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 ∧ χ.color e.1 e.2 = c) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 ∧
    ((e.1 < f.1 ∧ e.2 < f.2) ∨ (f.1 < e.1 ∧ f.2 < e.2)))

lemma isNonNestedMatching_empty {m : ℕ} (χ : EdgeColoring m) (c : Color) (S : Finset ℕ) :
    IsNonNestedMatching χ c S ∅ := by
  constructor <;> simp

lemma IsNonNestedMatching.mono {m : ℕ} {χ : EdgeColoring m} {c : Color}
    {S T : Finset ℕ} {M : Finset (ℕ × ℕ)} (hST : S ⊆ T)
    (hM : IsNonNestedMatching χ c S M) : IsNonNestedMatching χ c T M := by
  refine ⟨fun e he => ?_, hM.2⟩
  obtain ⟨h1, h2, hlt, hcol⟩ := hM.1 e he
  exact ⟨hST h1, hST h2, hlt, hcol⟩

lemma IsNonNestedMatching.subset {m : ℕ} {χ : EdgeColoring m} {c : Color}
    {S : Finset ℕ} {M₁ M₂ : Finset (ℕ × ℕ)} (hsub : M₁ ⊆ M₂)
    (hM : IsNonNestedMatching χ c S M₂) : IsNonNestedMatching χ c S M₁ :=
  ⟨fun e he => hM.1 e (hsub he), fun e he f hf hne => hM.2 e (hsub he) f (hsub hf) hne⟩

lemma IsNonNestedMatching.swap {m : ℕ} {χ : EdgeColoring m} {c : Color}
    {S : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNonNestedMatching χ c S M) : IsNonNestedMatching χ.swap c.swap S M := by
  refine ⟨fun e he => ?_, hM.2⟩
  obtain ⟨h1, h2, hlt, hcol⟩ := hM.1 e he
  exact ⟨h1, h2, hlt, by simp [hcol]⟩

lemma IsNonNestedMatching.card_le_half {m : ℕ} {χ : EdgeColoring m} {c : Color}
    {S : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNonNestedMatching χ c S M) : 2 * M.card ≤ S.card := by
  have hinj1 : Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) := by
    intro e he f hf heq
    by_contra hne
    exact (hM.2 e he f hf hne).1 heq
  have hinj2 : Set.InjOn Prod.snd (M : Set (ℕ × ℕ)) := by
    intro e he f hf heq
    by_contra hne
    exact (hM.2 e he f hf hne).2.2.2.1 heq
  have hdisj : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨e, he, rfl⟩
    rcases hx2 with ⟨f, hf, hfeq⟩
    by_cases hef : e = f
    · subst hef
      have := (hM.1 e he).2.2.1
      omega
    · exact (hM.2 e he f hf hef).2.1 hfeq.symm
  have hsub : M.image Prod.fst ∪ M.image Prod.snd ⊆ S := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
    rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact (hM.1 e he).1
    · exact (hM.1 e he).2.1
  have hcard1 : (M.image Prod.fst).card = M.card := Finset.card_image_of_injOn hinj1
  have hcard2 : (M.image Prod.snd).card = M.card := Finset.card_image_of_injOn hinj2
  have hunion : (M.image Prod.fst ∪ M.image Prod.snd).card = 2 * M.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; omega
  calc 2 * M.card = (M.image Prod.fst ∪ M.image Prod.snd).card := hunion.symm
    _ ≤ S.card := Finset.card_le_card hsub

lemma IsNonNestedMatching.card_le {m : ℕ} {χ : EdgeColoring m} {c : Color}
    {S : Finset ℕ} {M : Finset (ℕ × ℕ)}
    (hM : IsNonNestedMatching χ c S M) : M.card ≤ S.card := by
  have := hM.card_le_half
  omega

/-- Reversing the linear order via `x ↦ N - x` preserves non-nested matchings. -/
lemma IsNonNestedMatching.reverse {m : ℕ} {χ : EdgeColoring m} {c : Color}
    {S : Finset ℕ} {M : Finset (ℕ × ℕ)} {N : ℕ}
    (hbound : ∀ x ∈ S, x ≤ N)
    (hM : IsNonNestedMatching χ c S M) :
    IsNonNestedMatching (χ.reverse N) c (S.image (fun x => N - x))
      (M.image (fun e => (N - e.2, N - e.1))) ∧
    (M.image (fun e => (N - e.2, N - e.1))).card = M.card := by
  have hle : ∀ e ∈ M, e.1 ≤ N ∧ e.2 ≤ N := fun e he =>
    ⟨hbound e.1 (hM.1 e he).1, hbound e.2 (hM.1 e he).2.1⟩
  have hinj : Set.InjOn (fun e : ℕ × ℕ => (N - e.2, N - e.1)) (M : Set (ℕ × ℕ)) := by
    intro e he f hf heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only at h1 h2
    have heN := hle e he
    have hfN := hle f hf
    ext <;> omega
  refine ⟨⟨?_, ?_⟩, Finset.card_image_of_injOn hinj⟩
  · intro e' he'
    rw [Finset.mem_image] at he'
    rcases he' with ⟨e, he, rfl⟩
    obtain ⟨h1, h2, hlt, hcol⟩ := hM.1 e he
    have heN := hle e he
    refine ⟨Finset.mem_image_of_mem _ h2, Finset.mem_image_of_mem _ h1, by omega, ?_⟩
    simp only [EdgeColoring.reverse_color]
    have hs1 : N - (N - e.2) = e.2 := by omega
    have hs2 : N - (N - e.1) = e.1 := by omega
    rw [hs1, hs2, χ.symm, hcol]
  · intro e' he' f' hf' hne'
    rw [Finset.mem_image] at he' hf'
    rcases he' with ⟨e, he, rfl⟩
    rcases hf' with ⟨f, hf, rfl⟩
    have hne : e ≠ f := fun h => hne' (by rw [h])
    obtain ⟨h11, h12, h21, h22, hord⟩ := hM.2 e he f hf hne
    have heN := hle e he
    have hfN := hle f hf
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; constructor <;> omega
    · left; constructor <;> omega

/-- Union of non-nested matchings on strictly separated vertex sets `S₁ < S₂`. -/
lemma IsNonNestedMatching.union_separated {m : ℕ} {χ : EdgeColoring m} {c : Color}
    {S₁ S₂ : Finset ℕ} {M₁ M₂ : Finset (ℕ × ℕ)}
    (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y)
    (hM₁ : IsNonNestedMatching χ c S₁ M₁)
    (hM₂ : IsNonNestedMatching χ c S₂ M₂) :
    IsNonNestedMatching χ c (S₁ ∪ S₂) (M₁ ∪ M₂) ∧
    (M₁ ∪ M₂).card = M₁.card + M₂.card := by
  have hdisj : Disjoint M₁ M₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have := hsep e.1 (hM₁.1 e he1).1 e.1 (hM₂.1 e he2).1
    omega
  refine ⟨⟨?_, ?_⟩, Finset.card_union_of_disjoint hdisj⟩
  · intro e he
    rw [Finset.mem_union] at he
    rcases he with he | he
    · obtain ⟨h1, h2, hlt, hcol⟩ := hM₁.1 e he
      exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2, hlt, hcol⟩
    · obtain ⟨h1, h2, hlt, hcol⟩ := hM₂.1 e he
      exact ⟨Finset.mem_union_right _ h1, Finset.mem_union_right _ h2, hlt, hcol⟩
  · intro e he f hf hne
    rw [Finset.mem_union] at he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact hM₁.2 e he f hf hne
    · have h11 := hsep e.1 (hM₁.1 e he).1 f.1 (hM₂.1 f hf).1
      have h12 := hsep e.1 (hM₁.1 e he).1 f.2 (hM₂.1 f hf).2.1
      have h21 := hsep e.2 (hM₁.1 e he).2.1 f.1 (hM₂.1 f hf).1
      have h22 := hsep e.2 (hM₁.1 e he).2.1 f.2 (hM₂.1 f hf).2.1
      exact ⟨by omega, by omega, by omega, by omega, Or.inl ⟨h11, h22⟩⟩
    · have h11 := hsep f.1 (hM₁.1 f hf).1 e.1 (hM₂.1 e he).1
      have h12 := hsep f.1 (hM₁.1 f hf).1 e.2 (hM₂.1 e he).2.1
      have h21 := hsep f.2 (hM₁.1 f hf).2.1 e.1 (hM₂.1 e he).1
      have h22 := hsep f.2 (hM₁.1 f hf).2.1 e.2 (hM₂.1 e he).2.1
      exact ⟨by omega, by omega, by omega, by omega, Or.inr ⟨h11, h22⟩⟩
    · exact hM₂.2 e he f hf hne

/-- Maximum size of a `c`-colored non-nested matching inside vertex set `S`. -/
noncomputable def mu {m : ℕ} (χ : EdgeColoring m) (c : Color) (S : Finset ℕ) : ℕ :=
  letI := Classical.decPred (fun k => ∃ M, IsNonNestedMatching χ c S M ∧ M.card = k)
  Nat.findGreatest (fun k => ∃ M, IsNonNestedMatching χ c S M ∧ M.card = k) S.card

lemma exists_matching_mu {m : ℕ} (χ : EdgeColoring m) (c : Color) (S : Finset ℕ) :
    ∃ M, IsNonNestedMatching χ c S M ∧ M.card = mu χ c S := by
  letI := Classical.decPred (fun k => ∃ M, IsNonNestedMatching χ c S M ∧ M.card = k)
  have h0 : ∃ M, IsNonNestedMatching χ c S M ∧ M.card = 0 :=
    ⟨∅, isNonNestedMatching_empty χ c S, by simp⟩
  exact Nat.findGreatest_spec (P := fun k => ∃ M, IsNonNestedMatching χ c S M ∧ M.card = k)
    (Nat.zero_le S.card) h0

lemma card_le_mu {m : ℕ} {χ : EdgeColoring m} {c : Color} {S : Finset ℕ}
    {M : Finset (ℕ × ℕ)} (hM : IsNonNestedMatching χ c S M) :
    M.card ≤ mu χ c S := by
  letI := Classical.decPred (fun k => ∃ M, IsNonNestedMatching χ c S M ∧ M.card = k)
  exact Nat.le_findGreatest (P := fun k => ∃ M, IsNonNestedMatching χ c S M ∧ M.card = k)
    hM.card_le ⟨M, hM, rfl⟩

lemma mu_le_of_forall {m : ℕ} {χ : EdgeColoring m} {c : Color} {S : Finset ℕ} {k : ℕ}
    (h : ∀ M, IsNonNestedMatching χ c S M → M.card ≤ k) : mu χ c S ≤ k := by
  obtain ⟨M, hM, hcard⟩ := exists_matching_mu χ c S
  rw [← hcard]
  exact h M hM

lemma mu_le_half {m : ℕ} (χ : EdgeColoring m) (c : Color) (S : Finset ℕ) :
    2 * mu χ c S ≤ S.card := by
  obtain ⟨M, hM, hcard⟩ := exists_matching_mu χ c S
  rw [← hcard]
  exact hM.card_le_half

lemma mu_empty {m : ℕ} (χ : EdgeColoring m) (c : Color) :
    mu χ c ∅ = 0 := by
  have := mu_le_half χ c ∅
  simp at this
  omega

lemma mu_mono {m : ℕ} (χ : EdgeColoring m) (c : Color) {S T : Finset ℕ} (hST : S ⊆ T) :
    mu χ c S ≤ mu χ c T := by
  obtain ⟨M, hM, hcard⟩ := exists_matching_mu χ c S
  rw [← hcard]
  exact card_le_mu (hM.mono hST)

lemma mu_swap {m : ℕ} (χ : EdgeColoring m) (c : Color) (S : Finset ℕ) :
    mu χ.swap c S = mu χ c.swap S := by
  apply le_antisymm
  · obtain ⟨M, hM, hcard⟩ := exists_matching_mu χ.swap c S
    rw [← hcard]
    have hM' := hM.swap
    rw [EdgeColoring.swap_swap] at hM'
    exact card_le_mu hM'
  · obtain ⟨M, hM, hcard⟩ := exists_matching_mu χ c.swap S
    rw [← hcard]
    have hM' := hM.swap
    rw [Color.swap_swap] at hM'
    exact card_le_mu hM'

lemma mu_reverse {m : ℕ} (χ : EdgeColoring m) (c : Color) (S : Finset ℕ) (N : ℕ)
    (hbound : ∀ x ∈ S, x ≤ N) :
    mu (χ.reverse N) c (S.image (fun x => N - x)) = mu χ c S := by
  apply le_antisymm
  · obtain ⟨M, hM, hcard⟩ := exists_matching_mu (χ.reverse N) c (S.image (fun x => N - x))
    have hbound' : ∀ x ∈ S.image (fun y => N - y), x ≤ N := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨y, hy, rfl⟩
      omega
    obtain ⟨hM', hcard'⟩ := hM.reverse hbound'
    have hS : (S.image (fun x => N - x)).image (fun x => N - x) = S := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have hyN := hbound y hy
        have : N - (N - y) = y := by omega
        rwa [this]
      · intro hx
        have hxN := hbound x hx
        exact ⟨N - x, ⟨x, hx, rfl⟩, by omega⟩
    have hM'' : IsNonNestedMatching χ c S
        ((M.image (fun e => (N - e.2, N - e.1)))) := by
      refine ⟨fun e he => ?_, hM'.2⟩
      obtain ⟨h1, h2, hlt, hcol⟩ := hM'.1 e he
      rw [hS] at h1 h2
      have he1N : e.1 ≤ N := hbound e.1 h1
      have he2N : e.2 ≤ N := hbound e.2 h2
      simp only [EdgeColoring.reverse_color] at hcol
      have hs1 : N - (N - e.1) = e.1 := by omega
      have hs2 : N - (N - e.2) = e.2 := by omega
      rw [hs1, hs2] at hcol
      exact ⟨h1, h2, hlt, hcol⟩
    rw [← hcard, ← hcard']
    exact card_le_mu hM''
  · obtain ⟨M, hM, hcard⟩ := exists_matching_mu χ c S
    obtain ⟨hM', hcard'⟩ := hM.reverse hbound
    rw [← hcard, ← hcard']
    exact card_le_mu hM'

/-! ### Lemma 1: Basic Prefix Properties -/

/-- Superadditivity on strictly separated vertex sets (Lemma 1(ii)). -/
lemma mu_superadd {m : ℕ} (χ : EdgeColoring m) (c : Color) {S₁ S₂ : Finset ℕ}
    (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y) :
    mu χ c S₁ + mu χ c S₂ ≤ mu χ c (S₁ ∪ S₂) := by
  obtain ⟨M₁, hM₁, hc₁⟩ := exists_matching_mu χ c S₁
  obtain ⟨M₂, hM₂, hc₂⟩ := exists_matching_mu χ c S₂
  obtain ⟨hU, hcU⟩ := hM₁.union_separated hsep hM₂
  rw [← hc₁, ← hc₂, ← hcU]
  exact card_le_mu hU

/-- Equal-length shifted matching pigeonhole on an interval `Ico a b` (Lemma 1(iii)). -/
lemma mu_pigeonhole {m : ℕ} (χ : EdgeColoring m) (a b : ℕ) :
    (b - a) / 2 ≤ mu χ .red (Finset.Ico a b) + mu χ .blue (Finset.Ico a b) := by
  set h := (b - a) / 2
  set F := (Finset.range h).image (fun i => (a + i, a + h + i))
  have hinj : Set.InjOn (fun i => (a + i, a + h + i)) (Finset.range h : Set ℕ) := by
    intro i _ j _ heq
    have := congrArg Prod.fst heq
    simp only at this
    omega
  have hFcard : F.card = h := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  set F_R := F.filter (fun e => χ.color e.1 e.2 = .red)
  set F_B := F.filter (fun e => χ.color e.1 e.2 = .blue)
  have hpart : F_R.card + F_B.card = F.card := by
    have hdisj : Disjoint F_R F_B := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      cases h2.2
    have hunion : F_R ∪ F_B = F := by
      ext e
      simp only [F_R, F_B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        rcases (χ.color e.1 e.2).eq_red_or_blue with hc | hc
        · exact Or.inl ⟨he, hc⟩
        · exact Or.inr ⟨he, hc⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hvalid : ∀ (col : Color) (G : Finset (ℕ × ℕ)),
      G ⊆ F → (∀ e ∈ G, χ.color e.1 e.2 = col) →
      IsNonNestedMatching χ col (Finset.Ico a b) G := by
    intro col G hGF hcol
    constructor
    · intro e he
      have heF := hGF he
      rw [Finset.mem_image] at heF
      rcases heF with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      refine ⟨?_, ?_, by omega, hcol _ he⟩
      · rw [Finset.mem_Ico]; omega
      · rw [Finset.mem_Ico]; omega
    · intro e he f hf hne
      have heF := hGF he
      have hfF := hGF hf
      rw [Finset.mem_image] at heF hfF
      rcases heF with ⟨i, hi, rfl⟩
      rcases hfF with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hi hj
      have hij : i ≠ j := fun h' => hne (by rw [h'])
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  have hR : F_R.card ≤ mu χ .red (Finset.Ico a b) :=
    card_le_mu (hvalid .red F_R (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2))
  have hB : F_B.card ≤ mu χ .blue (Finset.Ico a b) :=
    card_le_mu (hvalid .blue F_B (Finset.filter_subset _ _) (fun e he => (Finset.mem_filter.mp he).2))
  omega

/-- Unit step upper bound on prefix matchings (Lemma 1(i)). -/
lemma mu_range_step {m : ℕ} (χ : EdgeColoring m) (c : Color) (x : ℕ) :
    mu χ c (Finset.range x) ≤ mu χ c (Finset.range (x + 1)) ∧
    mu χ c (Finset.range (x + 1)) ≤ mu χ c (Finset.range x) + 1 := by
  constructor
  · exact mu_mono χ c (Finset.range_mono (Nat.le_succ x))
  · obtain ⟨M, hM, hcard⟩ := exists_matching_mu χ c (Finset.range (x + 1))
    set M' := M.filter (fun e => e.2 < x)
    set M_x := M.filter (fun e => ¬ (e.2 < x))
    have hM' : IsNonNestedMatching χ c (Finset.range x) M' := by
      refine ⟨fun e he => ?_, (hM.subset (Finset.filter_subset _ _)).2⟩
      have heM := (Finset.mem_filter.mp he).1
      have hlt := (Finset.mem_filter.mp he).2
      obtain ⟨_, _, h12, hcol⟩ := hM.1 e heM
      exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hlt, h12, hcol⟩
    have hM'_card : M'.card ≤ mu χ c (Finset.range x) := card_le_mu hM'
    have hMx_card : M_x.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro e he f hf
      by_contra hne
      have heM := (Finset.mem_filter.mp he).1
      have hfM := (Finset.mem_filter.mp hf).1
      have he2 : e.2 = x := by
        have h1 := Finset.mem_range.mp (hM.1 e heM).2.1
        have h2 := (Finset.mem_filter.mp he).2
        omega
      have hf2 : f.2 = x := by
        have h1 := Finset.mem_range.mp (hM.1 f hfM).2.1
        have h2 := (Finset.mem_filter.mp hf).2
        omega
      exact (hM.2 e heM f hfM hne).2.2.2.1 (by omega)
    have hsum : M'.card + M_x.card = M.card :=
      Finset.card_filter_add_card_filter_not (fun e : ℕ × ℕ => e.2 < x)
    omega

/-! ### Prefix Counts, Interval Differences, and Local Deficits -/

/-- Red prefix matching count `R(x) = μ_R([0, x))`. -/
noncomputable def R_pre {m : ℕ} (χ : EdgeColoring m) (x : ℕ) : ℕ :=
  mu χ .red (Finset.range x)

/-- Blue prefix matching count `B(x) = μ_B([0, x))`. -/
noncomputable def B_pre {m : ℕ} (χ : EdgeColoring m) (x : ℕ) : ℕ :=
  mu χ .blue (Finset.range x)

@[simp] lemma R_pre_zero {m : ℕ} (χ : EdgeColoring m) : R_pre χ 0 = 0 := by
  simp [R_pre, mu_empty]

@[simp] lemma B_pre_zero {m : ℕ} (χ : EdgeColoring m) : B_pre χ 0 = 0 := by
  simp [B_pre, mu_empty]

lemma R_pre_swap {m : ℕ} (χ : EdgeColoring m) (x : ℕ) :
    R_pre χ.swap x = B_pre χ x := by
  simp [R_pre, B_pre, mu_swap]

lemma B_pre_swap {m : ℕ} (χ : EdgeColoring m) (x : ℕ) :
    B_pre χ.swap x = R_pre χ x := by
  simp [R_pre, B_pre, mu_swap]

lemma R_pre_mono {m : ℕ} (χ : EdgeColoring m) {a b : ℕ} (hab : a ≤ b) :
    R_pre χ a ≤ R_pre χ b :=
  mu_mono χ .red (Finset.range_mono hab)

lemma B_pre_mono {m : ℕ} (χ : EdgeColoring m) {a b : ℕ} (hab : a ≤ b) :
    B_pre χ a ≤ B_pre χ b :=
  mu_mono χ .blue (Finset.range_mono hab)

lemma R_pre_step {m : ℕ} (χ : EdgeColoring m) (x : ℕ) :
    R_pre χ x ≤ R_pre χ (x + 1) ∧ R_pre χ (x + 1) ≤ R_pre χ x + 1 :=
  mu_range_step χ .red x

lemma B_pre_step {m : ℕ} (χ : EdgeColoring m) (x : ℕ) :
    B_pre χ x ≤ B_pre χ (x + 1) ∧ B_pre χ (x + 1) ≤ B_pre χ x + 1 :=
  mu_range_step χ .blue x

/-- Interval increment `R(I) = R(b) - R(a)` on `I = [a, b)`. -/
noncomputable def R_int {m : ℕ} (χ : EdgeColoring m) (a b : ℕ) : ℤ :=
  (R_pre χ b : ℤ) - (R_pre χ a : ℤ)

/-- Interval increment `B(I) = B(b) - B(a)` on `I = [a, b)`. -/
noncomputable def B_int {m : ℕ} (χ : EdgeColoring m) (a b : ℕ) : ℤ :=
  (B_pre χ b : ℤ) - (B_pre χ a : ℤ)

/-- Interval imbalance `D(I) = B(I) - R(I)` on `I = [a, b)`. -/
noncomputable def D_int {m : ℕ} (χ : EdgeColoring m) (a b : ℕ) : ℤ :=
  B_int χ a b - R_int χ a b

/-- Prefix local deficit `Δ(I) = 2(R(I) + B(I)) - (b - a)` on `I = [a, b)`. -/
noncomputable def Delta_int {m : ℕ} (χ : EdgeColoring m) (a b : ℕ) : ℤ :=
  2 * (R_int χ a b + B_int χ a b) - ((b : ℤ) - (a : ℤ))

/-- Global deficit `Δ₀ = 2(R(m) + B(m)) - m`. -/
noncomputable def Delta0 {m : ℕ} (χ : EdgeColoring m) : ℤ :=
  Delta_int χ 0 m

lemma Delta0_eq {m : ℕ} (χ : EdgeColoring m) :
    Delta0 χ = 2 * ((R_pre χ m : ℤ) + (B_pre χ m : ℤ)) - (m : ℤ) := by
  simp [Delta0, Delta_int, R_int, B_int]

lemma R_int_swap {m : ℕ} (χ : EdgeColoring m) (a b : ℕ) :
    R_int χ.swap a b = B_int χ a b := by
  simp [R_int, B_int, R_pre_swap]

lemma B_int_swap {m : ℕ} (χ : EdgeColoring m) (a b : ℕ) :
    B_int χ.swap a b = R_int χ a b := by
  simp [R_int, B_int, B_pre_swap]

lemma D_int_swap {m : ℕ} (χ : EdgeColoring m) (a b : ℕ) :
    D_int χ.swap a b = -D_int χ a b := by
  simp [D_int, R_int_swap, B_int_swap]

lemma Delta_int_swap {m : ℕ} (χ : EdgeColoring m) (a b : ℕ) :
    Delta_int χ.swap a b = Delta_int χ a b := by
  simp [Delta_int, R_int_swap, B_int_swap, add_comm]

lemma Delta0_swap {m : ℕ} (χ : EdgeColoring m) :
    Delta0 χ.swap = Delta0 χ :=
  Delta_int_swap χ 0 m

lemma R_int_add {m : ℕ} (χ : EdgeColoring m) (a b c : ℕ) :
    R_int χ a b + R_int χ b c = R_int χ a c := by
  simp [R_int]

lemma B_int_add {m : ℕ} (χ : EdgeColoring m) (a b c : ℕ) :
    B_int χ a b + B_int χ b c = B_int χ a c := by
  simp [B_int]

lemma D_int_add {m : ℕ} (χ : EdgeColoring m) (a b c : ℕ) :
    D_int χ a b + D_int χ b c = D_int χ a c := by
  simp [D_int, R_int, B_int]; ring

lemma Delta_int_add {m : ℕ} (χ : EdgeColoring m) (a b c : ℕ) :
    Delta_int χ a b + Delta_int χ b c = Delta_int χ a c := by
  simp [Delta_int, R_int, B_int]; ring

lemma mu_le_R_int {m : ℕ} (χ : EdgeColoring m) {a b : ℕ} (hab : a ≤ b) :
    (mu χ .red (Finset.Ico a b) : ℤ) ≤ R_int χ a b := by
  have hsep : ∀ x ∈ Finset.range a, ∀ y ∈ Finset.Ico a b, x < y := by
    intro x hx y hy
    rw [Finset.mem_range] at hx
    rw [Finset.mem_Ico] at hy
    omega
  have hunion : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hsup := mu_superadd χ .red hsep
  rw [hunion] at hsup
  simp only [R_int, R_pre]
  omega

lemma mu_le_B_int {m : ℕ} (χ : EdgeColoring m) {a b : ℕ} (hab : a ≤ b) :
    (mu χ .blue (Finset.Ico a b) : ℤ) ≤ B_int χ a b := by
  simpa [R_int_swap, mu_swap] using mu_le_R_int χ.swap hab

lemma Delta_int_ge_neg_one {m : ℕ} (χ : EdgeColoring m) {a b : ℕ} (hab : a ≤ b) :
    -1 ≤ Delta_int χ a b := by
  have hR := mu_le_R_int χ hab
  have hB := mu_le_B_int χ hab
  have hpig := mu_pigeonhole χ a b
  simp only [Delta_int]
  omega

lemma Delta_int_nonneg_of_even {m : ℕ} (χ : EdgeColoring m) {a b : ℕ}
    (hab : a ≤ b) (heven : Even (b - a)) :
    0 ≤ Delta_int χ a b := by
  have hR := mu_le_R_int χ hab
  have hB := mu_le_B_int χ hab
  have hpig := mu_pigeonhole χ a b
  rcases heven with ⟨k, hk⟩
  simp only [Delta_int]
  omega

lemma Delta_int_le_Delta0_add_two {m : ℕ} (χ : EdgeColoring m) {a b : ℕ}
    (_hab : a ≤ b) (hbm : b ≤ m) :
    Delta_int χ a b ≤ Delta0 χ + 2 := by
  have h1 := Delta_int_ge_neg_one χ (Nat.zero_le a)
  have h2 := Delta_int_ge_neg_one χ hbm
  have hsum : Delta_int χ 0 a + Delta_int χ a b + Delta_int χ b m = Delta0 χ := by
    rw [Delta_int_add, Delta_int_add]; rfl
  omega

lemma Delta_int_zero_le_Delta0_add_one {m : ℕ} (χ : EdgeColoring m) {b : ℕ}
    (hbm : b ≤ m) :
    Delta_int χ 0 b ≤ Delta0 χ + 1 := by
  have h2 := Delta_int_ge_neg_one χ hbm
  have hsum : Delta_int χ 0 b + Delta_int χ b m = Delta0 χ := Delta_int_add χ 0 b m
  omega

lemma finset_sort_pairwise_lt (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

end NonNestedRamsey
