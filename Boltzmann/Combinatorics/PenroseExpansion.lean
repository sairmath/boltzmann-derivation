module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic

/-!
# Finite Penrose and inclusion-exclusion expansions

This file isolates the finite algebra used in the Penrose argument of paper
Proposition 5.10.  Equation (5.19) expands a product of noninteraction
factors into a signed sum over all subsets of possible overlaps.  After a
Penrose map fixes a forest `F` and a forbidden set `FB`, equation (5.20)
identifies its fiber with arbitrary subsets of the remaining allowed set.

The results here are purely finite and hold over any commutative ring.  They
do not assume the existence or properties of the paper's later Penrose map.
-/

@[expose] public section

namespace Boltzmann.Combinatorics

open scoped BigOperators

noncomputable section

variable {Edge R : Type*} [DecidableEq Edge] [CommRing R]

/-- The allowed edge set `AL(F) = E \ (F union FB(F))` from the proof of
Proposition 5.10. -/
def penroseAllowedSet (E F forbidden : Finset Edge) : Finset Edge :=
  E \ (F ∪ forbidden)

/-- The residual allowed set `AL'(F)` in equation (5.21), obtained after
removing the edge pairs internal to the discarded C-molecule `M'`.

The concrete Penrose construction must prove that `residualInternal` is a
subset of `AL(F)`.  Once that source-specific fact is available, this
definition makes (5.21) a literal disjoint decomposition rather than an
arbitrary choice of a complement. -/
def penroseAllowedPrime (E F forbidden residualInternal : Finset Edge) :
    Finset Edge :=
  penroseAllowedSet E F forbidden \ residualInternal

/-- Equation (5.21), at the exact finite-set boundary supplied by the
concrete Penrose construction.  The two displayed parts are disjoint by
construction. -/
theorem equation521_allowedSet_decomposition
    (E F forbidden residualInternal : Finset Edge)
    (hresidual :
      residualInternal ⊆ penroseAllowedSet E F forbidden) :
    penroseAllowedSet E F forbidden =
      residualInternal ∪
        penroseAllowedPrime E F forbidden residualInternal := by
  rw [penroseAllowedPrime,
    Finset.union_sdiff_of_subset hresidual]

/-- The two factors in equation (5.21) have no common edge pair. -/
theorem disjoint_residualInternal_penroseAllowedPrime
    (E F forbidden residualInternal : Finset Edge) :
    Disjoint residualInternal
      (penroseAllowedPrime E F forbidden residualInternal) := by
  rw [Finset.disjoint_left]
  intro edge hedgeResidual hedgePrime
  exact (Finset.mem_sdiff.mp hedgePrime).2 hedgeResidual

/-- Equation (5.27): the product over `AL(F)` splits into the product over
`AL'(F)` and the product over edge pairs internal to `M'`.

The order of the two factors follows the printed equation.  Commutativity is
the only algebra used to reverse the order produced by the set union in
(5.21). -/
theorem equation527_allowedProduct_decomposition
    (E F forbidden residualInternal : Finset Edge)
    (hresidual :
      residualInternal ⊆ penroseAllowedSet E F forbidden)
    (event : Edge → R) :
    (∏ edge ∈ penroseAllowedSet E F forbidden, (1 - event edge)) =
      (∏ edge ∈ penroseAllowedPrime E F forbidden residualInternal,
          (1 - event edge)) *
        ∏ edge ∈ residualInternal, (1 - event edge) := by
  rw [equation521_allowedSet_decomposition E F forbidden
    residualInternal hresidual]
  rw [Finset.prod_union
    (disjoint_residualInternal_penroseAllowedPrime E F forbidden
      residualInternal)]
  exact mul_comm _ _

/-- The real indicator used in the pointwise estimate following equation
(5.31). -/
noncomputable def penroseEventIndicator (event : Prop) : ℝ :=
  by
    classical
    exact if event then 1 else 0

@[simp]
theorem penroseEventIndicator_eq_one_iff (event : Prop) :
    penroseEventIndicator event = 1 ↔ event := by
  classical
  simp [penroseEventIndicator]

@[simp]
theorem penroseEventIndicator_eq_zero_iff (event : Prop) :
    penroseEventIndicator event = 0 ↔ ¬ event := by
  classical
  simp [penroseEventIndicator]

omit [DecidableEq Edge] in
/-- The elementary pointwise inequality used by the paper to derive (5.13)
from the artificial product in (5.29):

`|prod_e (1 - 1_e) - 1| <= sum_e 1_e`.

It is proved for the literal zero-one indicators, so no unprinted analytic
hypothesis is introduced. -/
theorem penrose_indicatorProduct_sub_one_le_sum
    (A : Finset Edge) (event : Edge → Prop) :
    |(∏ edge ∈ A,
        (1 - penroseEventIndicator (event edge))) - 1| ≤
      ∑ edge ∈ A, penroseEventIndicator (event edge) := by
  classical
  by_cases hnone : ∀ edge ∈ A, ¬ event edge
  · have hproduct :
        (∏ edge ∈ A,
          (1 - penroseEventIndicator (event edge))) = 1 := by
      apply Finset.prod_eq_one
      intro edge hedge
      simp [penroseEventIndicator, hnone edge hedge]
    have hsum :
        (∑ edge ∈ A, penroseEventIndicator (event edge)) = 0 := by
      apply Finset.sum_eq_zero
      intro edge hedge
      simp [penroseEventIndicator, hnone edge hedge]
    rw [hproduct, hsum]
    norm_num
  · push Not at hnone
    rcases hnone with ⟨edge, hedge, hevent⟩
    have hproduct :
        (∏ current ∈ A,
          (1 - penroseEventIndicator (event current))) = 0 := by
      apply Finset.prod_eq_zero hedge
      simp [penroseEventIndicator, hevent]
    rw [hproduct]
    norm_num
    calc
      1 = penroseEventIndicator (event edge) := by
        simp [penroseEventIndicator, hevent]
      _ ≤ ∑ current ∈ A,
          penroseEventIndicator (event current) := by
        apply Finset.single_le_sum
          (f := fun current ↦ penroseEventIndicator (event current))
          (s := A) (a := edge)
        · intro current _
          simp only [penroseEventIndicator]
          split <;> norm_num
        · exact hedge

/-- The family of subsets described by equation (5.20): every member
contains `F` and avoids the forbidden set. -/
def penroseFiber (E F forbidden : Finset Edge) : Finset (Finset Edge) :=
  E.powerset.filter fun G ↦ F ⊆ G ∧ Disjoint forbidden G

/-- Equation (5.19), in its exact finite algebraic form. -/
theorem equation519_inclusionExclusion
    (E : Finset Edge) (event : Edge → R) :
  ∏ edge ∈ E, (1 - event edge) =
      ∑ G ∈ E.powerset,
        (-1 : R) ^ G.card * ∏ edge ∈ G, event edge := by
  simpa only [Finset.prod_const_one, one_pow, one_mul, mul_one] using
    (Finset.prod_sub (fun _ : Edge ↦ (1 : R)) event E)

/-- Every allowed edge belongs to the ambient edge set. -/
theorem penroseAllowedSet_subset
    (E F forbidden : Finset Edge) :
    penroseAllowedSet E F forbidden ⊆ E := by
  exact Finset.sdiff_subset

/-- The forest set and its allowed complement are disjoint. -/
theorem disjoint_left_penroseAllowedSet
    (E F forbidden : Finset Edge) :
    Disjoint F (penroseAllowedSet E F forbidden) := by
  rw [Finset.disjoint_left]
  intro edge hedgeF hedgeAllowed
  have hnotUnion := (Finset.mem_sdiff.mp hedgeAllowed).2
  exact hnotUnion (Finset.mem_union_left forbidden hedgeF)

/-- The forbidden set and the allowed set are disjoint. -/
theorem disjoint_forbidden_penroseAllowedSet
    (E F forbidden : Finset Edge) :
    Disjoint forbidden (penroseAllowedSet E F forbidden) := by
  rw [Finset.disjoint_left]
  intro edge hedgeForbidden hedgeAllowed
  have hnotUnion := (Finset.mem_sdiff.mp hedgeAllowed).2
  exact hnotUnion (Finset.mem_union_right F hedgeForbidden)

/-- Under the hypotheses printed in (5.20), removing `F` from a fiber member
leaves an arbitrary subset of `AL(F)`. -/
theorem sdiff_left_subset_penroseAllowedSet
    {E F forbidden G : Finset Edge}
    (hG : G ⊆ E) (havoids : Disjoint forbidden G) :
    G \ F ⊆ penroseAllowedSet E F forbidden := by
  intro edge hedge
  have hedgeG : edge ∈ G := (Finset.mem_sdiff.mp hedge).1
  have hedgeNotF : edge ∉ F := (Finset.mem_sdiff.mp hedge).2
  have hedgeE : edge ∈ E := hG hedgeG
  have hedgeNotForbidden : edge ∉ forbidden := by
    intro hedgeForbidden
    exact (Finset.disjoint_left.mp havoids) hedgeForbidden hedgeG
  exact Finset.mem_sdiff.mpr ⟨hedgeE, by
    intro hedgeUnion
    rcases Finset.mem_union.mp hedgeUnion with hedgeF | hedgeForbidden
    · exact hedgeNotF hedgeF
    · exact hedgeNotForbidden hedgeForbidden⟩

/-- Exact set reconstruction used in the reverse direction of (5.20). -/
theorem union_sdiff_eq_of_subset
    {F G : Finset Edge} (hcontains : F ⊆ G) :
    F ∪ (G \ F) = G := by
  ext edge
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (hedgeF | ⟨hedgeG, _⟩)
    · exact hcontains hedgeF
    · exact hedgeG
  · intro hedgeG
    by_cases hedgeF : edge ∈ F
    · exact Or.inl hedgeF
    · exact Or.inr ⟨hedgeG, hedgeF⟩

/-- Equation (5.20) as an exact membership equivalence.  The right side is
the unique representation `G = F union H` with `H subset AL(F)`. -/
theorem mem_penroseFiber_iff_existsUnique_allowed
    {E F forbidden G : Finset Edge}
    (hF : F ⊆ E) (hdisjoint : Disjoint F forbidden) :
    G ∈ penroseFiber E F forbidden ↔
      ∃! H : Finset Edge,
        H ⊆ penroseAllowedSet E F forbidden ∧ G = F ∪ H := by
  constructor
  · intro hmem
    have hfiltered := Finset.mem_filter.mp hmem
    have hG : G ⊆ E := Finset.mem_powerset.mp hfiltered.1
    have hcontains : F ⊆ G := hfiltered.2.1
    have havoids : Disjoint forbidden G := hfiltered.2.2
    refine ⟨G \ F, ⟨sdiff_left_subset_penroseAllowedSet
      hG havoids, (union_sdiff_eq_of_subset hcontains).symm⟩, ?_⟩
    intro H hH
    have hHDisjoint : Disjoint F H :=
      (disjoint_left_penroseAllowedSet E F forbidden).mono_right hH.1
    have hrecover : G \ F = H := by
      rw [hH.2, Finset.union_sdiff_left,
        Finset.sdiff_eq_self_of_disjoint hHDisjoint.symm]
    exact hrecover.symm
  · rintro ⟨H, ⟨hHAllowed, rfl⟩, _⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
    · exact Finset.union_subset hF
        (hHAllowed.trans (penroseAllowedSet_subset E F forbidden))
    · exact Finset.subset_union_left
    · exact Finset.disjoint_union_right.mpr ⟨hdisjoint.symm,
        (disjoint_forbidden_penroseAllowedSet E F forbidden).mono_right
          hHAllowed⟩

/-- Union with `F` is injective on subsets of the allowed set. -/
theorem union_left_injective_on_allowed
    (E F forbidden : Finset Edge) :
    Set.InjOn (fun H : Finset Edge ↦ F ∪ H)
      {H | H ⊆ penroseAllowedSet E F forbidden} := by
  intro first hfirst second hsecond heq
  have hfirstDisjoint : Disjoint F first :=
    (disjoint_left_penroseAllowedSet E F forbidden).mono_right hfirst
  have hsecondDisjoint : Disjoint F second :=
    (disjoint_left_penroseAllowedSet E F forbidden).mono_right hsecond
  have hs := congrArg (fun G : Finset Edge ↦ G \ F) heq
  rw [Finset.union_sdiff_left,
    Finset.sdiff_eq_self_of_disjoint hfirstDisjoint.symm,
    Finset.union_sdiff_left,
    Finset.sdiff_eq_self_of_disjoint hsecondDisjoint.symm] at hs
  exact hs

/-- Cardinality and product factorization for adjoining an allowed subset to
the fixed forest `F`. -/
theorem signedWeight_union_allowed
    (E F forbidden H : Finset Edge)
    (hH : H ⊆ penroseAllowedSet E F forbidden)
    (event : Edge → R) :
    (-1 : R) ^ (F ∪ H).card * ∏ edge ∈ F ∪ H, event edge =
      ((-1 : R) ^ F.card * ∏ edge ∈ F, event edge) *
        ((-1 : R) ^ H.card * ∏ edge ∈ H, event edge) := by
  have hdisjoint : Disjoint F H :=
    (disjoint_left_penroseAllowedSet E F forbidden).mono_right hH
  rw [Finset.card_union_of_disjoint hdisjoint, pow_add,
    Finset.prod_union hdisjoint]
  ac_rfl

/-- The signed sum over arbitrary allowed additions factorizes into the
fixed forest weight times the product of noninteraction factors. -/
theorem sum_allowed_signedWeight_factorization
    (E F forbidden : Finset Edge) (event : Edge → R) :
    (∑ H ∈ (penroseAllowedSet E F forbidden).powerset,
        (-1 : R) ^ (F ∪ H).card * ∏ edge ∈ F ∪ H, event edge) =
      ((-1 : R) ^ F.card * ∏ edge ∈ F, event edge) *
        ∏ edge ∈ penroseAllowedSet E F forbidden,
          (1 - event edge) := by
  rw [equation519_inclusionExclusion]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H hH
  exact signedWeight_union_allowed E F forbidden H
    (Finset.mem_powerset.mp hH) event

/-- Fiber form of the Penrose factorization following equations
(5.20)--(5.21). -/
theorem sum_penroseFiber_factorization
    (E F forbidden : Finset Edge) (hF : F ⊆ E)
    (hdisjoint : Disjoint F forbidden) (event : Edge → R) :
    (∑ G ∈ penroseFiber E F forbidden,
        (-1 : R) ^ G.card * ∏ edge ∈ G, event edge) =
      ((-1 : R) ^ F.card * ∏ edge ∈ F, event edge) *
        ∏ edge ∈ penroseAllowedSet E F forbidden,
          (1 - event edge) := by
  rw [← sum_allowed_signedWeight_factorization E F forbidden event]
  classical
  symm
  exact Finset.sum_bij
      (s := (penroseAllowedSet E F forbidden).powerset)
      (t := penroseFiber E F forbidden)
      (f := fun H ↦
        (-1 : R) ^ (F ∪ H).card * ∏ edge ∈ F ∪ H, event edge)
      (g := fun G ↦
        (-1 : R) ^ G.card * ∏ edge ∈ G, event edge)
      (fun H _ ↦ F ∪ H)
      (fun H hH ↦ by
        rw [mem_penroseFiber_iff_existsUnique_allowed hF hdisjoint]
        refine ⟨H, ⟨Finset.mem_powerset.mp hH, rfl⟩, ?_⟩
        intro other hother
        exact union_left_injective_on_allowed E F forbidden
          hother.1 (Finset.mem_powerset.mp hH) hother.2.symm)
      (fun first hfirst second hsecond heq ↦
        union_left_injective_on_allowed E F forbidden
          (Finset.mem_powerset.mp hfirst) (Finset.mem_powerset.mp hsecond) heq)
      (fun G hG ↦ by
        rw [mem_penroseFiber_iff_existsUnique_allowed hF hdisjoint] at hG
        rcases hG with ⟨H, hH, _⟩
        exact ⟨H, Finset.mem_powerset.mpr hH.1, hH.2.symm⟩)
      (fun _ _ ↦ rfl)

/-! ## Abstract Penrose maps and equation (5.23) -/

/-- The exact finite information about the Penrose map used in proof parts
1--3 of Proposition 5.10.

The source constructs `pi` only later, in proof part 4.  Before that
construction, the algebra uses precisely: the range of `pi`; a selected set
`F`; a forbidden set `FB(F)`; equation (5.20), identifying the fibers; and
the disjointness/subset facts needed to form `AL(F)`. -/
structure PenroseMapSpecification
    (E : Finset Edge) (Forest : Type*) [DecidableEq Forest] where
  pi : Finset Edge → Forest
  selected : Forest → Finset Edge
  forbidden : Forest → Finset Edge
  selected_subset : ∀ F ∈ E.powerset.image pi, selected F ⊆ E
  selected_disjoint_forbidden : ∀ F ∈ E.powerset.image pi,
    Disjoint (selected F) (forbidden F)
  equation520 : ∀ G ∈ E.powerset, ∀ F ∈ E.powerset.image pi,
    pi G = F ↔ selected F ⊆ G ∧ Disjoint (forbidden F) G

namespace PenroseMapSpecification

variable {Forest : Type*} [DecidableEq Forest]

/-- The finite range of the Penrose map on `2^E`. -/
def range (E : Finset Edge)
    (specification : PenroseMapSpecification E Forest) : Finset Forest :=
  E.powerset.image specification.pi

omit [DecidableEq Edge] in
/-- Every subset of `E` maps into the displayed range. -/
theorem pi_mem_range (E : Finset Edge)
    (specification : PenroseMapSpecification E Forest)
    {G : Finset Edge} (hG : G ∈ E.powerset) :
    specification.pi G ∈ specification.range E :=
  Finset.mem_image.mpr ⟨G, hG, rfl⟩

/-- Equation (5.20) identifies a literal `pi`-fiber with the previously
defined forest/forbidden fiber. -/
theorem filter_pi_eq
    (E : Finset Edge)
    (specification : PenroseMapSpecification E Forest)
    (F : Forest) (hF : F ∈ specification.range E) :
    E.powerset.filter (fun G ↦ specification.pi G = F) =
      penroseFiber E (specification.selected F)
        (specification.forbidden F) := by
  ext G
  simp only [Finset.mem_filter, penroseFiber]
  constructor
  · rintro ⟨hG, hpi⟩
    exact ⟨hG, (specification.equation520 G hG F hF).mp hpi⟩
  · rintro ⟨hG, hselected, havoids⟩
    exact ⟨hG, (specification.equation520 G hG F hF).mpr
      ⟨hselected, havoids⟩⟩

/-- A finite sum over `2^E` can be regrouped exactly into the fibers of the
Penrose map.  No injectivity or surjectivity beyond the literal range is
assumed. -/
theorem sum_eq_sum_range_sum_fiber
    (E : Finset Edge)
    (specification : PenroseMapSpecification E Forest)
    (weight : Finset Edge → R) :
    (∑ G ∈ E.powerset, weight G) =
      ∑ F ∈ specification.range E,
        ∑ G ∈ penroseFiber E (specification.selected F)
          (specification.forbidden F), weight G := by
  have hfiber := Finset.sum_fiberwise_eq_sum_filter
    E.powerset (specification.range E) specification.pi weight
  have hfilter :
      E.powerset.filter (fun G ↦
        specification.pi G ∈ specification.range E) = E.powerset := by
    apply Finset.filter_eq_self.mpr
    intro G hG
    exact specification.pi_mem_range E hG
  rw [hfilter] at hfiber
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro F hF
  rw [specification.filter_pi_eq E F hF]

/-- Equation (5.23): inclusion-exclusion grouped by a Penrose map and
factorized using its forbidden/allowed description (5.20).

This theorem is the complete finite algebra used before the paper constructs
its particular forest-selection algorithm. -/
theorem equation523_groupedPenroseExpansion
    (E : Finset Edge)
    (specification : PenroseMapSpecification E Forest)
    (event : Edge → R) :
    (∏ edge ∈ E, (1 - event edge)) =
      ∑ F ∈ specification.range E,
        (((-1 : R) ^ (specification.selected F).card *
            ∏ edge ∈ specification.selected F, event edge) *
          ∏ edge ∈ penroseAllowedSet E (specification.selected F)
            (specification.forbidden F), (1 - event edge)) := by
  rw [equation519_inclusionExclusion]
  rw [specification.sum_eq_sum_range_sum_fiber E]
  apply Finset.sum_congr rfl
  intro F hF
  exact sum_penroseFiber_factorization E (specification.selected F)
    (specification.forbidden F)
    (specification.selected_subset F hF)
    (specification.selected_disjoint_forbidden F hF) event

end PenroseMapSpecification

end

end Boltzmann.Combinatorics
