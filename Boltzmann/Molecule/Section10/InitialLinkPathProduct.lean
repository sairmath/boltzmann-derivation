module

public import Boltzmann.Molecule.Section10.InitialLinkPath
public import Boltzmann.Molecule.Section10.InitialLinkGroupedOrder
public import Boltzmann.Molecule.Section10.InitialLinkProductAccounting
public import Boltzmann.Molecule.Section10.InitialLinkReplacementRelabel

/-!
# The actual grouped path product in Proposition 10.1

Source: the last paragraph of the proof on printed page 96. Every new
unordered pair is reindexed by its unique forward consecutive step. The
constructed component-sorted enumeration has at most k−1 component exits.
Consequently its actual relaxed pair product is at least the ORIGINAL far
factor to that power. All new equality-boundary choices are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open scoped BigOperators

noncomputable section

attribute [local instance] Classical.decEq Classical.propDecidable

abbrev InitialLinkPathStep (n : ℕ) :=
  {first : Fin n // first ∈ Finset.univ.filter (fun first : Fin n => first.val + 1 < n)}

def initialLinkPathNext {n : ℕ} (step : InitialLinkPathStep n) : Fin n :=
  ⟨step.1.val + 1, (Finset.mem_filter.mp step.2).2⟩

def initialLinkPathStepPair {n : ℕ} (step : InitialLinkPathStep n) : Sym2 (Fin n) :=
  Sym2.mk step.1 (initialLinkPathNext step)

theorem initialLinkPathStepPair_injective {n : ℕ} :
    Function.Injective (initialLinkPathStepPair (n := n)) := by
  intro first second equal
  rcases Sym2.eq_iff.mp equal with same | swap
  · exact Subtype.ext same.1
  · have left := congrArg Fin.val swap.1
    have right := congrArg Fin.val swap.2
    simp only [initialLinkPathNext] at left right
    omega

theorem initialLinkPathPairs_eq_step_image (n : ℕ) :
    initialLinkPathPairs n =
      (Finset.univ : Finset (InitialLinkPathStep n)).image initialLinkPathStepPair := by
  unfold initialLinkPathPairs
  rw [Finset.univ_eq_attach]
  rfl

theorem initialLinkPath_prod_eq_steps {n : ℕ} (factor : Sym2 (Fin n) → ℝ) :
    (∏ pair ∈ initialLinkPathPairs n, factor pair) =
      ∏ step : InitialLinkPathStep n, factor (initialLinkPathStepPair step) := by
  rw [initialLinkPathPairs_eq_step_image,
    Finset.prod_image initialLinkPathStepPair_injective.injOn]

theorem initialLinkPath_crossing_count {n k : ℕ}
    (component : Fin n → Fin k) (ordered : Monotone component) :
    (Finset.univ.filter (fun step : InitialLinkPathStep n =>
      component step.1 ≠ component (initialLinkPathNext step))).card ≤ k - 1 := by
  let crossings := Finset.univ.filter (fun step : InitialLinkPathStep n =>
    component step.1 ≠ component (initialLinkPathNext step))
  have image : crossings.image Subtype.val = initialLinkOrderExits component := by
    ext first
    simp only [crossings, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, initialLinkOrderExits]
    constructor
    · rintro ⟨step, differs, rfl⟩
      exact ⟨(Finset.mem_filter.mp step.2).2, differs⟩
    · rintro ⟨bound, differs⟩
      exact ⟨⟨first, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bound⟩⟩, differs, rfl⟩
  have equalCount : crossings.card = (initialLinkOrderExits component).card := by
    rw [← image, Finset.card_image_of_injective _ Subtype.val_injective]
  exact equalCount ▸ initialLinkOrderExits_card_le component ordered

/-- A genuine path ordered by close-component labels pays at most k−1
far factors. Boundary conventions on all new edges remain arbitrary. -/
theorem initialLinkPath_product_ge_component_pow
    {n k d : ℕ} {X : Type*} [PseudoMetricSpace X]
    (position : Fin n → X) (component : Fin n → Fin k)
    (ordered : Monotone component)
    (boundary : Sym2 (Fin n) → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (close : ∀ first second, component first = component second →
      dist (position first) (position second) < initialLinkRelaxedThreshold d epsilon) :
    initialLinkFarFactor d epsilon ^ (k - 1) ≤
      ∏ step : InitialLinkPathStep n,
        initialLinkRelaxedFactor (boundary (initialLinkPathStepPair step)) d epsilon
          (dist (position step.1) (position (initialLinkPathNext step))) := by
  let crossings := Finset.univ.filter (fun step : InitialLinkPathStep n =>
    component step.1 ≠ component (initialLinkPathNext step))
  have bound : crossings.card ≤ k - 1 := initialLinkPath_crossing_count component ordered
  have pointwise := initialLinkRelaxedProduct_ge_crossing_pow
    (fun step => boundary (initialLinkPathStepPair step)) d epsilon
    (fun step => dist (position step.1) (position (initialLinkPathNext step)))
    crossings positive small (by
      intro step outside
      have same : component step.1 = component (initialLinkPathNext step) := by
        simpa only [crossings, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using outside
      exact close _ _ same)
  exact (pow_le_pow_of_le_one (initialLinkFarFactor_pos positive).le
    (Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le) bound).trans pointwise

def initialLinkPairDistance {V X : Type*} [PseudoMetricSpace X]
    (position : V → X) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun first second => dist (position first) (position second),
    fun _ _ => dist_comm _ _⟩

theorem exists_initialLinkGroupedPath_product_bound
    {V X : Type*} [Fintype V] [PseudoMetricSpace X]
    {k d : ℕ} (large : 2 ≤ Fintype.card V)
    (position : V → X) (component : V → Fin k)
    (boundary : Sym2 V → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (close : ∀ first second, component first = component second →
      dist (position first) (position second) < initialLinkRelaxedThreshold d epsilon) :
    ∃ order : Fin (Fintype.card V) ≃ V,
      Monotone (component ∘ order) ∧
      initialLinkFarFactor d epsilon ^ (k - 1) ≤
        ∏ pair ∈ ((initialLinkPathReplacement large).relabel order).pairs,
          initialLinkRelaxedFactor (boundary pair) d epsilon (initialLinkPairDistance position pair) := by
  obtain ⟨order, ordered⟩ := exists_initialLinkGroupedEnumeration component
  refine ⟨order, ordered, ?_⟩
  change _ ≤ ∏ pair ∈ (initialLinkPathPairs _).image (Sym2.map order), _
  rw [Finset.prod_image (Sym2.map.injective order.injective).injOn,
    initialLinkPath_prod_eq_steps]
  exact initialLinkPath_product_ge_component_pow
    (position ∘ order) (component ∘ order) ordered
    (boundary ∘ Sym2.map order) positive small (fun first second same => close _ _ same)

end

end Boltzmann.Molecule.Section10
