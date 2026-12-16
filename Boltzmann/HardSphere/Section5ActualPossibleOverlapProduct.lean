module

public import Boltzmann.HardSphere.Section5CanonicalPossibleOverlapInteractions
public import Boltzmann.HardSphere.Section5ActualComponentEdgeProduct

/-!
# The full actual possible-overlap product

The complete original possible-overlap carrier detects every interaction
between canonical component edges. Actual (5.9) therefore identifies its
complement product, on component BODY support, with the original no-cross
conditions. All original component indicators remain present.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)

/-- The original component BODY indicators, retaining all canonical
complete components and the paper's single component-family indexing. -/
def actualCanonicalComponentIndicatorProduct (initial : Definition51FullConfiguration d N) : ℝ :=
  ∏ index : Definition55ComponentLabel (definition55AmbientComponentCount base),
    if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
      ((definition55CanonicalIndexedComponentFamily base).component index) initial then (1 : ℝ) else 0

/-- The COMPLETE original possible-overlap product, multiplied by all
component indicators; off component support its value is zero. -/
def actualPossibleOverlapWeight (initial : Definition51FullConfiguration d N) : ℝ :=
  actualCanonicalComponentIndicatorProduct base hd positive Lambda Gamma tau initial *
    ∏ overlap ∈ definition510PossibleOverlapSet base,
      possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau.1 overlap initial

/-- Original ordered component conditions are exactly simultaneous BODY
support and absence of every ORIGINAL possible-overlap interaction, on one
original input conull set. No edge coverage or correspondence is assumed. -/
theorem ae_orderedConditions_iff_noPossibleOverlapInteraction :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      orderedComponentConditions hd positive Lambda Gamma (definition55CanonicalIndexedComponentFamily base)
          tau.1 initial ↔
        (∀ index : Definition55ComponentLabel (definition55AmbientComponentCount base),
          actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
            ((definition55CanonicalIndexedComponentFamily base).component index) initial) ∧
        ∀ overlap : Definition510PossibleOverlap base,
          ¬ PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial := by
  let family := definition55CanonicalIndexedComponentFamily base
  have pairs : ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ first second (different : first ≠ second),
        ∀ context : EdgeContext hd positive Lambda Gamma tau.1 (family.pair first second different) initial,
          NoCrossCollision hd positive Lambda Gamma tau.1 (family.pair first second different) initial ↔
            ∀ firstEdge secondEdge, EdgeNoninteraction context firstEdge secondEdge := by
    apply ae_all_iff.mpr
    intro first
    apply ae_all_iff.mpr
    intro second
    by_cases different : first ≠ second
    · filter_upwards [ae_noCrossCollision_iff_all_edgeNoninteractions hd positive Lambda Gamma tau.1
        (family.pair first second different)] with initial equivalent
      intro _ context
      exact equivalent context
    · exact Filter.Eventually.of_forall (fun _ impossible => (different impossible).elim)
  filter_upwards [pairs] with initial pairEvents
  constructor
  · intro supported
    have allPairs := (componentConditions_iff_ordered hd positive Lambda Gamma family tau.1 initial).mpr supported
    refine ⟨supported.1, ?_⟩
    intro overlap active
    obtain ⟨first, second, different, context, firstEdge, secondEdge, interaction⟩ :=
      (exists_componentEdgeInteraction_iff_exists_possibleOverlap base hd positive Lambda Gamma tau.1 initial).mpr
        ⟨overlap, active⟩
    exact interaction ((pairEvents first second different context).mp
      (allPairs.2 first second different) firstEdge secondEdge)
  · rintro ⟨events, absent⟩
    refine ⟨events, ?_⟩
    intro first second ordered
    let context : EdgeContext hd positive Lambda Gamma tau.1
        (family.pair first second (ne_of_lt ordered)) initial :=
      ⟨Classical.choice (events first), Classical.choice (events second)⟩
    apply (pairEvents first second (ne_of_lt ordered) context).mpr
    intro firstEdge secondEdge
    by_contra interaction
    obtain ⟨overlap, active⟩ :=
      (exists_componentEdgeInteraction_iff_exists_possibleOverlap base hd positive Lambda Gamma tau.1 initial).mp
        ⟨first, second, ne_of_lt ordered, context, firstEdge, secondEdge, interaction⟩
    exact absent overlap active

private theorem possibleOverlapWeight_eq_indicator (initial : Definition51FullConfiguration d N) :
    actualPossibleOverlapWeight base hd positive Lambda Gamma tau initial =
      if ((∀ index : Definition55ComponentLabel (definition55AmbientComponentCount base),
          actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
            ((definition55CanonicalIndexedComponentFamily base).component index) initial) ∧
        ∀ overlap : Definition510PossibleOverlap base,
          ¬ PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial) then 1 else 0 := by
  have factor (overlap : Definition510PossibleOverlap base) :
      possibleOverlapNoninteractionFactor base hd positive Lambda Gamma tau.1 overlap initial =
        if ¬ PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial then (1 : ℝ) else 0 := by
    by_cases active : PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial
    · simp only [possibleOverlapNoninteractionFactor, definition57PropositionIndicator, ite_eq_left active,
        ite_eq_right (not_not_intro active), sub_self]
    · simp only [possibleOverlapNoninteractionFactor, definition57PropositionIndicator, ite_eq_right active,
        ite_eq_left active, sub_zero]
  unfold actualPossibleOverlapWeight actualCanonicalComponentIndicatorProduct
  simp only [definition510PossibleOverlapSet, factor,
    definition55_finiteIndicatorProduct_eq_indicator_forall]
  by_cases components : ∀ index : Definition55ComponentLabel (definition55AmbientComponentCount base),
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
        ((definition55CanonicalIndexedComponentFamily base).component index) initial
  · by_cases overlaps : ∀ overlap : Definition510PossibleOverlap base,
        ¬ PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial
    · rw [ite_eq_left components, ite_eq_left overlaps, ite_eq_left ⟨components, overlaps⟩, one_mul]
    · rw [ite_eq_left components, ite_eq_right overlaps, ite_eq_right (fun both => overlaps both.2), one_mul]
  · rw [ite_eq_right components, zero_mul]
    rw [ite_eq_right (fun both => components both.1)]

/-- The COMPLETE original (5.6) edge weight is the SAME original E-product
used by the existing Penrose theorem, including component support and all
neutral off-support possible-overlap factors. -/
theorem ae_actualComponentEdgeWeight_eq_possibleOverlapWeight :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualComponentEdgeWeight hd positive Lambda Gamma tau
          (definition55CanonicalIndexedComponentFamily base) initial =
        actualPossibleOverlapWeight base hd positive Lambda Gamma tau initial := by
  filter_upwards [ae_actualComponentEdgeWeight_eq_conditionsIndicator hd positive Lambda Gamma tau
      (definition55CanonicalIndexedComponentFamily base),
    ae_orderedConditions_iff_noPossibleOverlapInteraction base hd positive Lambda Gamma tau]
    with initial weight equivalent
  rw [weight, possibleOverlapWeight_eq_indicator]
  by_cases supported : orderedComponentConditions hd positive Lambda Gamma
      (definition55CanonicalIndexedComponentFamily base) tau.1 initial
  · rw [ite_eq_left supported, ite_eq_left (equivalent.mp supported)]
  · rw [ite_eq_right supported, ite_eq_right (mt equivalent.mpr supported)]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
