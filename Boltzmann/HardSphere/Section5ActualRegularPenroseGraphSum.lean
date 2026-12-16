module

public import Boltzmann.HardSphere.Section5ActualPenroseExpansion

/-!
# The original regular Penrose forest sum as a graph sum

The regular gate is constant on every original Penrose fiber: a selected
forest has small root components exactly when its input graph does. Apply
the existing fiber grouping and signed fiber factorization with this gate.
The resulting graph sum contains only actual interaction indicators and
root-component sizes; it does not depend on the order used to select a tree.
The same finite raw operator has this weight, with no change to the error.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal BigOperators

noncomputable section

private theorem selection_small_iff
    {Cluster Edge Root : Type*} [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root]
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (positive : 1 ≤ Lambda) (G : Finset Edge) :
    data.AllRootComponentsSmall Lambda (data.selection Lambda G) ↔
      data.AllRootComponentsSmall Lambda G := by
  constructor
  · intro small
    have noLarge := data.no_oversized_of_allRootComponentsSmall_selection Lambda G positive small
    intro root
    rw [← data.rootComponent_selection_eq_of_no_oversized Lambda G noLarge root]
    exact small root
  · intro small
    apply data.allRootComponentsSmall_selection_of_no_oversized Lambda G
    intro root large
    exact (Nat.not_le_of_lt (small root)) large.2

private theorem regular_filtered_expansion
    {Cluster Edge Root : Type*} [Fintype Cluster] [Fintype Edge] [Fintype Root]
    [DecidableEq Cluster] [DecidableEq Edge] [LinearOrder Edge] [LinearOrder Root]
    (data : RootedTruncatedPenroseData Cluster Edge Root)
    (Lambda : ℕ) (E : Finset Edge)
    (certificate : data.RootedTruncatedPenroseCertificate Lambda)
    (event : Edge → ℝ) :
    (∑ G ∈ E.powerset, if data.AllRootComponentsSmall Lambda G then
      (-1 : ℝ) ^ G.card * ∏ edge ∈ G, event edge else 0) =
      ∑ forest ∈ certificate.toPenroseMapSpecification.range E,
        if data.AllRootComponentsSmall Lambda forest.1 then
          (((-1 : ℝ) ^ forest.1.card * ∏ edge ∈ forest.1, event edge) *
            ∏ edge ∈ penroseAllowedSet E forest.1
              (data.forbiddenSet E (certificate.regime forest)), (1 - event edge))
        else 0 := by
  let specification := certificate.toPenroseMapSpecification (E := E)
  rw [specification.sum_eq_sum_range_sum_fiber E]
  apply Finset.sum_congr rfl
  intro forest member
  have same (G : Finset Edge)
      (belongs : G ∈ penroseFiber E (specification.selected forest) (specification.forbidden forest)) :
      data.AllRootComponentsSmall Lambda G ↔ data.AllRootComponentsSmall Lambda forest.1 := by
    have conditions := Finset.mem_filter.mp belongs
    have mapped : specification.pi G = forest :=
      (specification.equation520 G conditions.1 forest member).mpr conditions.2
    have selected : data.selection Lambda G = forest.1 :=
      (data.rootedPi_val_of_mem Lambda E conditions.1).symm.trans (congrArg Subtype.val mapped)
    rw [← selected]
    exact (selection_small_iff data Lambda
      (le_trans (by decide : 1 ≤ 2) certificate.two_le_Lambda) G).symm
  by_cases small : data.AllRootComponentsSmall Lambda forest.1
  · rw [ite_eq_left small]
    calc
      _ = ∑ G ∈ penroseFiber E (specification.selected forest) (specification.forbidden forest),
          (-1 : ℝ) ^ G.card * ∏ edge ∈ G, event edge := by
        apply Finset.sum_congr rfl
        intro G belongs
        exact ite_eq_left ((same G belongs).mpr small)
      _ = _ := sum_penroseFiber_factorization E (specification.selected forest)
        (specification.forbidden forest) (specification.selected_subset forest member)
        (specification.selected_disjoint_forbidden forest member) event
  · rw [ite_eq_right small]
    apply Finset.sum_eq_zero
    intro G belongs
    exact ite_eq_right (fun regular => small ((same G belongs).mp regular))

variable {d N ell s : ℕ} (base : Definition55FullOneLayerCMolecule N ell)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : PositiveLayerWidth) (s_le_N : s ≤ N) (two : 2 ≤ Lambda)

/-- The actual graph-side regular weight. Every original component BODY
indicator and every original possible-overlap event is retained. -/
def actualRegularPenroseGraphWeight (initial : Definition51FullConfiguration d N) : ℝ :=
  actualCanonicalComponentIndicatorProduct base hd positive Lambda Gamma tau initial *
    ∑ G ∈ (definition510PossibleOverlapSet base).powerset,
      if (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda G then
        (-1 : ℝ) ^ G.card * ∏ overlap ∈ G,
          definition57PropositionIndicator
            (PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial)
      else 0

/-- The complete original forest sum with its exact regular gate equals
the graph-side weight, pointwise on the original physical input. -/
theorem actualRegularPenroseForestWeight_sum_eq_graphWeight
    (initial : Definition51FullConfiguration d N) :
    (∑ forest ∈ (definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two).toPenroseMapSpecification.range
        (definition510PossibleOverlapSet base),
      if (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda forest.1 then
        actualPenroseForestWeight base hd positive Lambda Gamma tau s_le_N two forest initial else 0) =
      actualRegularPenroseGraphWeight base hd positive Lambda Gamma tau s_le_N initial := by
  unfold actualRegularPenroseGraphWeight
  rw [regular_filtered_expansion (definition510RootedTruncatedPenroseData base s_le_N)
    Lambda (definition510PossibleOverlapSet base)
    (definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two)
    (fun overlap => definition57PropositionIndicator
      (PossibleOverlapInteraction base hd positive Lambda Gamma tau.1 overlap initial))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro forest _
  by_cases small : (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda forest.1
  · simp only [ite_eq_left small]
    rfl
  · simp only [ite_eq_right small, mul_zero]

/-- The same complete regular forest operator is the same raw fiber sum
with the graph-side weight. Existing finite component fibers justify the
only interchange; no density, output identity or integrability premise is
introduced, and no error operator is redefined. -/
theorem actualRegularPenroseForestOperator_sum_eq_graphOperator
    (density : Definition51FullConfiguration d N → ℝ)
    (output : Definition51FullConfiguration d N) :
    (∑ forest ∈ (definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two).toPenroseMapSpecification.range
        (definition510PossibleOverlapSet base),
      if (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda forest.1 then
        actualPenroseForestOperator base hd positive Lambda Gamma tau s_le_N two forest density output else 0) =
      phaseFiberSumReal
        (componentGeometricProductFlow hd positive tau (definition55CanonicalIndexedComponentFamily base) tau.1)
        (fun initial => actualRegularPenroseGraphWeight base hd positive Lambda Gamma tau s_le_N initial * density initial)
        output := by
  let forests := (definition510RootedTruncatedPenroseCertificate base s_le_N Lambda two).toPenroseMapSpecification.range
    (definition510PossibleOverlapSet base)
  let flow := componentGeometricProductFlow hd positive tau (definition55CanonicalIndexedComponentFamily base) tau.1
  let term : Definition510SelectionForest base s_le_N Lambda → Definition51FullConfiguration d N → ℝ := fun forest initial =>
    (if (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda forest.1 then
      actualPenroseForestWeight base hd positive Lambda Gamma tau s_le_N two forest initial else 0) * density initial
  symm
  change (∑' initial : {initial // flow initial = output},
    actualRegularPenroseGraphWeight base hd positive Lambda Gamma tau s_le_N initial.1 * density initial.1) = _
  calc
    _ = ∑' initial : {initial // flow initial = output}, ∑ forest ∈ forests, term forest initial.1 := by
      apply tsum_congr
      intro initial
      rw [← actualRegularPenroseForestWeight_sum_eq_graphWeight base hd positive Lambda Gamma tau s_le_N two initial.1,
        Finset.sum_mul]
    _ = ∑ forest ∈ forests, ∑' initial : {initial // flow initial = output}, term forest initial.1 :=
      componentGeometricProduct_tsum_finset_sum hd positive tau (definition55CanonicalIndexedComponentFamily base)
        forests tau.1 term output
    _ = _ := by
      apply Finset.sum_congr rfl
      intro forest _
      by_cases small : (definition510RootedTruncatedPenroseData base s_le_N).AllRootComponentsSmall Lambda forest.1
      · simp only [term, ite_eq_left small]
        rfl
      · simp only [term, ite_eq_right small, zero_mul, tsum_zero]

end

end Boltzmann.HardSphere.Section5ActualAE.Topological
