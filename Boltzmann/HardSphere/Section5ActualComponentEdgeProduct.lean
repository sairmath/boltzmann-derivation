module

public import Boltzmann.HardSphere.Section5ActualLemma56
public import Boltzmann.HardSphere.Section5TopologicalPairNoninteraction

/-!
# The complete actual edge weight in equation (5.6)

The original component indicators and every original strict-pair edge
factor are evaluated using genuine BODY witnesses. The weight is zero
off component support. The proved (5.5) identifies this full weight with
the original conditions, and actual null images transfer that identity
to every geometric output fiber before all densities are quantified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell k : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (Lambda Gamma : ℕ) (tau : PositiveLayerWidth)
  {ambient : Definition55FullOneLayerCMolecule N ell}
  (family : Definition55IndexedComponentFamily (k := k)
    (Definition55ExactComponentRealization N ell) ambient)

private def componentPairContext (initial : Definition51FullConfiguration d N)
    (events : ∀ index : Definition55ComponentLabel k,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 (family.component index) initial)
    (pair : Definition55StrictComponentPair k) :
    EdgeContext hd positive Lambda Gamma tau.1
      (family.pair pair.first pair.second pair.first_ne_second) initial :=
  ⟨Classical.choice (events pair.first), Classical.choice (events pair.second)⟩

/-- The literal component-indicator and complete original edge product of
(5.6), with the original zero extension off simultaneous BODY support.
The strict component pairs are counted once; no component permutation is
an additional summation index. -/
def actualComponentEdgeWeight (initial : Definition51FullConfiguration d N) : ℝ :=
  if events : ∀ index : Definition55ComponentLabel k,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 (family.component index) initial then
    (∏ index : Definition55ComponentLabel k,
      if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1
        (family.component index) initial then (1 : ℝ) else 0) *
      ∏ pair : Definition55StrictComponentPair k,
        ∏ firstEdge : (family.component pair.first).data.incidence.Edge,
          ∏ secondEdge : (family.component pair.second).data.incidence.Edge,
            if EdgeNoninteraction (componentPairContext hd positive Lambda Gamma tau family initial events pair)
              firstEdge secondEdge then (1 : ℝ) else 0
  else 0

/-- The already proved actual (5.5) identifies the FULL printed weight
with the actual support of Lemma 5.6 on one original input conull set. -/
theorem ae_actualComponentEdgeWeight_eq_conditionsIndicator :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      actualComponentEdgeWeight hd positive Lambda Gamma tau family initial =
        if orderedComponentConditions hd positive Lambda Gamma family tau.1 initial then 1 else 0 := by
  have pairs := ae_all_iff.mpr (fun pair : Definition55StrictComponentPair k =>
    ae_noCrossCollision_indicator_eq_edgeProduct hd positive Lambda Gamma tau.1
      (family.pair pair.first pair.second pair.first_ne_second))
  filter_upwards [pairs] with initial pairProducts
  by_cases events : ∀ index : Definition55ComponentLabel k,
      actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 (family.component index) initial
  · rw [actualComponentEdgeWeight, dite_eq_left events]
    simp only [events, ite_true, Finset.prod_const_one, one_mul]
    have products : (∏ pair : Definition55StrictComponentPair k,
        ∏ firstEdge : (family.component pair.first).data.incidence.Edge,
          ∏ secondEdge : (family.component pair.second).data.incidence.Edge,
            if EdgeNoninteraction (componentPairContext hd positive Lambda Gamma tau family initial events pair)
              firstEdge secondEdge then (1 : ℝ) else 0) =
        ∏ pair : Definition55StrictComponentPair k,
          if NoCrossCollision hd positive Lambda Gamma tau.1
            (family.pair pair.first pair.second pair.first_ne_second) initial then (1 : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro pair _
      exact (pairProducts pair (componentPairContext hd positive Lambda Gamma tau family initial events pair)).symm
    rw [products, definition55_finiteIndicatorProduct_eq_indicator_forall]
    have equivalent : (∀ pair : Definition55StrictComponentPair k,
        NoCrossCollision hd positive Lambda Gamma tau.1
          (family.pair pair.first pair.second pair.first_ne_second) initial) ↔
        orderedComponentConditions hd positive Lambda Gamma family tau.1 initial := by
      constructor
      · intro allPairs
        exact ⟨events, fun first second ordered => allPairs ⟨(first, second), ordered⟩⟩
      · intro conditions pair
        exact conditions.2 pair.first pair.second pair.2
    by_cases supported : orderedComponentConditions hd positive Lambda Gamma family tau.1 initial
    · rw [ite_eq_left (equivalent.mpr supported), ite_eq_left supported]
    · rw [ite_eq_right (mt equivalent.mp supported), ite_eq_right supported]
  · rw [actualComponentEdgeWeight, dite_eq_right events]
    have absent : ¬ orderedComponentConditions hd positive Lambda Gamma family tau.1 initial :=
      fun conditions => events conditions.1
    rw [ite_eq_right absent]

/-- The actual ambient raw operator is the original geometric product
operator with the COMPLETE (5.6) edge weight. ONE output conull set works
before ALL real densities; both absolute-density series are summable.
No density integrability, fiber summability or correspondence is assumed. -/
theorem ae_actualAmbientOperator_eq_edgeProduct (capPositive : 1 ≤ Lambda) :
    let full := actualFullFlowMap hd positive Lambda Gamma tau.1
    let product := componentGeometricProductFlow hd positive tau family tau.1
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun initial : {initial // full initial = output} =>
          if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 ambient.1 initial.1
            then |density initial.1| else 0) ∧
        Summable (fun initial : {initial // product initial = output} =>
          actualComponentEdgeWeight hd positive Lambda Gamma tau family initial.1 * |density initial.1|) ∧
        (∑' initial : {initial // full initial = output},
          if actualTopologicalMoleculeEvent hd positive Lambda Gamma tau.1 ambient.1 initial.1
            then density initial.1 else 0) =
          ∑' initial : {initial // product initial = output},
            actualComponentEdgeWeight hd positive Lambda Gamma tau family initial.1 * density initial.1 := by
  dsimp only
  let product := componentGeometricProductFlow hd positive tau family tau.1
  let good (initial : Definition51FullConfiguration d N) :=
    actualComponentEdgeWeight hd positive Lambda Gamma tau family initial =
      if orderedComponentConditions hd positive Lambda Gamma family tau.1 initial then 1 else 0
  have null : volume {initial | ¬ good initial} = 0 :=
    ae_iff.mp (ae_actualComponentEdgeWeight_eq_conditionsIndicator hd positive Lambda Gamma tau family)
  have imageNull : volume (product '' {initial | ¬ good initial}) = 0 :=
    volume_componentGeometricProduct_image_eq_zero hd positive tau family tau.1 _ null
  filter_upwards [ae_ambientOperator_eq_geometricComponentProduct hd positive Lambda Gamma tau family
      capPositive tau.1 le_rfl, measure_eq_zero_iff_ae_notMem.mp imageNull]
    with output operators outside
  have allGood (initial : {initial // product initial = output}) : good initial.1 := by
    by_contra absent
    exact outside ⟨initial.1, absent, initial.2⟩
  have integrands (density : Definition51FullConfiguration d N → ℝ) :
      (fun initial : {initial // product initial = output} =>
        {point | orderedComponentConditions hd positive Lambda Gamma family tau.1 point}.indicator density initial.1) =
      (fun initial : {initial // product initial = output} =>
        actualComponentEdgeWeight hd positive Lambda Gamma tau family initial.1 * density initial.1) := by
    funext initial
    rw [allGood initial]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp only [one_mul, zero_mul]
  intro density
  obtain ⟨firstSum, secondSum, equal⟩ := operators density
  rw [integrands (fun point => |density point|)] at secondSum
  rw [integrands density] at equal
  exact ⟨firstSum, secondSum, equal⟩

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
