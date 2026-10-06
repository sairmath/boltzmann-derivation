module

public import Boltzmann.Estimates.ActualOriginalLinkEndpoints
public import Boltzmann.Estimates.ActualFullLeafComponentMeasure

/-!
# The retained original link in the SAME native component joint integral

Printed (9.77): a crossing initial link must remain a joint test, not a
product of independent component tests. The actual normalized source map
is used directly for that test. No event factorization, finite mass,
component distinctness, earlier order or quantitative gain is assumed.
This scratch consumer is uncompiled until ROOT records a strict receipt.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualInitialLinkJointIntegral

open Classical MeasureTheory Boltzmann.Molecule
open ActualNativeFreeSpine ComponentRestrictionConstruction
open ActualInitialLinkSectorTrace ActualOriginalLinkEndpoints
open ActualFullLeafComponentMeasure
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The SAME original weighted source is bounded by its literal chosen-link
test on the actual normalized component product. The arbitrary measurable
joint test is retained, not factored or replaced by separate tests. -/
theorem normalized_actualSource_originalLink_joint_test_le
    {d : ℕ} (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (link : data.incidence.Link) (first second : data.incidence.BottomEnd)
    (endpoints : data.links.linkEnds link = Sym2.mk first second)
    (test : (∀ c : data.incidence.MoleculeComponent,
      Definition73AllEdgeRealAssociatedVariables d
        (componentRestrictionData data wf {c}).incidence) → ℝ≥0∞)
    (measurableTest : Measurable test) :
    let restriction := fun c : data.incidence.MoleculeComponent =>
      canonicalComponentRestrictionRealization wf {c}
    let owner := fun b : data.incidence.BottomEnd =>
      data.incidence.moleculeComponentOfEdge b.1
    let retained := fun b : data.incidence.BottomEnd =>
      (⟨b.1, (data.mem_edgesInMoleculeComponents_iff {owner b} b.1).mpr
        (Finset.mem_singleton.mpr rfl)⟩ : ComponentRestrictionEdge data {owner b})
    let edge := fun b : data.incidence.BottomEnd =>
      (restriction (owner b)).edgeEquiv (retained b)
    let read := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      fun c : data.incidence.MoleculeComponent =>
        (restriction c).pullbackAllEdgeRealAssociatedState state
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence
        ctx.parameters.epsilon) *
      (∫⁻ state, originalInitialLinkWeight ctx data wf labels initialLinks state *
        test (read state) ∂actualSource data wf d ctx.parameters.epsilon) ≤
      ∫⁻ states,
        ENNReal.ofReal
          (if ‖((states (owner first)).1 (edge first)).1 -
              ((states (owner second)).1 (edge second)).1‖ ≤ ctx.parameters.epsilon
            then 1 else initialLinkFarFactor d ctx.parameters.epsilon) * test states
        ∂Measure.pi (fun c : data.incidence.MoleculeComponent =>
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (componentRestrictionData data wf {c}).incidence ctx.parameters.epsilon) •
            actualSource (componentRestrictionData data wf {c})
              (canonicalRestrictionWellFormed wf {c}) d ctx.parameters.epsilon) := by
  intro restriction owner retained edge read
  let near : (∀ c : data.incidence.MoleculeComponent,
      Definition73AllEdgeRealAssociatedVariables d
        (componentRestrictionData data wf {c}).incidence) → ℝ≥0∞ := fun states =>
    ENNReal.ofReal
      (if ‖((states (owner first)).1 (edge first)).1 -
          ((states (owner second)).1 (edge second)).1‖ ≤ ctx.parameters.epsilon
        then 1 else initialLinkFarFactor d ctx.parameters.epsilon)
  have measurableRead : Measurable read := by
    dsimp only [read, restriction,
      ComponentRestrictionRealization.pullbackAllEdgeRealAssociatedState]
    exact measurable_pi_lambda _ fun c =>
      (measurable_pi_lambda _ fun e =>
        (measurable_pi_apply ((restriction c).edgeEquiv.symm e).1).comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun atom =>
        (measurable_pi_apply ((restriction c).atomEquiv.symm atom).1).comp measurable_snd)
  have positionMeasurable (b : data.incidence.BottomEnd) :
      Measurable (fun states : (∀ c : data.incidence.MoleculeComponent,
        Definition73AllEdgeRealAssociatedVariables d
          (componentRestrictionData data wf {c}).incidence) =>
        ((states (owner b)).1 (edge b)).1) :=
    (((measurable_pi_apply (edge b)).comp measurable_fst).comp
      (measurable_pi_apply (owner b))).fst
  have measurableNear : Measurable near := by
    apply Measurable.ennreal_ofReal
    exact Measurable.ite
      (measurableSet_le ((positionMeasurable first).sub (positionMeasurable second)).norm
        measurable_const) measurable_const measurable_const
  have readPosition (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
      (b : data.incidence.BottomEnd) :
      (((read state) (owner b)).1 (edge b)).1 = (state.1 b.1).1 := by
    change (state.1 (((restriction (owner b)).edgeEquiv.symm
      ((restriction (owner b)).edgeEquiv (retained b))).1)).1 = _
    rw [Equiv.symm_apply_apply]
  have pointwise (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      originalInitialLinkWeight ctx data wf labels initialLinks state ≤ near (read state) := by
    dsimp only [near]
    rw [readPosition state first, readPosition state second]
    exact originalInitialLinkWeight_le_endpoint_near_closed
      ctx data wf labels initialLinks state link first second endpoints
  have mapEq := map_normalized_actualSource_components data wf full d
    ctx.parameters.epsilon ctx.parameters.epsilon_positive
  calc
    _ ≤ ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence
          ctx.parameters.epsilon) *
        ∫⁻ state, near (read state) * test (read state)
          ∂actualSource data wf d ctx.parameters.epsilon := by
      exact mul_le_mul_right
        (lintegral_mono fun state => mul_le_mul_left (pointwise state) _) _
    _ = ∫⁻ state, (fun states => near states * test states) (read state)
        ∂(ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence
          ctx.parameters.epsilon) • actualSource data wf d ctx.parameters.epsilon) := by
      rw [lintegral_smul_measure, smul_eq_mul]
    _ = _ := by
      rw [← mapEq]
      exact (lintegral_map (measurableNear.mul measurableTest) measurableRead).symm

end

end Boltzmann.Estimates.ActualInitialLinkJointIntegral
