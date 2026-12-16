module

public import Boltzmann.Estimates.Prop1217ActualThirtyThreeANativeJointKernel

/-!
# A 33A native joint kernel supported on its exact original boundary

Restrict the constructed actual 33A joint kernel to the measurable set
of genuine original regular states whose ALL-fixed tuple is its input.
The original joint source already satisfies this set, so the restriction
preserves its entire arbitrary Borel joint-test law. It also gives contact
and exact fixed readback in EVERY kernel fiber, including exceptional
boundary tuples, without any finite-mass or pointwise RN assertion.

This selects a supported version of the native kernel; no equality to an
independently defined physical conditional measure at singular ancestor
boundaries or to a canonical fixed-tail law is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem supported_joint_kernel
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X]
    (mu : Measure Y) (base : Measure X) (reader : Y → X) (hr : Measurable reader)
    (contact : Set Y) (hc : MeasurableSet contact) (sourceContact : ∀ᵐ y ∂mu, y ∈ contact)
    (K : Kernel X Y) [IsSFiniteKernel K]
    (source : ∀ T : X × Y → ℝ≥0∞, Measurable T →
      (∫⁻ state, T (reader state, state) ∂mu) =
        ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂base) :
    ∃ L : Kernel X Y, IsSFiniteKernel L ∧
      (∀ T : X × Y → ℝ≥0∞, Measurable T →
        (∫⁻ state, T (reader state, state) ∂mu) =
          ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂L fixed ∂base) ∧
      ∀ fixed, ∀ᵐ state ∂L fixed, reader state = fixed ∧ state ∈ contact := by
  let good : Set (X × Y) := {pair | reader pair.2 = pair.1 ∧ pair.2 ∈ contact}
  have hg : MeasurableSet good :=
    (measurableSet_eq_fun (hr.comp measurable_snd) measurable_fst).inter
      (hc.preimage measurable_snd)
  let weight : X × Y → NNReal := good.indicator (fun _ => 1)
  have hw : Measurable weight := measurable_const.indicator hg
  let L := K.withDensity (fun fixed state => (weight (fixed, state) : ℝ≥0∞))
  letI : IsSFiniteKernel L := by dsimp only [L]; infer_instance
  refine ⟨L, inferInstance, ?_, ?_⟩
  · intro T hT
    have law := source (fun pair => (weight pair : ℝ≥0∞) * T pair)
      (hw.coe_nnreal_ennreal.mul hT)
    calc
      _ = ∫⁻ state, (weight (reader state, state) : ℝ≥0∞) *
          T (reader state, state) ∂mu := by
        apply lintegral_congr_ae
        filter_upwards [sourceContact] with state hstate
        have member : (reader state, state) ∈ good := ⟨rfl, hstate⟩
        simp only [weight, Set.indicator_of_mem member, ENNReal.coe_one, one_mul]
      _ = ∫⁻ fixed, ∫⁻ state, (weight (fixed, state) : ℝ≥0∞) *
          T (fixed, state) ∂K fixed ∂base := law
      _ = _ := by
        apply lintegral_congr
        intro fixed
        exact (Kernel.lintegral_withDensity K
          (f := fun fixed state => (weight (fixed, state) : ℝ≥0∞))
          hw.coe_nnreal_ennreal fixed
          (hT.comp (measurable_const.prodMk measurable_id))).symm
  · intro fixed
    change ∀ᵐ state ∂K.withDensity
      (fun fixed state => (weight (fixed, state) : ℝ≥0∞)) fixed,
        reader state = fixed ∧ state ∈ contact
    rw [Kernel.withDensity_apply K
      (f := fun fixed state => (weight (fixed, state) : ℝ≥0∞)) hw.coe_nnreal_ennreal]
    apply (ae_withDensity_iff
      (hw.coe_nnreal_ennreal.comp (measurable_const.prodMk measurable_id))).mpr
    exact ae_of_all _ fun state nonzero => by
      by_contra absent
      have outside : (fixed, state) ∉ good := absent
      change (weight (fixed, state) : ℝ≥0∞) ≠ 0 at nonzero
      simp only [weight, Set.indicator_of_notMem outside, ENNReal.coe_zero, ne_eq, not_true_eq_false] at nonzero

/-- A native actual complete 33A kernel has both its full original joint
source and exact contact/ALL-fixed readback at EVERY boundary input. -/
theorem q1217_actual_component_thirtyThreeA_native_contact_kernel
    (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
    (component : sourceData.incidence.MoleculeComponent)
    (shape : (componentRestrictionData sourceData wellFormed {component}).incidence.PieceIsThirtyThreeA
      Finset.univ Finset.univ)
    (regular : (componentRestrictionData sourceData wellFormed {component}).incidence.IsRegular) :
    let target := componentRestrictionData sourceData wellFormed {component}
    ∀ (d : ℕ), 0 < d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∀ (p : target.incidence.Definition73AtomBranchPresentationFamily)
        (schedule : target.incidence.Definition73AtomLinearization),
      ∃ K : Kernel (Definition73FixedPhaseConfiguration d target.incidence)
          (Definition73AllEdgeRealAssociatedVariables d target.incidence),
        IsSFiniteKernel K ∧
        (∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
            Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
          Measurable T →
            (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
              ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
              ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂volume) ∧
        ∀ fixed, ∀ᵐ state ∂K fixed,
          definition73RestrictFixedPhase d target.incidence state.1 = fixed ∧
            ∀ atom : target.incidence.Atom,
              state ∈ (p atom).definition73RegularContactStateSet epsilon := by
  intro target d hd epsilon he p schedule
  obtain ⟨K, hK, source⟩ := q1217_actual_component_thirtyThreeA_native_joint_kernel
    sourceData wellFormed component shape regular d hd epsilon he p schedule
  letI : IsSFiniteKernel K := hK
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  have hc : MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
      ∀ atom, state ∈ (p atom).definition73RegularContactStateSet epsilon} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun atom =>
      (p atom).measurableSet_definition73RegularContactStateSet epsilon
  exact supported_joint_kernel (schedule.definition73ScheduledRegularJointMeasure p epsilon)
    volume (fun state => definition73RestrictFixedPhase d target.incidence state.1)
    ((measurable_definition73RestrictFixedPhase d target.incidence).comp measurable_fst) _ hc
    (schedule.ae_definition73ScheduledRegularJointMeasure_contact
      targetWellFormed.linePathWellFormed p epsilon) K source

end

end Boltzmann.HardSphere
