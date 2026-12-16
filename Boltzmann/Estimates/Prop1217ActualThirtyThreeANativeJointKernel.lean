module

public import Boltzmann.Molecule.ActualThirtyThreeAComponentEdgeCount
public import Boltzmann.Molecule.Definition93ActualThirtyThreeAWeightedMarginalAC
public import Mathlib.Probability.Kernel.Disintegration.Integral
public import Mathlib.Probability.Kernel.WithDensity

/-!
# A genuine ALL-fixed joint kernel for an actual complete 33A component

The actual whole-component geometry gives seven edges and hence absolute
continuity of the entire original fixed-boundary marginal. Decompose the
original s-finite source into finite measures, disintegrate each complete
boundary/state joint measure, and put its finite marginal RN density into
the conditional kernel. Their countable sum is one s-finite kernel chosen
before every arbitrary measurable joint test, including infinite tests.

No sigma-finiteness of the original ALL-fixed marginal is assumed. RN
infinities are removed only on proved native-volume null sets for FINITE
summands. This is the actual component's integrated native joint law; it
does not identify a correlated ancestor boundary or a canonical fixed tail.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem finite_joint_kernel
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (mu : Measure Y) [IsFiniteMeasure mu] (base : Measure X) [SigmaFinite base]
    (reader : Y → X) (hr : Measurable reader) (ac : mu.map reader ≪ base) :
    ∃ K : Kernel X Y, IsSFiniteKernel K ∧
      ∀ T : X × Y → ℝ≥0∞, Measurable T →
        (∫⁻ state, T (reader state, state) ∂mu) =
          ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂base := by
  let joint := mu.map (fun state => (reader state, state))
  have hjoint : Measurable (fun state => (reader state, state)) := hr.prodMk measurable_id
  have marginal : joint.fst = mu.map reader := by
    rw [Measure.fst, Measure.map_map measurable_fst hjoint]
    rfl
  have hac : joint.fst ≪ base := marginal ▸ ac
  let weight := fun fixed => (joint.fst.rnDeriv base fixed).toNNReal
  have hw : Measurable weight := (Measure.measurable_rnDeriv _ _).ennreal_toNNReal
  have hfinite : (fun fixed => (weight fixed : ℝ≥0∞)) =ᵐ[base] joint.fst.rnDeriv base := by
    filter_upwards [Measure.rnDeriv_ne_top joint.fst base] with fixed finite
    exact ENNReal.coe_toNNReal finite
  have weighted : base.withDensity (fun fixed => (weight fixed : ℝ≥0∞)) = joint.fst :=
    (withDensity_congr_ae hfinite).trans (Measure.withDensity_rnDeriv_eq _ _ hac)
  let K := joint.condKernel.withDensity (fun fixed _ => (weight fixed : ℝ≥0∞))
  letI : IsSFiniteKernel K := by dsimp only [K]; infer_instance
  refine ⟨K, inferInstance, ?_⟩
  intro T hT
  have hsection (fixed : X) : Measurable (fun state => T (fixed, state)) :=
    hT.comp (measurable_const.prodMk measurable_id)
  have hinner : Measurable (fun fixed => ∫⁻ state, T (fixed, state) ∂joint.condKernel fixed) :=
    hT.lintegral_kernel_prod_right'
  calc
    _ = ∫⁻ pair, T pair ∂joint := (lintegral_map hT hjoint).symm
    _ = ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂joint.condKernel fixed ∂joint.fst :=
      (Measure.lintegral_condKernel hT).symm
    _ = ∫⁻ fixed, (weight fixed : ℝ≥0∞) *
        (∫⁻ state, T (fixed, state) ∂joint.condKernel fixed) ∂base := by
      rw [← weighted, lintegral_withDensity_eq_lintegral_mul _ hw.coe_nnreal_ennreal hinner]
      rfl
    _ = _ := by
      apply lintegral_congr
      intro fixed
      change _ = ∫⁻ state, T (fixed, state)
        ∂joint.condKernel.withDensity (fun fixed _ => (weight fixed : ℝ≥0∞)) fixed
      rw [Kernel.lintegral_withDensity joint.condKernel
        (f := fun fixed _ => (weight fixed : ℝ≥0∞))
        (hw.coe_nnreal_ennreal.comp measurable_fst) fixed (hsection fixed),
        lintegral_const_mul _ (hsection fixed)]

private theorem sfinite_joint_kernel
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (mu : Measure Y) [SFinite mu] (base : Measure X) [SigmaFinite base]
    (reader : Y → X) (hr : Measurable reader) (ac : mu.map reader ≪ base) :
    ∃ K : Kernel X Y, IsSFiniteKernel K ∧
      ∀ T : X × Y → ℝ≥0∞, Measurable T →
        (∫⁻ state, T (reader state, state) ∂mu) =
          ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂base := by
  have term (n : ℕ) := finite_joint_kernel (sfiniteSeq mu n) base reader hr
    (((sfiniteSeq_le mu n).absolutelyContinuous.map hr).trans ac)
  choose K hK source using term
  letI (n : ℕ) : IsSFiniteKernel (K n) := hK n
  refine ⟨Kernel.sum K, inferInstance, ?_⟩
  intro T hT
  calc
    _ = ∑' n, ∫⁻ state, T (reader state, state) ∂sfiniteSeq mu n := by
      conv_lhs => rw [← sum_sfiniteSeq mu]
      exact lintegral_sum_measure _ _
    _ = ∑' n, ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K n fixed ∂base := by
      apply tsum_congr
      intro n
      exact source n T hT
    _ = ∫⁻ fixed, ∑' n, ∫⁻ state, T (fixed, state) ∂K n fixed ∂base :=
      (lintegral_tsum (fun n =>
        (hT.lintegral_kernel_prod_right' (κ := K n)).aemeasurable)).symm
    _ = _ := by
      apply lintegral_congr
      intro fixed
      rw [Kernel.sum_apply, lintegral_sum_measure]

/-- Actual complete regular 33A geometry constructs a native ALL-fixed
s-finite joint kernel before arbitrary measurable boundary/state tests.
All supplied presentations, schedules and original coordinates remain. -/
theorem q1217_actual_component_thirtyThreeA_native_joint_kernel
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
        ∀ T : Definition73FixedPhaseConfiguration d target.incidence ×
            Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ≥0∞,
          Measurable T →
            (∫⁻ state, T (definition73RestrictFixedPhase d target.incidence state.1, state)
              ∂schedule.definition73ScheduledRegularJointMeasure p epsilon) =
              ∫⁻ fixed, ∫⁻ state, T (fixed, state) ∂K fixed ∂volume := by
  intro target d hd epsilon he p schedule
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  have seven := ActualThirtyThreeAComponentEdgeCount.canonical_singleton_edgeCount_eq_seven
    sourceData wellFormed component shape regular
  have ac := ActualThirtyThreeAWeightedMarginalAC.weighted_fixed_marginal_absolutelyContinuous
    target targetWellFormed regular shape seven p schedule hd he (P := fun _ => 1) measurable_const
  change ((schedule.definition73ScheduledRegularJointMeasure (d := d) p epsilon).withDensity 1).map
    (fun state => definition73RestrictFixedPhase d target.incidence state.1) ≪ volume at ac
  rw [withDensity_one] at ac
  letI := schedule.sFinite_definition73ScheduledRegularJointMeasure (d := d) p epsilon
  letI : SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : StandardBorelSpace (PhasePoint d) := by infer_instance
  letI : StandardBorelSpace (Definition73AllEdgeRealAssociatedVariables d target.incidence) := by
    change StandardBorelSpace ((target.incidence.Edge → PhasePoint d) ×
      (target.incidence.Atom → ℝ))
    infer_instance
  exact sfinite_joint_kernel (schedule.definition73ScheduledRegularJointMeasure p epsilon) volume
    (fun state => definition73RestrictFixedPhase d target.incidence state.1)
    ((measurable_definition73RestrictFixedPhase d target.incidence).comp measurable_fst) ac

end

end Boltzmann.HardSphere
