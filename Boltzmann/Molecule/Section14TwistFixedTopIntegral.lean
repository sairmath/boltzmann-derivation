module

public import Boltzmann.Molecule.Section14TwistJointMeasure
public import Boltzmann.Molecule.Section14TwistFreeEnds
public import Boltzmann.Molecule.Definition73RetainedFixedTopDisintegration
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Proposition 14.2: actual fixed-top regular integrals agree almost everywhere

Use the existing retained fixed-top kernel, its original-volume joint law
and its every-input fixed-coordinate readback. The two forgotten top edges
are actual integrated edges, so every fixed-top coordinate is retained.
The proved joint twist identity then gives equal integrals on every
measurable fixed-parameter set, hence equality of the two nonnegative
integrals almost everywhere in the original fixed-top volume.

The test is arbitrary measurable in all other original edge phases and all
times, so it may include the complete strict time domain. The exceptional
set can depend on this test. No new conditional law, physical-flow identity,
every-root assertion or quotient class cancellation is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory RetainedFixedTopDisintegration
open scoped ENNReal

noncomputable section

private instance phaseVolume_sigmaFinite {d : ℕ} :
    SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance fixedTopVolume_sigmaFinite {M : RawIncidence} {d : ℕ} :
    SigmaFinite (volume : Measure (FixedTopPhase d M)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private theorem fixedTop_set_lintegral_eq_joint
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q)
    (region : Set (FixedTopPhase d M)) (hregion : MeasurableSet region) :
    (∫⁻ fixed in region, ∫⁻ state, Q state
      ∂retainedFixedTopKernel schedule path presentations epsilon fixed) =
      ∫⁻ state, region.indicator (fun _ => Q state) (fixedTopReader state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon := by
  have original := lintegral_joint_retainedFixedTop_test schedule path presentations hd positive
    (Q := fun pair => region.indicator (fun _ => Q pair.2) pair.1)
    (by
      change Measurable (fun pair : FixedTopPhase d M ×
        Definition73AllEdgeRealAssociatedVariables d M =>
          if pair.1 ∈ region then Q pair.2 else 0)
      exact Measurable.ite (hregion.preimage measurable_fst)
        (hQ.comp measurable_snd) measurable_const)
  rw [original, ← lintegral_indicator hregion]
  apply lintegral_congr
  intro fixed
  by_cases member : fixed ∈ region <;>
    simp only [Set.indicator_apply, member, ite_true, ite_false, lintegral_zero]

namespace RawIncidence.Definition73AtomLinearization

/-- The existing fixed-top regular integral is unchanged for almost every
original fixed-top tuple. Both actual kernels, including zero and infinite
fibers, are retained, and neither equality nor integrability is assumed. -/
theorem section14Twist_ae_fixedTop_lintegral_eq
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (current : M.Atom) (noParent : ∀ parent : M.Atom, ¬ M.Parent parent current)
    (integrated : (presentations current).Definition73TopEdgesIntegrated)
    (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Q : (({edge : M.Edge // edge ∉ (presentations current).outgoingEdgeSupport} →
        PhasePoint d) × (M.Atom → ℝ)) → ℝ≥0∞) (measurableQ : Measurable Q) :
    ∀ᵐ fixed ∂(volume : Measure (FixedTopPhase d M)),
      (∫⁻ state, Q ((presentations current).section14RetainOtherEdges state)
        ∂retainedFixedTopKernel schedule path presentations epsilon fixed) =
      ∫⁻ state : Definition73AllEdgeRealAssociatedVariables d (M.section14TwistAt current),
        Q ((presentations current).section14RetainOtherEdges state)
        ∂(retainedFixedTopKernel (schedule.section14Twist current)
          (M.section14TwistAt_linePath path current)
          (fun atom => (presentations atom).section14Twist current) epsilon :
          FixedTopPhase d (M.section14TwistAt current) →
            Measure (Definition73AllEdgeRealAssociatedVariables d (M.section14TwistAt current))) fixed := by
  let retain := (presentations current).section14RetainOtherEdges (d := d)
  have measurableRetain : Measurable retain :=
    (presentations current).section14RetainOtherEdges_measurable
  have fixedRetained (edge : FixedTopEdge M) :
      edge.1.1 ∉ (presentations current).outgoingEdgeSupport := by
    intro member
    have inStar : edge.1.1 ∈ M.starEdges := by
      rcases Finset.mem_insert.mp member with same | same
      · exact same ▸ integrated.1
      · exact (Finset.mem_singleton.mp same) ▸ integrated.2
    exact ((M.not_mem_starEdges_iff_mem_fixedEndEdges edge.1.1).mpr edge.2) inStar
  let readFixed := fun retained :
      (({edge : M.Edge // edge ∉ (presentations current).outgoingEdgeSupport} →
          PhasePoint d) × (M.Atom → ℝ)) =>
    fun edge : FixedTopEdge M => retained.1 ⟨edge.1.1, fixedRetained edge⟩
  have measurableReadFixed : Measurable readFixed := by
    dsimp only [readFixed]
    fun_prop
  have measurableTest : Measurable (Q ∘ retain) := measurableQ.comp measurableRetain
  have measurableTwisted : Measurable
      (fun state : Definition73AllEdgeRealAssociatedVariables d (M.section14TwistAt current) =>
        Q (retain state)) :=
    measurableQ.comp ((presentations current).section14Twist current).section14RetainOtherEdges_measurable
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    measurableTest.lintegral_kernel measurableTwisted.lintegral_kernel
  intro region measurableRegion _finiteRegion
  let regionTwisted : Set (FixedTopPhase d (M.section14TwistAt current)) := region
  have measurableRegionTwisted : MeasurableSet regionTwisted := measurableRegion
  change (∫⁻ fixed : FixedTopPhase d M in region,
      ∫⁻ state : Definition73AllEdgeRealAssociatedVariables d M, Q (retain state)
        ∂retainedFixedTopKernel schedule path presentations epsilon fixed) =
    ∫⁻ fixed : FixedTopPhase d (M.section14TwistAt current) in regionTwisted,
      ∫⁻ state : Definition73AllEdgeRealAssociatedVariables d (M.section14TwistAt current),
        Q (retain state) ∂retainedFixedTopKernel (schedule.section14Twist current)
          (M.section14TwistAt_linePath path current)
          (fun atom => (presentations atom).section14Twist current) epsilon fixed
  rw [fixedTop_set_lintegral_eq_joint schedule path presentations hd positive
      (fun state => Q (retain state)) measurableTest region measurableRegion,
    fixedTop_set_lintegral_eq_joint (schedule.section14Twist current)
      (M.section14TwistAt_linePath path current)
      (fun atom => (presentations atom).section14Twist current) hd positive
      (fun state => Q (retain state)) measurableTwisted regionTwisted measurableRegionTwisted]
  let test := fun retained => region.indicator (fun _ => Q retained) (readFixed retained)
  have measurableTestRegion : Measurable test := by
    change Measurable (fun retained =>
      if readFixed retained ∈ region then Q retained else 0)
    exact Measurable.ite (measurableRegion.preimage measurableReadFixed)
      measurableQ measurable_const
  have joint := congrArg (fun measure => ∫⁻ retained, test retained ∂measure)
    (schedule.section14Twist_joint_retainedMeasure_eq path presentations current noParent epsilon)
  rw [lintegral_map measurableTestRegion measurableRetain,
    lintegral_map measurableTestRegion measurableRetain] at joint
  exact joint

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
