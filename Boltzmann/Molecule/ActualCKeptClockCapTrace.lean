module

public import Boltzmann.Molecule.ActualFirstCUnitKernel
public import Boltzmann.Molecule.ActualLastCUnitKernel
public import Boltzmann.Molecule.ActualMixedCommonScalar
public import Boltzmann.Molecule.ActualRecoveredClockCapDescent

/-!
# Eliminate one actual kept C block while retaining the free clock/cap trace

The genuine collisionKeep constructor consumes the FIRST/LAST local unit
bounds. Original recovered clock/cap support descends to the SAME actual
free state; outside that inherited event the exact native step integral is
zero. Monotonicity and finite-scalar homogeneity retain the complete next
word, its choices, angles, current kernels and normalization factors.
The remaining free indicator is never replaced by unrestricted leaf mass.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualCKeptClockCapTrace

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open GeneralCutRawStateRecovery ActualGeneralFreeFullness
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedNormalAngularPrefix
open ActualMixedUnweightedTrace ActualUnweightedFluxDomination ActualMixedCommonScalar
open ActualNormalCRecoveredStep ActualRecoveredClockCapDescent
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "S" => (Finset.univ.erase site)
local notation "A" => (generalCutOutputData source wf S true)
local notation "B" => (generalCutOutputData source wf S false)
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- One actual collisionKeep unit trace is bounded by its exact local
scalar times the SAME next trace of the inherited free clock/cap unit.
No continuation, source-law, support or finite-trace premise is supplied. -/
theorem collisionKeep_clock_cap_unit_bound
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (geometry : CGeometry source site) (choices : Choices next)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L)
    (theta : Angles next d) :
    normalizedUnweightedTracePairing
        (.collisionKeep wf site kind shape free next) (geometry, choices)
        full d epsilon theta
        (fun obs =>
          ({original : Definition73AllEdgeRealAssociatedVariables d source.incidence |
            original.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
              ∀ edge : source.incidence.Edge, ‖(original.1 edge).2‖ ≤ L}.indicator
                (fun _ => (1 : ℝ≥0∞))) obs.2) ≤
      (ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
        HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) L)) *
      normalizedUnweightedTracePairing next choices
        (generalCutOutput_free_isFull source wf S full) d epsilon theta
        (fun obs =>
          ({state : Definition73AllEdgeRealAssociatedVariables d (A).incidence |
            state.2 ∈ definition73RealAssociatedTimeDomain (A).layers tau ∧
              ∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L}.indicator
                (fun _ => (1 : ℝ≥0∞))) obs.2) := by
  classical
  let U : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {original | original.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
      ∀ edge : source.incidence.Edge, ‖(original.1 edge).2‖ ≤ L}
  let V : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain (A).layers tau ∧
      ∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L}
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
    HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) L)
  have finite : c ≠ ∞ := by
    dsimp only [c]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)) measure_closedBall_lt_top.ne
  have hU : MeasurableSet U := by
    apply MeasurableSet.inter
    · exact (measurableSet_definition73RealAssociatedTimeDomain source.layers tau).preimage
        measurable_snd
    · change MeasurableSet {original : Definition73AllEdgeRealAssociatedVariables d
        source.incidence | ∀ edge, ‖(original.1 edge).2‖ ≤ L}
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun edge => measurableSet_le
        (((measurable_pi_apply edge).comp measurable_fst).snd.norm) measurable_const
  have kernelBound (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence) :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
          (∫⁻ output, U.indicator (fun _ => (1 : ℝ≥0∞)) output
            ∂stepKernel source wf site full kind shape geometry d epsilon state) ≤
        c * V.indicator (fun _ => (1 : ℝ≥0∞)) state := by
    by_cases member : state ∈ V
    · rw [Set.indicator_of_mem member, mul_one]
      cases geometry with
      | inl first =>
          exact ActualFirstCUnitKernel.stepKernel_original_clock_cap_unit_bound
            source wf site full kind shape first.val first.property hd he tau L nonnegative state
      | inr last =>
          exact ActualLastCUnitKernel.stepKernel_original_clock_cap_unit_bound
            source wf site full kind shape last.val last.property hd he tau L nonnegative state
    · have zero (child : Definition73AllEdgeRealAssociatedVariables d (B).incidence) :
          U.indicator (fun _ => (1 : ℝ≥0∞))
            (recoverOriginalCutPair source wf S d (state, child)) = 0 := by
        have outside : recoverOriginalCutPair source wf S d (state, child) ∉ U := by
          intro original
          exact member (recovered_clock_cap_mem_free source wf S full tau L state child original)
        exact Set.indicator_of_notMem outside _
      have integralZero :
          (∫⁻ output, U.indicator (fun _ => (1 : ℝ≥0∞)) output
            ∂stepKernel source wf site full kind shape geometry d epsilon state) = 0 := by
        unfold stepKernel
        rw [Kernel.lintegral_map _ (measurable_recoverOriginalCutPair source wf S d)
          state (measurable_const.indicator hU)]
        have body : Measurable (fun pair :
            Definition73AllEdgeRealAssociatedVariables d (A).incidence ×
              Definition73AllEdgeRealAssociatedVariables d (B).incidence =>
            U.indicator (fun _ => (1 : ℝ≥0∞))
              (recoverOriginalCutPair source wf S d pair)) :=
          (measurable_const.indicator hU).comp
            (measurable_recoverOriginalCutPair source wf S d)
        rw [Kernel.lintegral_id_prod body _ state]
        simp_rw [zero]
        exact lintegral_zero
      rw [integralZero, Set.indicator_of_notMem member]
      exact le_of_eq (by simp only [mul_zero])
  change normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d epsilon theta
      (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
        ∫⁻ output, U.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂stepKernel source wf site full kind shape geometry d epsilon obs.2) ≤
    c * normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d epsilon theta
      (fun obs => V.indicator (fun _ => (1 : ℝ≥0∞)) obs.2)
  calc
    _ ≤ normalizedUnweightedTracePairing next choices
        (generalCutOutput_free_isFull source wf S full) d epsilon theta
        (fun obs => c * V.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) :=
      normalizedUnweightedTracePairing_mono next d epsilon
        (generalCutOutput_free_isFull source wf S full) choices theta _ _
        (fun obs => kernelBound obs.2)
    _ = _ := normalizedUnweightedTracePairing_const_mul next d epsilon c finite
      (generalCutOutput_free_isFull source wf S full) choices theta _

end

end Boltzmann.Molecule.ActualCKeptClockCapTrace
