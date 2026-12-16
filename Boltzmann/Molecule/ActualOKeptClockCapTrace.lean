module

public import Boltzmann.Molecule.ActualNormalOUnitKernel
public import Boltzmann.Molecule.ActualRecoveredClockCapDescent
public import Boltzmann.Molecule.ActualNativeKeptFreeReadback
public import Boltzmann.Molecule.ActualUnweightedFluxDomination
public import Boltzmann.Molecule.ActualMixedCommonScalar

/-!
# One actual kept O block retains the remaining free clock/cap trace

The normalKeep constructor consumes its SAME witness-chosen native kernel
and child epsilon factor. The actual recovered clock/cap event descends to
the current free state; the kernel's OWN free-reader law makes its integral
zero outside that inherited event. On the event, the existing local unit
bound applies. Trace monotonicity and finite-scalar homogeneity preserve
the SAME next word, choices, angles, native kernels and normalizations.

Only the extracted local scalar is finite. The remaining clock/cap trace
can still be infinite through spatial translation. No C855 spatial/event
or readbackGraph preservation, arbitrary continuation interface, complete
word estimate, or full (9.77)/P8.18/P6.2 claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOKeptClockCapTrace

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open ActualGeneralFreeFullness ActualNativeFreeSpine ActualNativeKeptFreeReadback
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedUnweightedTrace
open ActualUnweightedFluxDomination ActualMixedCommonScalar
open ActualNormalOUnitKernel ActualRecoveredClockCapDescent
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "B" => MoleculeData.incidence (generalCutOutputData source wf S false)
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- Eliminate one genuine normalKeep unit trace while retaining the full
inherited free clock/cap indicator in the unchanged next trace. -/
theorem normalKeep_clock_cap_unit_bound
    (full : source.IsFull) (shape : (B).PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (generalCutOutputData source wf S true) (awf))
    (next : Selection free) (choices : Choices next)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (L : ℝ) (nonnegative : 0 ≤ L)
    (theta : Angles next d) :
    normalizedUnweightedTracePairing (.normalKeep deletion shape free next)
        choices full d epsilon theta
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
          ({state : Definition73AllEdgeRealAssociatedVariables d (A) |
            state.2 ∈ definition73RealAssociatedTimeDomain
                (generalCutOutputData source wf S true).layers tau ∧
              ∀ edge : (A).Edge, ‖(state.1 edge).2‖ ≤ L}.indicator
                (fun _ => (1 : ℝ≥0∞))) obs.2) := by
  classical
  let U : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {original | original.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
      ∀ edge : source.incidence.Edge, ‖(original.1 edge).2‖ ≤ L}
  let V : Set (Definition73AllEdgeRealAssociatedVariables d (A)) :=
    {state | state.2 ∈ definition73RealAssociatedTimeDomain
        (generalCutOutputData source wf S true).layers tau ∧
      ∀ edge : (A).Edge, ‖(state.1 edge).2‖ ≤ L}
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * L) * ENNReal.ofReal (tau.1 : ℝ) *
    HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) L)
  have finite : c ≠ ∞ := by
    dsimp only [c]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (measure_ne_top _ _)) measure_closedBall_lt_top.ne
  have kernelBound (state : Definition73AllEdgeRealAssociatedVariables d (A)) :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
          (∫⁻ output, U.indicator (fun _ => (1 : ℝ≥0∞)) output
            ∂normalStepKernel deletion full shape d epsilon state) ≤
        c * V.indicator (fun _ => (1 : ℝ≥0∞)) state := by
    by_cases member : state ∈ V
    · rw [Set.indicator_of_mem member, mul_one]
      exact normalStepKernel_original_clock_cap_unit_bound
        deletion full shape hd he tau L nonnegative state
    · have integralZero :
          (∫⁻ output, U.indicator (fun _ => (1 : ℝ≥0∞)) output
            ∂normalStepKernel deletion full shape d epsilon state) = 0 := by
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [ae_normalStepKernel_freeReader deletion full d epsilon shape state]
          with output readback
        apply Set.indicator_of_notMem
        intro original
        let pair := generalCutJointOutputState source wf S
          (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
            deletion.sourceWellFormed.parentAcyclic S output)
        have recovery := recoverOriginalCutPair_read source wf S d output
        change recoverOriginalCutPair source wf S d pair = output at recovery
        have recoveredMember : recoverOriginalCutPair source wf S d pair ∈ U := by
          rw [recovery]
          exact original
        have inherited := recovered_clock_cap_mem_free source wf S full tau L
          pair.1 pair.2 recoveredMember
        change freeReader source wf S d output ∈ V at inherited
        rw [readback] at inherited
        exact member inherited
      rw [integralZero, Set.indicator_of_notMem member]
      exact le_of_eq (by simp only [mul_zero])
  change normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d epsilon theta
      (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B) epsilon) *
        ∫⁻ output, U.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂normalStepKernel deletion full shape d epsilon obs.2) ≤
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

end Boltzmann.Molecule.ActualOKeptClockCapTrace
