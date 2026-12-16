module

public import Boltzmann.HardSphere.Section5PrescribedReplayRawTransfer
public import Boltzmann.HardSphere.ModifiedAEConditionalRawLIntegral

/-!
# Nonnegative extended transfer for the same actual Chapter-5 replay

The previously proved finite histories, whole-flow AE measurability and
exact regular-to-AE adapter supply the nonnegative raw-transfer law.
This interface allows null-measurable molecular supports and weights of
infinite mass, without an additional integrability hypothesis.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory
open scoped NNReal ENNReal
noncomputable section

/-- The original replay's literal physical output fibers preserve every
AE-measurable nonnegative extended input integral, with no finiteness input. -/
theorem section5_prescribedReplay_rawFiber_aemeasurable_and_lintegral
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence)
    (query : ℝ≥0) (weight : Configuration d data.incidence.lineCount → ℝ≥0∞)
    (measurable : AEMeasurable weight volume) :
    let replay := alexanderModifiedDynamicsRegularRealization dimension positive
      (section5CausalReplayGoverning labels)
    AEMeasurable (fun output =>
      ∑' initial : {initial // replay.flowMap query initial = output}, weight initial.1) volume ∧
      (∫⁻ output, ∑' initial : {initial // replay.flowMap query initial = output}, weight initial.1) =
        ∫⁻ initial, weight initial := by
  let replay := alexanderModifiedDynamicsRegularRealization dimension positive
    (section5CausalReplayGoverning labels)
  have finite : ∀ initial (outside : initial ∉ replay.asAERealization.exceptional),
      (collisionTimesUpTo epsilon
        (replay.asAERealization.certificate initial outside).trajectory query).Finite := by
    intro initial outside
    exact ((replay.certificate initial outside).regularTrajectoryOn_of_notMem_exceptional
      outside query).collisionTimesFinite
  have mapEq : replay.asAERealization.flowMap query = replay.flowMap query :=
    funext (replay.asAERealization_flowMap query)
  have mapMeasurable : AEMeasurable (replay.asAERealization.flowMap query) volume := by
    rw [mapEq]
    exact aemeasurable_section5CausalReplayFlowMap wf dimension positive labels query
  have laws := replay.asAERealization.rawFiber_aemeasurable_and_lintegral_of_aemeasurable_of_finiteCollisions
    (M := data.incidence) (lt_of_lt_of_le (by decide : 0 < 2) dimension) positive
    query finite mapMeasurable weight measurable
  rw [mapEq] at laws
  exact laws

end
end Boltzmann.HardSphere
