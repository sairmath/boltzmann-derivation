module

public import Boltzmann.HardSphere.Section5PrescribedReplayMeasurable
public import Boltzmann.HardSphere.RegularRealizationAEAdapter
public import Boltzmann.HardSphere.ModifiedAEConditionalRawTransferIntegral

/-!
# Integral laws for the literal existing Chapter-5 replay fibers

The original Alexander regular realization supplies its exact AE adapter,
including the identical raw identity fallback at exceptional inputs.
Its established finite trajectories and proved replay AE measurability
supply the existing generic raw-transfer integral theorem. Pointwise map
equality transports the literal fibers; mere input-AE map agreement is
not used to identify them. The physical density and every original initial
preimage remain unchanged. No molecular support factorization or error
smallness estimate follows from these whole-flow analytic laws alone.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

variable {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
  (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
  (labels : NormalizedLineLabeling data.incidence)

include wf

/-- The SAME original Chapter-5 replay fibers have AE absolute convergence,
integrability, and exact signed and absolute-density integral preservation. -/
theorem section5_prescribedReplay_rawFiber_transfer_integrable_and_integral
    (query : ℝ≥0) (f : Configuration d data.incidence.lineCount → ℝ) (integrable : Integrable f) :
    let replay := alexanderModifiedDynamicsRegularRealization dimension positive
      (section5CausalReplayGoverning labels)
    (∀ᵐ output ∂volume, Summable
      (fun initial : {initial // replay.flowMap query initial = output} => |f initial.1|)) ∧
      Integrable (fun output =>
        ∑' initial : {initial // replay.flowMap query initial = output}, f initial.1) ∧
      (∫ output, ∑' initial : {initial // replay.flowMap query initial = output}, f initial.1) =
        ∫ initial, f initial ∧
      Integrable (fun output =>
        ∑' initial : {initial // replay.flowMap query initial = output}, |f initial.1|) ∧
      (∫ output, ∑' initial : {initial // replay.flowMap query initial = output}, |f initial.1|) =
        ∫ initial, |f initial| := by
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
  have measurable : AEMeasurable (replay.asAERealization.flowMap query) volume := by
    rw [mapEq]
    exact aemeasurable_section5CausalReplayFlowMap wf dimension positive labels query
  have laws := replay.asAERealization.rawFiber_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
    (M := data.incidence) (lt_of_lt_of_le (by decide : 0 < 2) dimension) positive
    query finite measurable f integrable
  rw [mapEq] at laws
  exact laws

/-- The original signed replay transfer is L1-contractive with its literal
physical fiber, retaining the same density and original configuration space. -/
theorem section5_integral_abs_prescribedReplay_rawFiber_transfer_le
    (query : ℝ≥0) (f : Configuration d data.incidence.lineCount → ℝ) (integrable : Integrable f) :
    let replay := alexanderModifiedDynamicsRegularRealization dimension positive
      (section5CausalReplayGoverning labels)
    (∫ output, |∑' initial : {initial // replay.flowMap query initial = output}, f initial.1|) ≤
      ∫ initial, |f initial| := by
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
  have measurable : AEMeasurable (replay.asAERealization.flowMap query) volume := by
    rw [mapEq]
    exact aemeasurable_section5CausalReplayFlowMap wf dimension positive labels query
  have bound := replay.asAERealization.integral_abs_rawFiber_transfer_le_of_aemeasurable_of_finiteCollisions
    (M := data.incidence) (lt_of_lt_of_le (by decide : 0 < 2) dimension) positive
    query finite measurable f integrable
  rw [mapEq] at bound
  exact bound

end
end Boltzmann.HardSphere
