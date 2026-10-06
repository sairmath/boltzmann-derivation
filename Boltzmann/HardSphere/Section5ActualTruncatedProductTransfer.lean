module

public import Boltzmann.HardSphere.ModifiedAEProductRawTransferIntegral
public import Boltzmann.HardSphere.Section4ActualTruncationGateAgreement
public import Boltzmann.HardSphere.AlexanderTruncatedChronologyMeasurability
public import Boltzmann.HardSphere.RegularRealizationAEAdapter
public import Boltzmann.Molecule.PhysicalCollisionWordIncidence

/-!
# Actual truncated transfer with arbitrary complementary coordinates

The actual causal T map is pointwise the already proved Alexander truncated
map. Its proved measurability and finite histories discharge the generic
product interface. The sole analytic premise is joint input integrability.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

/-- The literal actual T product fibers preserve signed and absolute
integrals for every integrable joint density. -/
theorem section5_actualTruncated_product_transfer_integrable_and_integral
    {R : Type*} [MeasureSpace R] [SigmaFinite (volume : Measure R)]
    {d N Lambda Gamma : ℕ} {epsilon : ℝ} (hd : 2 ≤ d) (positive : 0 < epsilon)
    (capPositive : 1 ≤ Lambda) (query : ℝ≥0)
    (density : Configuration d N × R → ℝ) (inputL1 : Integrable density) :
    let realization := alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
    let update := fun initial : Configuration d N × R =>
      (realization.flowMap query initial.1, initial.2)
    (∀ᵐ output ∂volume, Summable
      (fun initial : {initial // update initial = output} => |density initial.1|)) ∧
      Integrable (fun output => ∑' initial : {initial // update initial = output}, density initial.1) ∧
      (∫ output, ∑' initial : {initial // update initial = output}, density initial.1) =
        ∫ initial, density initial ∧
      Integrable (fun output => ∑' initial : {initial // update initial = output}, |density initial.1|) ∧
      (∫ output, ∑' initial : {initial // update initial = output}, |density initial.1|) =
        ∫ initial, |density initial| := by
  let realization := alexanderModifiedDynamicsRegularRealization (N := N) hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)
  have finite : ∀ initial (outside : initial ∉ realization.asAERealization.exceptional),
      (collisionTimesUpTo epsilon
        (realization.asAERealization.certificate initial outside).trajectory query).Finite := by
    intro initial outside
    exact ((realization.certificate initial outside).regularTrajectoryOn_of_notMem_exceptional
      outside query).collisionTimesFinite
  have mapEq : realization.asAERealization.flowMap query = realization.flowMap query :=
    funext (realization.asAERealization_flowMap query)
  have measurable : AEMeasurable (realization.asAERealization.flowMap query) volume := by
    rw [mapEq]
    change AEMeasurable ((alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query) volume
    rw [section4Causal_flowMap_eq_alexanderTruncated]
    exact aemeasurable_alexanderTruncatedHistoryFlowMap hd positive capPositive query
  have laws := realization.asAERealization.rawFiber_product_transfer_integrable_and_integral_of_aemeasurable_of_finiteCollisions
    (M := physicalCollisionWordRawIncidence (N := N) [])
    (lt_of_lt_of_le (by decide : 0 < 2) hd) positive query finite measurable density inputL1
  dsimp only [physicalCollisionWordRawIncidence] at laws
  rw [mapEq] at laws
  exact laws

end
end Boltzmann.HardSphere
