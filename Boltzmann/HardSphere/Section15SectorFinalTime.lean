module

public import Boltzmann.HardSphere.Section15ExtendedSectorSemigroup
public import Boltzmann.HardSphere.Section15SectorTelescoping

/-!
# Actual final-time E density versus the ordered causal product

Source: (4.13)--(4.16) and the fixed-sector estimate preceding (5.98).
The E semigroup has now been derived from actual finite certificates,
not assumed. Iterating its AE density law identifies the literal power
with the actual transfer at n*tau. Thus the same constructed accumulated
error is AE the final-time E density minus the original ordered causal
product, and its original coefficient-2 bad-mass bound applies directly.
No factorial is placed inside a sector, and no grand-canonical or (3.20)
conclusion is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15FiniteAELayerDynamics
open MeasureTheory
open scoped NNReal
noncomputable section

variable {d N : ℕ} {parameters : Definition48Parameters} (hd : 0 < d)
  (dynamics : Section15FiniteAELayerDynamics d N parameters)

/-- Literal E(tau) powers agree AE with the actual E(n*tau) fiber
operator. Each finite induction step uses the proved physical semigroup. -/
theorem iteratedExtendedTransport_ae_totalTime (count : ℕ)
    (input : Definition48IntegrableSectorDensity d N) :
    (fun output => definition48IterateOperator (dynamics.extendedTransport hd) count input output) =ᵐ[volume]
      fun output => section15ExtendedSectorTransport hd parameters.epsilon_positive
        dynamics.extended dynamics.extendedFinite ((count : ℝ≥0) * parameters.tau) input output := by
  induction count with
  | zero =>
    filter_upwards [] with output
    simp only [Nat.cast_zero, zero_mul, definition48IterateOperator_zero,
      section15ExtendedSectorTransport_zero]
  | succ count ih =>
    have transported := section15ExtendedSectorTransport_ae_congr hd parameters.epsilon_positive
      dynamics.extended dynamics.extendedFinite parameters.tau
      (definition48IterateOperator (dynamics.extendedTransport hd) count input)
      (section15ExtendedSectorTransport hd parameters.epsilon_positive dynamics.extended
        dynamics.extendedFinite ((count : ℝ≥0) * parameters.tau) input) ih
    have composed := section15ExtendedSectorTransport_ae_semigroup hd parameters.epsilon_positive
      dynamics.extended dynamics.extendedFinite parameters.tau
      ((count : ℝ≥0) * parameters.tau) input
    have time : ((count + 1 : ℕ) : ℝ≥0) * parameters.tau =
        parameters.tau + (count : ℝ≥0) * parameters.tau := by
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    rw [time]
    exact transported.trans composed.symm

/-- The actual accumulated sector error is AE the actual total-time E
density minus the original ordered causal product, with no new premise. -/
theorem accumulatedSectorError_ae_finalTime (input : Definition48IntegrableSectorDensity d N) :
    (fun output => dynamics.accumulatedSectorError hd input output) =ᵐ[volume]
      fun output => section15ExtendedSectorTransport hd parameters.epsilon_positive
        dynamics.extended dynamics.extendedFinite parameters.finalTime input output -
        dynamics.orderedDensity hd input parameters.terminalLayer output := by
  have telescope := dynamics.accumulatedSectorError_ae_telescope hd input
  have total := dynamics.iteratedExtendedTransport_ae_totalTime hd parameters.L input
  filter_upwards [telescope, total] with output telescope total
  exact telescope.trans (congrArg
    (fun value => value - dynamics.orderedDensity hd input parameters.terminalLayer output) total)

/-- Original fixed-sector bad-mass estimate for the actual final-time E
minus actual ordered causal density, before grand-canonical summation. -/
theorem finalTimeExtended_sub_ordered_integral_abs_le_badMass
    (input : Definition48IntegrableSectorDensity d N) :
    (∫ output, |section15ExtendedSectorTransport hd parameters.epsilon_positive
        dynamics.extended dynamics.extendedFinite parameters.finalTime input output -
        dynamics.orderedDensity hd input parameters.terminalLayer output|) ≤
      2 * ∑ i : Fin parameters.L,
        ∫ initial in dynamics.layerBadDomain i,
          |dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i) initial| := by
  have agrees := dynamics.accumulatedSectorError_ae_finalTime hd input
  have sameIntegral := integral_congr_ae (agrees.mono fun _ same => congrArg abs same)
  rw [← sameIntegral]
  exact dynamics.accumulatedSectorError_integral_abs_le_badMass hd input

end
end Boltzmann.HardSphere.Section15FiniteAELayerDynamics
