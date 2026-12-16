module

public import Boltzmann.HardSphere.Section15AccumulatedSectorError
public import Boltzmann.HardSphere.Section15ExtendedSectorAlgebra

/-!
# Actual AE telescoping of the original finite sector error

Source: (4.13)--(4.16) and the fixed-sector inequality preceding (5.98).
The existing actual E(tau) and causal layer transports are unchanged.
Genuine E-fiber AE congruence and subtraction are iterated, then each
propagated actual layer error is identified AE with an adjacent term in
the original ordered telescope. Only finitely many AE sets are combined.

Thus the constructed accumulated error equals E(tau)^L applied to the
original density minus the actual ordered causal product, AE. The proved
bad-mass inequality now controls that actual density difference. No
pointwise density-bundle equality, E semigroup premise, total-time flow
identification, grand-canonical tail or molecular (3.20) is claimed.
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

/-- The literal E power respects original input AE equality, using the
proved physical forward-null law at each operator application. -/
theorem iteratedExtendedTransport_ae_congr (count : ℕ)
    (first second : Definition48IntegrableSectorDensity d N)
    (equal : (fun initial => first initial) =ᵐ[volume] fun initial => second initial) :
    (fun output => definition48IterateOperator (dynamics.extendedTransport hd) count first output) =ᵐ[volume]
      fun output => definition48IterateOperator (dynamics.extendedTransport hd) count second output := by
  induction count with
  | zero => exact equal
  | succ count ih =>
    exact section15ExtendedSectorTransport_ae_congr hd parameters.epsilon_positive
      dynamics.extended dynamics.extendedFinite parameters.tau _ _ ih

/-- AE subtraction through a finite E power. The induction uses AE
congruence to transport the previous AE identity, never pointwise equality. -/
theorem iteratedExtendedTransport_ae_sub (count : ℕ)
    (first second : Definition48IntegrableSectorDensity d N) :
    (fun output => definition48IterateOperator (dynamics.extendedTransport hd) count
      (definition48DensitySub first second) output) =ᵐ[volume]
      fun output => definition48IterateOperator (dynamics.extendedTransport hd) count first output -
        definition48IterateOperator (dynamics.extendedTransport hd) count second output := by
  induction count with
  | zero => exact Filter.Eventually.of_forall fun _ => rfl
  | succ count ih =>
    have congruence := section15ExtendedSectorTransport_ae_congr hd parameters.epsilon_positive
      dynamics.extended dynamics.extendedFinite parameters.tau
      (definition48IterateOperator (dynamics.extendedTransport hd) count
        (definition48DensitySub first second))
      (definition48DensitySub
        (definition48IterateOperator (dynamics.extendedTransport hd) count first)
        (definition48IterateOperator (dynamics.extendedTransport hd) count second)) ih
    have subtract := section15ExtendedSectorTransport_ae_sub hd parameters.epsilon_positive
      dynamics.extended dynamics.extendedFinite parameters.tau
      (definition48IterateOperator (dynamics.extendedTransport hd) count first)
      (definition48IterateOperator (dynamics.extendedTransport hd) count second)
    exact congruence.trans subtract

/-- The i+1 propagated actual error is precisely the corresponding
adjacent original telescope difference, AE on the same output carrier. -/
theorem propagatedLayerError_ae_adjacent_difference
    (input : Definition48IntegrableSectorDensity d N) (i : Fin parameters.L) :
    (fun output => dynamics.propagatedLayerError hd input i output) =ᵐ[volume]
      fun output =>
        definition48IterateOperator (dynamics.extendedTransport hd) (parameters.L - i.1)
          (dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i)) output -
        definition48IterateOperator (dynamics.extendedTransport hd) (parameters.L - (i.1 + 1))
          (dynamics.orderedDensity hd input ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩) output := by
  have exponent : parameters.L - i.1 = (parameters.L - (i.1 + 1)) + 1 := by omega
  rw [exponent, definition48IterateOperator_succ_right]
  exact dynamics.iteratedExtendedTransport_ae_sub hd (parameters.L - (i.1 + 1))
    (dynamics.extendedTransport hd
      (dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i)))
    (dynamics.orderedDensity hd input ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Actual (4.13)--(4.16) telescoping on the original sector: equality is
AE and the E power is literal, without any semigroup identification. -/
theorem accumulatedSectorError_ae_telescope (input : Definition48IntegrableSectorDensity d N) :
    (fun output => dynamics.accumulatedSectorError hd input output) =ᵐ[volume]
      fun output => definition48IterateOperator (dynamics.extendedTransport hd) parameters.L input output -
        dynamics.orderedDensity hd input parameters.terminalLayer output := by
  have allTerms : ∀ᵐ output ∂volume, ∀ i : Fin parameters.L,
      dynamics.propagatedLayerError hd input i output =
        definition48IterateOperator (dynamics.extendedTransport hd) (parameters.L - i.1)
          (dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i)) output -
        definition48IterateOperator (dynamics.extendedTransport hd) (parameters.L - (i.1 + 1))
          (dynamics.orderedDensity hd input ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩) output :=
    ae_all_iff.mpr (fun i => dynamics.propagatedLayerError_ae_adjacent_difference hd input i)
  filter_upwards [allTerms] with output terms
  rw [accumulatedSectorError_apply]
  simp_rw [terms]
  have telescope := definition48_sum_fin_telescope parameters.L
    (fun ell : Fin (parameters.L + 1) =>
      definition48IterateOperator (dynamics.extendedTransport hd) (parameters.L - ell.1)
        (dynamics.orderedDensity hd input ell) output)
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.sub_zero, Nat.sub_self,
    definition48IterateOperator_zero, orderedDensity_zero,
    definition48PreviousLayerOfFin, Definition48Parameters.terminalLayer] at telescope ⊢
  exact telescope

/-- The proved sector bad-mass estimate now controls the actual E-power
minus actual ordered causal density, with the original coefficient 2. -/
theorem iteratedExtended_sub_ordered_integral_abs_le_badMass
    (input : Definition48IntegrableSectorDensity d N) :
    (∫ output, |definition48IterateOperator (dynamics.extendedTransport hd) parameters.L input output -
        dynamics.orderedDensity hd input parameters.terminalLayer output|) ≤
      2 * ∑ i : Fin parameters.L,
        ∫ initial in dynamics.layerBadDomain i,
          |dynamics.orderedDensity hd input (definition48PreviousLayerOfFin i) initial| := by
  have agrees := dynamics.accumulatedSectorError_ae_telescope hd input
  have sameIntegral := integral_congr_ae (agrees.mono fun _ same => congrArg abs same)
  rw [← sameIntegral]
  exact dynamics.accumulatedSectorError_integral_abs_le_badMass hd input

end
end Boltzmann.HardSphere.Section15FiniteAELayerDynamics
