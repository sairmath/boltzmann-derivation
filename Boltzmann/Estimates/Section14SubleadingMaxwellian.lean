module

public import Boltzmann.Estimates.Section14MaxwellianBalance
public import Boltzmann.Molecule.Definition73FixedTopContactSupport

/-!
# Subleading Maxwellian allocation at the actual Proposition 6.1 weight

Section 14.3, Point 1 uses the original subset V of remainder inputs and
the other original bottom ends. At the required current weight beta_ell,
the original energy balance supplies all Gaussian factors in (14.29),
including beta/(40 L) at the fixed root. The theorem is on EACH actual
retained fixed-top fiber, using the existing contact and readback proofs.
No tree, rho-zero, fixed-root regularity or physical IN identity is assumed.

Only the beta_ell output needed by (6.2) is asserted here; the stronger
displayed intermediate-weight allocation is not used as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory RetainedFixedTopDisintegration
open scoped BigOperators
noncomputable section

private theorem allocation {L : ℕ} (positiveLayers : 0 < L) {beta : ℝ} (betaNonneg : 0 ≤ beta)
    (previous : ℕ) {selected other root rest : ℝ} (otherNonneg : 0 ≤ other)
    (balance : selected + other = root + rest) :
    Boltzmann.layerBeta L beta (previous + 1) * root +
        beta / (40 * L) * selected + beta / 2 * other +
        beta / (40 * L) * root + section14IntermediateBeta L beta previous * rest ≤
      Boltzmann.layerBeta L beta previous * selected + beta * other := by
  have loss := section14IntermediateBeta_eq_previous_sub positiveLayers beta previous
  have current : Boltzmann.layerBeta L beta (previous + 1) =
      Boltzmann.layerBeta L beta previous - 2 * (beta / (40 * L)) := by
    unfold section14IntermediateBeta at loss
    linarith
  have nonneg : 0 ≤ beta / (40 * (L : ℝ)) := by positivity
  have bound := Boltzmann.layerBeta_le (L := L) (ell := previous) betaNonneg
  have gain := mul_nonneg (show 0 ≤ beta / 2 - Boltzmann.layerBeta L beta previous +
    beta / (40 * L) by linarith) otherNonneg
  have weighted := congrArg (fun value => section14IntermediateBeta L beta previous * value) balance
  rw [loss, current] at *
  nlinarith

/-- The original selected-input energy pays the complete (14.29) Gaussian
allocation at the actual current beta weight, for EVERY fixed root input. -/
theorem section14_ae_retained_subleading_energy
    {M : RawIncidence} {d L : ℕ} (positiveLayers : 0 < L)
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon beta : ℝ} (epsilonPositive : 0 < epsilon) (betaNonneg : 0 ≤ beta)
    (previous : ℕ) (root : FixedTopEdge M) (fixed : FixedTopPhase d M)
    (V : Finset M.Edge) (inputSubset : V ⊆ M.bottomEndEdges) :
    ∀ᵐ state ∂retainedFixedTopKernel schedule path presentations epsilon fixed,
      Boltzmann.layerBeta L beta (previous + 1) * ‖(fixed root).2‖ ^ 2 +
          beta / (40 * L) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2) +
          beta / 2 * (∑ edge ∈ M.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2) +
          beta / (40 * L) * ‖(fixed root).2‖ ^ 2 +
          section14IntermediateBeta L beta previous *
            (∑ edge ∈ M.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2) ≤
        Boltzmann.layerBeta L beta previous * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2) +
          beta * (∑ edge ∈ M.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2) := by
  filter_upwards [FixedTopContactSupport.retainedFixedTopKernel_ae_contact
    schedule path presentations epsilonPositive fixed,
    retainedFixedTopKernel_ae_readback schedule path presentations epsilon fixed] with state contact readback
  have energy := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
    M path presentations (fun edge => (state.1 edge).2)
    (fun atom => ActualRegularLocalEnergy.local_energy_eq_of_regularContact
      (presentations atom) epsilon state (contact atom))
  have rootRead : state.1 root.1.1 = fixed root := congrFun readback root
  have top := Finset.sum_erase_add M.topEndEdges (fun edge => ‖(state.1 edge).2‖ ^ 2) root.1.2
  have bottom := Finset.sum_sdiff inputSubset (f := fun edge => ‖(state.1 edge).2‖ ^ 2)
  have balance : (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2) +
      (∑ edge ∈ M.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2) =
        ‖(fixed root).2‖ ^ 2 +
          (∑ edge ∈ M.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2) := by
    rw [rootRead, energy] at top
    linarith
  exact allocation positiveLayers betaNonneg previous
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) balance

/-- The same actual fiber inequality in exponential form, displaying all
four Gaussian factors needed for the subsequent subleading cut bounds. -/
theorem section14_ae_retained_subleading_gaussian
    {M : RawIncidence} {d L : ℕ} (positiveLayers : 0 < L)
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon beta : ℝ} (epsilonPositive : 0 < epsilon) (betaNonneg : 0 ≤ beta)
    (previous : ℕ) (root : FixedTopEdge M) (fixed : FixedTopPhase d M)
    (V : Finset M.Edge) (inputSubset : V ⊆ M.bottomEndEdges) :
    ∀ᵐ state ∂retainedFixedTopKernel schedule path presentations epsilon fixed,
      Real.exp (Boltzmann.layerBeta L beta (previous + 1) * ‖(fixed root).2‖ ^ 2 -
        (Boltzmann.layerBeta L beta previous * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2) +
          beta * (∑ edge ∈ M.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2))) ≤
        Real.exp (-(beta / (40 * L)) * ‖(fixed root).2‖ ^ 2) *
          Real.exp (-(beta / (40 * L)) * (∑ edge ∈ V, ‖(state.1 edge).2‖ ^ 2)) *
          Real.exp (-(beta / 2) * (∑ edge ∈ M.bottomEndEdges \ V, ‖(state.1 edge).2‖ ^ 2)) *
          Real.exp (-(section14IntermediateBeta L beta previous) *
            (∑ edge ∈ M.topEndEdges.erase root.1.1, ‖(state.1 edge).2‖ ^ 2)) := by
  filter_upwards [section14_ae_retained_subleading_energy positiveLayers schedule path presentations
    epsilonPositive betaNonneg previous root fixed V inputSubset] with state bound
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

end
end Boltzmann.Molecule
