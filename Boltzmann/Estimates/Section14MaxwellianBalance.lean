module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance
public import Boltzmann.Molecule.ActualRegularLocalEnergy

/-!
# Proposition 14.3: the original Maxwellian energy adjustment (14.9)

Use the literal layer weights from (1.34). Their intermediate value loses
exactly beta/(40L) from the preceding weight. Original local energy on
the actual scheduled joint source, followed by the existing whole-end
telescope, gives (14.9) with the designated root top end separated from
all other top ends. No caller supplies an energy or Gaussian estimate.

The other top ends are kept as their exact original finset. Identifying
them with the one-free-top-per-atom enumeration in a descendant tree is
a separate combinatorial step. This energy identity is not the spatial
decomposition, fixed-root integral bound (14.8), or Proposition 14.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped BigOperators

noncomputable section

/-- The intermediate weight in Proposition 14.3, with `previous` naming
the preceding layer so the current positive layer is `previous + 1`. -/
def section14IntermediateBeta (L : ℕ) (beta : ℝ) (previous : ℕ) : ℝ :=
  (Boltzmann.layerBeta L beta (previous + 1) + Boltzmann.layerBeta L beta previous) / 2

/-- The exact loss printed before (14.9), derived from the original (1.34)
sequence rather than assumed as a relation between new scalar parameters. -/
theorem section14IntermediateBeta_eq_previous_sub
    {L : ℕ} (positiveLayers : 0 < L) (beta : ℝ) (previous : ℕ) :
    section14IntermediateBeta L beta previous =
      Boltzmann.layerBeta L beta previous - beta / (40 * L) := by
  have nonzero : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr positiveLayers.ne'
  unfold section14IntermediateBeta Boltzmann.layerBeta Boltzmann.equation134Factor
  push_cast
  field_simp
  ring

/-- Equation (14.9) on the actual original joint source. Local energy and
the whole-end balance are produced by the existing source theorems. -/
theorem section14_ae_joint_equation149
    {M : RawIncidence} {d L : ℕ} (positiveLayers : 0 < L)
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon beta : ℝ) (previous : ℕ) (root : M.TopEnd) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      Boltzmann.layerBeta L beta previous *
          (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) =
        section14IntermediateBeta L beta previous * ‖(state.1 root.1).2‖ ^ 2 +
          beta / (40 * L) * (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
          section14IntermediateBeta L beta previous *
            ∑ edge ∈ M.topEndEdges.erase root.1, ‖(state.1 edge).2‖ ^ 2 := by
  filter_upwards [ActualRegularLocalEnergy.ae_scheduledRegularJointMeasure_local_energy
    schedule path presentations epsilon] with state energy
  have balance := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
    M path presentations (fun edge => (state.1 edge).2) energy
  have split := Finset.sum_erase_add M.topEndEdges
    (fun edge => ‖(state.1 edge).2‖ ^ 2) root.2
  rw [balance] at split
  have weighted := congrArg
    (fun value => section14IntermediateBeta L beta previous * value) split
  have loss := section14IntermediateBeta_eq_previous_sub positiveLayers beta previous
  nlinarith [weighted, congrArg
    (fun value => value * (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) loss]

/-- The actual-source exponential redistribution used to remove the root
Maxwellian: the remaining factors are precisely the input loss and the
Gaussian on the other original top ends. -/
theorem section14_ae_joint_maxwellian_redistribution
    {M : RawIncidence} {d L : ℕ} (positiveLayers : 0 < L)
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon beta : ℝ) (previous : ℕ) (root : M.TopEnd) :
    ∀ᵐ state ∂schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon,
      Real.exp (-(Boltzmann.layerBeta L beta previous) *
          (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2) +
        section14IntermediateBeta L beta previous * ‖(state.1 root.1).2‖ ^ 2) =
      Real.exp (-(beta / (40 * L)) *
          (∑ edge ∈ M.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
        Real.exp (-(section14IntermediateBeta L beta previous) *
          ∑ edge ∈ M.topEndEdges.erase root.1, ‖(state.1 edge).2‖ ^ 2) := by
  filter_upwards [section14_ae_joint_equation149 positiveLayers schedule path presentations
    epsilon beta previous root] with state identity
  rw [← Real.exp_add]
  congr 1
  linarith

end

end Boltzmann.Molecule
