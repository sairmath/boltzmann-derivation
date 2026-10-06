module

public import Boltzmann.Estimates.ActualDescendantGaussianProduct
public import Boltzmann.Estimates.ActualWholeEndEnergyBalance

/-!
# Gaussian absorption on the original incident ends

Locked arXiv:2408.07818v3, printed94, equation (9.104).
The two literal incident-end carriers each have at most twice the original
atom count. Applying the explicit scalar absorption with delta/2 on each
side gives the molecule-independent prefactor exp(16*A^3/delta^2) per atom.
The actual whole-end energy equality converts both squared-speed sums to
the original bottom energy. Isolated empty ends are not charged to the
prefactor, but remain in that final bottom-energy sum. All fixed ends are
retained. Only original well-formedness, genuine ordered presentations and
literal local energy conservation are used; no momentum, forest, layer,
velocity cutoff or supplied boundary-energy estimate is assumed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualIncidentEndGaussian

open Classical
open scoped BigOperators

noncomputable section

/-- The original case-1 boundary exponential has an explicit Gaussian
bound charging only the actual atom count, not isolated empty ends. -/
theorem exp_incident_end_fourThird_le_bottom_gaussian
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (velocity : data.incidence.Edge → Velocity d)
    (localEnergy : ∀ atom : data.incidence.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    {A delta : ℝ} (coefficientNonnegative : 0 ≤ A) (deltaPositive : 0 < delta) :
    Real.exp (A *
      ((∑ edge ∈ data.incidence.bottomEndEdges.filter (fun edge =>
          ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom .bottom edge),
          ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
        (∑ edge ∈ data.incidence.topEndEdges.filter (fun edge =>
          ∃ atom : data.incidence.Atom, data.incidence.EdgeAtAtomOnSide atom .top edge),
          ‖velocity edge‖ ^ (4 / 3 : ℝ)))) ≤
      (Real.exp (16 * A ^ 3 / delta ^ 2)) ^ data.incidence.atomCount *
        Real.exp (delta * ∑ edge ∈ data.incidence.bottomEndEdges, ‖velocity edge‖ ^ 2) := by
  let M := data.incidence
  let bottom := M.bottomEndEdges.filter fun edge =>
    ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge
  let top := M.topEndEdges.filter fun edge =>
    ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .top edge
  let q := A ^ 3 / (delta / 2) ^ 2
  have halfPositive : 0 < delta / 2 := half_pos deltaPositive
  have qNonnegative : 0 ≤ q :=
    div_nonneg (pow_nonneg coefficientNonnegative _) (sq_nonneg _)
  have bottomCard : (bottom.card : ℝ) ≤ 2 * (M.atomCount : ℝ) := by
    exact_mod_cast ActualDescendantGaussianProduct.incident_bottom_card_le_twice_atomCount
      M presentations
  have topCard : (top.card : ℝ) ≤ 2 * (M.atomCount : ℝ) := by
    have reversed := ActualDescendantGaussianProduct.incident_bottom_card_le_twice_atomCount
      M.toyReverse (fun atom =>
        ActualReverseBranchEnergy.reversePresentation (presentations atom))
    have bound : top.card ≤ 2 * M.atomCount := by
      simpa only [RawIncidence.toyReverse_bottomEndEdges,
        RawIncidence.toyReverse_edgeAtAtomOnSide, Side.toyReverse] using reversed
    exact_mod_cast bound
  have cardSum : (bottom.card : ℝ) + (top.card : ℝ) ≤ 4 * (M.atomCount : ℝ) := by
    linarith
  have energyBalance := ActualWholeEndEnergyBalance.sum_topEnd_energy_eq_sum_bottomEnd_energy
    M wellFormed.linePathWellFormed presentations velocity localEnergy
  have incidentEnergy :
      (∑ edge ∈ bottom, ‖velocity edge‖ ^ 2) +
        (∑ edge ∈ top, ‖velocity edge‖ ^ 2) ≤
          2 * ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2 := by
    calc
      _ ≤ (∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) +
          ∑ edge ∈ M.topEndEdges, ‖velocity edge‖ ^ 2 :=
        add_le_add
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _))
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => sq_nonneg _))
      _ = _ := by rw [energyBalance]; ring
  have absorption (s : Finset M.Edge) :
      A * ∑ edge ∈ s, ‖velocity edge‖ ^ (4 / 3 : ℝ) ≤
        (delta / 2) * (∑ edge ∈ s, ‖velocity edge‖ ^ 2) + q * s.card := by
    calc
      _ = ∑ edge ∈ s, A * ‖velocity edge‖ ^ (4 / 3 : ℝ) := Finset.mul_sum ..
      _ ≤ ∑ edge ∈ s, ((delta / 2) * ‖velocity edge‖ ^ 2 + q) :=
        Finset.sum_le_sum fun edge _ =>
          Estimates.FourThirdGaussianAbsorption.coefficient_mul_fourThird_le_gaussian
            coefficientNonnegative halfPositive (norm_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
        simp only [nsmul_eq_mul]
        ring
  have exponent :
      A * ((∑ edge ∈ bottom, ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
        (∑ edge ∈ top, ‖velocity edge‖ ^ (4 / 3 : ℝ))) ≤
          (M.atomCount : ℝ) * (16 * A ^ 3 / delta ^ 2) +
            delta * ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2 := by
    calc
      _ = A * (∑ edge ∈ bottom, ‖velocity edge‖ ^ (4 / 3 : ℝ)) +
          A * (∑ edge ∈ top, ‖velocity edge‖ ^ (4 / 3 : ℝ)) := by ring
      _ ≤ ((delta / 2) * (∑ edge ∈ bottom, ‖velocity edge‖ ^ 2) + q * bottom.card) +
          ((delta / 2) * (∑ edge ∈ top, ‖velocity edge‖ ^ 2) + q * top.card) :=
        add_le_add (absorption bottom) (absorption top)
      _ = (delta / 2) * ((∑ edge ∈ bottom, ‖velocity edge‖ ^ 2) +
          (∑ edge ∈ top, ‖velocity edge‖ ^ 2)) +
            q * ((bottom.card : ℝ) + (top.card : ℝ)) := by ring
      _ ≤ (delta / 2) * (2 * ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) +
          q * (4 * (M.atomCount : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left incidentEnergy halfPositive.le)
          (mul_le_mul_of_nonneg_left cardSum qNonnegative)
      _ = _ := by
        dsimp only [q]
        field_simp [ne_of_gt deltaPositive]
        ring
  calc
    _ ≤ Real.exp ((M.atomCount : ℝ) * (16 * A ^ 3 / delta ^ 2) +
        delta * ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) := Real.exp_le_exp.mpr exponent
    _ = _ := by rw [Real.exp_add, Real.exp_nat_mul]

end

end Boltzmann.Molecule.ActualIncidentEndGaussian
