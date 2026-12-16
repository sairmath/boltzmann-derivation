module

public import Boltzmann.Basic.PhaseSpace
public import Boltzmann.Molecule.LineCollisionGraph
public import Boltzmann.Estimates.Section10RealScaleSize

/-!
# A fixed logarithmic cutoff for the original bottom energy

The full original real-scale regular-F clauses give the existing particle-line
count. Each actual bottom end belongs to exactly one such line, including
isolated empty ends. If every original bottom speed is at most |log epsilon|^q,
their total squared speed is bounded by the square of a fixed logarithmic
power. The exponent depends only on dimension and the total layer count;
it depends additionally on the chosen natural q, and is independent of
Gamma, the current layer, the molecule, and B. Keeping q explicit permits
the paper's sufficiently large cutoff power to be fixed before B.

This is a scalar producer for a genuinely bottom-localized original input.
It does not construct localization, estimate a tail, or infer the full
regular-F clauses from the weaker hypotheses of a cutting consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBottomLogEnergy

open Section10
open scoped BigOperators

noncomputable section

/-- The usable cutoff exponent is fixed by dimension and the total layer
count before any source weight or analytic bound is chosen. -/
theorem sizeExponent_add_two_mul_eq (scales : RealScaleSequence) (q : ℕ) :
    scales.sizeExponent + 2 * q = scales.layers +
      ((10 * scales.dimension) ^ 2) ^ scales.layers *
        (1 + 20 * scales.dimension) + 5 + 2 * q := by
  simp only [RealScaleSequence.sizeExponent, RealScaleSequence.layerExponent,
    RealScaleSequence.maximalExponent]
  omega

/-- Original bottom-speed localization and the SAME full real-scale
regular-F membership imply the bottom-energy premise used by the actual
bottom-localized clock-volume consumer. No bottom or isolated end is removed.
The norm dimension can be arbitrary: the dimension hypothesis here belongs
only to the existing real-scale particle-line count theorem. -/
theorem realScaleRegularF_bottom_energy_le_log_cutoff_sq
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M)
    (q : ℕ) {d : ℕ} (velocity : M.data.incidence.Edge → Velocity d)
    (bottomCap : ∀ bottom ∈ M.data.incidence.bottomEndEdges,
      ‖velocity bottom‖ ≤ |Real.log scales.epsilon| ^ q) :
    (∑ bottom ∈ M.data.incidence.bottomEndEdges, ‖velocity bottom‖ ^ 2) ≤
      (|Real.log scales.epsilon| ^ ((scales.sizeExponent + 2 * q : ℕ) : ℝ)) ^ 2 := by
  classical
  have large : 1 ≤ |Real.log scales.epsilon| := by
    have gammaNonnegative := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  have bottomCard : M.data.incidence.bottomEndEdges.card =
      M.data.incidence.lineCount := by
    simpa only [Identity.card] using
      RawIncidence.card_bottomEndEdges M.data.incidence M.wellFormed.lineEndWellFormed
  have lineBound := realScaleRegularF_lineCount_cast_le_log_pow
    scales dimension Gamma small ell M source
  have naturalBound :
      (∑ bottom ∈ M.data.incidence.bottomEndEdges, ‖velocity bottom‖ ^ 2) ≤
        (|Real.log scales.epsilon| ^ (scales.sizeExponent + 2 * q)) ^ 2 := by
    calc
      _ ≤ ∑ _bottom ∈ M.data.incidence.bottomEndEdges,
          (|Real.log scales.epsilon| ^ q) ^ 2 := by
        apply Finset.sum_le_sum
        intro bottom member
        exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg (abs_nonneg _) q)).mpr
          (bottomCap bottom member)
      _ = (M.data.incidence.lineCount : ℝ) * (|Real.log scales.epsilon| ^ q) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, bottomCard]
      _ ≤ |Real.log scales.epsilon| ^ scales.sizeExponent *
          (|Real.log scales.epsilon| ^ q) ^ 2 :=
        mul_le_mul_of_nonneg_right lineBound (sq_nonneg _)
      _ = |Real.log scales.epsilon| ^ (scales.sizeExponent + 2 * q) := by
        rw [← pow_mul, Nat.mul_comm q 2, pow_add]
      _ ≤ (|Real.log scales.epsilon| ^ (scales.sizeExponent + 2 * q)) ^ 2 := by
        simpa only [pow_two] using
          le_mul_of_one_le_right (pow_nonneg (abs_nonneg _) (scales.sizeExponent + 2 * q))
            (one_le_pow₀ large : 1 ≤ |Real.log scales.epsilon| ^ (scales.sizeExponent + 2 * q))
  simpa only [Real.rpow_natCast] using naturalBound

end

end Boltzmann.Molecule.ActualBottomLogEnergy
