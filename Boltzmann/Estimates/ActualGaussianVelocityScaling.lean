module

public import Boltzmann.Estimates.ActualDescendantGaussianProduct

/-!
# The original velocity rescaling in Proposition 9.8

Locked arXiv:2408.07818v3, printed90, the reduction from gamma to one
preceding (9.86). Scale every original edge velocity on the SAME raw
incidence and ordered presentations. The literal local squared-energy
equalities and O-slot identities survive, as does the original uniform
speed cutoff for a scale in (0,1]. The incoming product loses exactly one
inverse scale per original atom. The energy on ALL original bottom ends
scales by the square of the scale, including isolated empty ends.

The square-root specialization gives exactly gamma times the original
bottom energy and one inverse sqrt(gamma) per atom. No forest, layer,
momentum, fixed-end erasure, source law or target conservation premise is
used. This scalar transport alone does not assert Proposition 9.8.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualGaussianVelocityScaling

open Classical
open scoped BigOperators

noncomputable section

/-- Rescaling the original labelled velocities derives all local inputs
and the exact product comparison needed by the unit-Gaussian estimate. -/
theorem scaling_preserves_original_inputs_and_product
    {d : ℕ} (M : RawIncidence)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (oCopy : ∀ atom : M.Atom, M.atomKind atom = .O → ∀ slot : Fin 2,
      velocity ((presentations atom).bottomEdgeAtSlot slot) =
        velocity ((presentations atom).topEdgeAtSlot slot))
    {V a : ℝ} (cutoffNonnegative : 0 ≤ V)
    (cutoff : ∀ edge : M.Edge, ‖velocity edge‖ ≤ V)
    (scalePositive : 0 < a) (scaleLeOne : a ≤ 1) :
    let scaled : M.Edge → Velocity d := fun edge => a • velocity edge
    (∀ atom : M.Atom,
      ‖scaled ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖scaled ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖scaled ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖scaled ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) ∧
    (∀ atom : M.Atom, M.atomKind atom = .O → ∀ slot : Fin 2,
      scaled ((presentations atom).bottomEdgeAtSlot slot) =
        scaled ((presentations atom).topEdgeAtSlot slot)) ∧
    (∀ edge : M.Edge, ‖scaled edge‖ ≤ V) ∧
    (∑ edge ∈ M.bottomEndEdges, ‖scaled edge‖ ^ 2) =
      a ^ 2 * (∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) ∧
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (a⁻¹) ^ M.atomCount * ∏ atom : M.Atom,
        (1 + ‖scaled ((presentations atom).bottomEdgeAtSlot 0) -
          scaled ((presentations atom).bottomEdgeAtSlot 1)‖) := by
  let scaled : M.Edge → Velocity d := fun edge => a • velocity edge
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro atom
    change ‖scaled ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
      ‖scaled ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖scaled ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖scaled ((presentations atom).topEdgeAtSlot 1)‖ ^ 2
    have multiplied := congrArg (fun value : ℝ => a ^ 2 * value) (localEnergy atom)
    rw [_root_.mul_add, _root_.mul_add] at multiplied
    simpa only [scaled, norm_smul, Real.norm_eq_abs, abs_of_pos scalePositive,
      mul_pow] using multiplied
  · intro atom kind slot
    exact congrArg (fun value : Velocity d => a • value) (oCopy atom kind slot)
  · intro edge
    calc
      ‖scaled edge‖ = a * ‖velocity edge‖ := by
        simp only [scaled, norm_smul, Real.norm_eq_abs, abs_of_pos scalePositive]
      _ ≤ a * V := mul_le_mul_of_nonneg_left (cutoff edge) scalePositive.le
      _ ≤ 1 * V := mul_le_mul_of_nonneg_right scaleLeOne cutoffNonnegative
      _ = V := one_mul V
  · change (∑ edge ∈ M.bottomEndEdges, ‖scaled edge‖ ^ 2) =
      a ^ 2 * ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2
    simp only [scaled, norm_smul, Real.norm_eq_abs, abs_of_pos scalePositive,
      mul_pow, ← Finset.mul_sum]
  · have factorBound (atom : M.Atom) :
        1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
          velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ≤
        a⁻¹ * (1 + ‖scaled ((presentations atom).bottomEdgeAtSlot 0) -
          scaled ((presentations atom).bottomEdgeAtSlot 1)‖) := by
      have inverseOne : 1 ≤ a⁻¹ := (one_le_inv₀ scalePositive).mpr scaleLeOne
      simp only [scaled, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos scalePositive]
      rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ scalePositive.ne', one_mul]
      exact add_le_add inverseOne (le_refl _)
    have atomCard : Fintype.card M.Atom = M.atomCount := by
      simpa only [RawIncidence.atomFinset, Finset.card_univ] using M.card_atomFinset
    calc
      _ ≤ ∏ atom : M.Atom, a⁻¹ *
          (1 + ‖scaled ((presentations atom).bottomEdgeAtSlot 0) -
            scaled ((presentations atom).bottomEdgeAtSlot 1)‖) :=
        Finset.prod_le_prod₀ (fun atom _ => add_nonneg zero_le_one (norm_nonneg _))
          (fun atom _ => factorBound atom)
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, atomCard]
        rfl

/-- For the paper's positive Gaussian scale, the same original cutoff
and labels are retained and the bottom energy becomes exactly gamma times itself. -/
theorem sqrt_scaling_preserves_original_inputs_and_product
    {d : ℕ} (M : RawIncidence)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    (oCopy : ∀ atom : M.Atom, M.atomKind atom = .O → ∀ slot : Fin 2,
      velocity ((presentations atom).bottomEdgeAtSlot slot) =
        velocity ((presentations atom).topEdgeAtSlot slot))
    {V gamma : ℝ} (cutoffNonnegative : 0 ≤ V)
    (cutoff : ∀ edge : M.Edge, ‖velocity edge‖ ≤ V)
    (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let scaled : M.Edge → Velocity d := fun edge => Real.sqrt gamma • velocity edge
    (∀ atom : M.Atom,
      ‖scaled ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖scaled ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖scaled ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖scaled ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) ∧
    (∀ atom : M.Atom, M.atomKind atom = .O → ∀ slot : Fin 2,
      scaled ((presentations atom).bottomEdgeAtSlot slot) =
        scaled ((presentations atom).topEdgeAtSlot slot)) ∧
    (∀ edge : M.Edge, ‖scaled edge‖ ≤ V) ∧
    (∑ edge ∈ M.bottomEndEdges, ‖scaled edge‖ ^ 2) =
      gamma * (∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) ∧
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (Real.sqrt gamma)⁻¹ ^ M.atomCount * ∏ atom : M.Atom,
        (1 + ‖scaled ((presentations atom).bottomEdgeAtSlot 0) -
          scaled ((presentations atom).bottomEdgeAtSlot 1)‖) := by
  have scaled := scaling_preserves_original_inputs_and_product M presentations velocity
    localEnergy oCopy cutoffNonnegative cutoff
    (Real.sqrt_pos.mpr gammaPositive) (Real.sqrt_le_one.mpr gammaLeOne)
  simpa only [Real.sq_sqrt gammaPositive.le] using scaled

end

end Boltzmann.Molecule.ActualGaussianVelocityScaling
