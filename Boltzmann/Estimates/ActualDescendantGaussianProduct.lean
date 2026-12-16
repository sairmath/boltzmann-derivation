module

public import Boltzmann.Estimates.ActualDescendantVelocityProduct
public import Boltzmann.Estimates.FourThirdGaussianAbsorption
public import Mathlib.Analysis.Real.Sqrt

/-!
# Actual descendant product with a Gaussian bottom-energy bound

Locked arXiv:2408.07818v3, printed90--91 and94, the binary-tree step in
Proposition9.8 and the scalar Gaussian absorption in(9.104). The constant
below is explicit and independent of the molecule, dimension, velocities
and Gaussian scale. It charges only bottom ends incident to actual atoms;
their cardinality is at most twice the actual atom count. All original
bottom ends, including isolated empty edges, remain in the final energy.

The first analytic endpoint has Gaussian coefficient one. The second uses
the paper's rescaling by sqrt(gamma), for every 0 < gamma <= 1, with exactly
one inverse-square-root factor per atom. Literal local energy conservation
is preserved by this rescaling. No velocity cutoff, source law, no-empty
premise, tree encoding, time-volume estimate or complete Proposition9.8
is assumed or claimed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDescendantGaussianProduct

open Classical
open scoped BigOperators

noncomputable section

/-- Only original bottom ends actually incident to atoms are charged. The
bound needs a genuine two-slot presentation, but not a no-empty hypothesis. -/
theorem incident_bottom_card_le_twice_atomCount
    (M : RawIncidence)
    (presentations : M.Definition73AtomBranchPresentationFamily) :
    (M.bottomEndEdges.filter (fun edge =>
      ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge)).card ≤
        2 * M.atomCount := by
  let incident := M.bottomEndEdges.filter fun edge =>
    ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge
  let incoming := M.definition73IncomingEdgeSupport presentations
  have cover : incident ⊆ (Finset.univ : Finset M.Atom).biUnion incoming := by
    intro edge member
    obtain ⟨_, atom, atBottom⟩ := Finset.mem_filter.mp member
    exact Finset.mem_biUnion.mpr ⟨atom, Finset.mem_univ atom,
      (M.mem_definition73IncomingEdgeSupport_iff presentations atom edge).mpr atBottom⟩
  have pairCard (atom : M.Atom) : (incoming atom).card ≤ 2 := by
    change ({(presentations atom).bottomEdgeAtSlot 0,
      (presentations atom).bottomEdgeAtSlot 1} : Finset M.Edge).card ≤ 2
    exact Finset.card_le_two
  have atomCard : Fintype.card M.Atom = M.atomCount := by
    simpa only [RawIncidence.atomFinset, Finset.card_univ] using M.card_atomFinset
  calc
    incident.card ≤ ((Finset.univ : Finset M.Atom).biUnion incoming).card :=
      Finset.card_le_card cover
    _ ≤ ∑ atom : M.Atom, (incoming atom).card := Finset.card_biUnion_le
    _ ≤ ∑ _atom : M.Atom, 2 := Finset.sum_le_sum fun atom _ => pairCard atom
    _ = 2 * M.atomCount := by simp [atomCard, Nat.mul_comm]

/-- The explicit prefactor has the paper's required lower bound one,
including the zero-atom case. No energy or incidence regularity is needed. -/
theorem one_le_scaled_descendant_gaussian_prefactor
    (M : RawIncidence) {gamma : ℝ}
    (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    1 ≤ (∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
      (C / Real.sqrt gamma) ^ M.atomCount := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  have cOne : 1 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have cNonnegative : 0 ≤ c := zero_le_one.trans cOne
  have expOne : 1 ≤ Real.exp (2 * c ^ 3) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (pow_nonneg cNonnegative _))
  have constantOne : 1 ≤ c * Real.exp (2 * c ^ 3) := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ c * Real.exp (2 * c ^ 3) := mul_le_mul cOne expOne zero_le_one cNonnegative
  have quotientOne : 1 ≤ (c * Real.exp (2 * c ^ 3)) / Real.sqrt gamma := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr gammaPositive)).mpr
    simpa only [one_mul] using (Real.sqrt_le_one.mpr gammaLeOne).trans constantOne
  have productOne : 1 ≤ ∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ) := by
    apply Finset.one_le_prod₀
    intro atom _
    exact_mod_cast ActualAncestorWeightSummability.one_le_descendant_count M atom
  have descendantOne := Real.one_le_rpow productOne (by norm_num : (0 : ℝ) ≤ 5 / 6)
  have powerOne : 1 ≤ ((c * Real.exp (2 * c ^ 3)) / Real.sqrt gamma) ^ M.atomCount :=
    one_le_pow₀ quotientOne
  calc
    (1 : ℝ) = 1 * 1 := by ring
    _ ≤ _ := mul_le_mul descendantOne powerOne zero_le_one (zero_le_one.trans descendantOne)

/-- The actual velocity product is controlled by the literal descendant
product and original bottom energy with an explicit universal constant. -/
theorem velocity_product_le_descendant_product_gaussian
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
        C ^ M.atomCount * Real.exp (∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) := by
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let incident := M.bottomEndEdges.filter fun edge =>
    ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge
  let descendantProduct := ∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)
  have cNonnegative : 0 ≤ c := by
    dsimp only [c]
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  have descendantNonnegative : 0 ≤ descendantProduct ^ (5 / 6 : ℝ) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun atom _ => Nat.cast_nonneg _) _
  have raw := ActualDescendantVelocityProduct.velocity_product_le_incident_descendant_product_exp
    M hpath hacyclic oneParent presentations velocity localEnergy
  change _ ≤ descendantProduct ^ (5 / 6 : ℝ) * c ^ M.atomCount *
    Real.exp (c * ∑ edge ∈ incident, ‖velocity edge‖ ^ (4 / 3 : ℝ)) at raw
  have absorption := Boltzmann.Estimates.FourThirdGaussianAbsorption.exp_fourThird_sum_le_gaussian
    incident (fun edge => ‖velocity edge‖) (delta := 1) cNonnegative
    (by norm_num) (fun edge _ => norm_nonneg _)
  simp only [one_pow, div_one, one_mul] at absorption
  have cardBound : (incident.card : ℝ) ≤ 2 * (M.atomCount : ℝ) := by
    exact_mod_cast incident_bottom_card_le_twice_atomCount M presentations
  have charge : Real.exp (c ^ 3 * incident.card) ≤
      (Real.exp (2 * c ^ 3)) ^ M.atomCount := by
    calc
      _ ≤ Real.exp ((M.atomCount : ℝ) * (2 * c ^ 3)) := by
        apply Real.exp_le_exp.mpr
        calc
          c ^ 3 * incident.card ≤ c ^ 3 * (2 * (M.atomCount : ℝ)) :=
            mul_le_mul_of_nonneg_left cardBound (pow_nonneg cNonnegative _)
          _ = (M.atomCount : ℝ) * (2 * c ^ 3) := by ring
      _ = _ := Real.exp_nat_mul _ _
  have energy : Real.exp (∑ edge ∈ incident, ‖velocity edge‖ ^ 2) ≤
      Real.exp (∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun edge _ _ => sq_nonneg _)
  have gaussian :
      Real.exp (c * ∑ edge ∈ incident, ‖velocity edge‖ ^ (4 / 3 : ℝ)) ≤
        (Real.exp (2 * c ^ 3)) ^ M.atomCount *
          Real.exp (∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) :=
    absorption.trans (mul_le_mul charge energy (Real.exp_pos _).le
      (pow_nonneg (Real.exp_pos _).le _))
  calc
    _ ≤ descendantProduct ^ (5 / 6 : ℝ) * c ^ M.atomCount *
        Real.exp (c * ∑ edge ∈ incident, ‖velocity edge‖ ^ (4 / 3 : ℝ)) := raw
    _ ≤ descendantProduct ^ (5 / 6 : ℝ) * c ^ M.atomCount *
        ((Real.exp (2 * c ^ 3)) ^ M.atomCount *
          Real.exp (∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left gaussian
        (mul_nonneg descendantNonnegative (pow_nonneg cNonnegative _))
    _ = _ := by rw [mul_pow]; ring

/-- The paper's Gaussian scale is retained exactly. Rescaling the SAME
original edge velocities contributes one inverse sqrt(gamma) per atom;
isolated empty bottom ends stay in the final nonnegative energy sum. -/
theorem velocity_product_le_descendant_product_scaled_gaussian
    {d : ℕ} (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic)
    (oneParent : ∀ {child first second : M.Atom},
      M.Parent first child → M.Parent second child → first = second)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (velocity : M.Edge → Velocity d)
    (localEnergy : ∀ atom : M.Atom,
      ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2)
    {gamma : ℝ} (gammaPositive : 0 < gamma) (gammaLeOne : gamma ≤ 1) :
    let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
    let C := c * Real.exp (2 * c ^ 3)
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
        (C / Real.sqrt gamma) ^ M.atomCount *
          Real.exp (gamma * ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ 2) := by
  let s := Real.sqrt gamma
  let scaled : M.Edge → Velocity d := fun edge => s • velocity edge
  have sPositive : 0 < s := Real.sqrt_pos.mpr gammaPositive
  have sLeOne : s ≤ 1 := Real.sqrt_le_one.mpr gammaLeOne
  have sSquare : s ^ 2 = gamma := Real.sq_sqrt gammaPositive.le
  have scaledEnergy (atom : M.Atom) :
      ‖scaled ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
          ‖scaled ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
        ‖scaled ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
          ‖scaled ((presentations atom).topEdgeAtSlot 1)‖ ^ 2 := by
    have multiplied := congrArg (fun value : ℝ => s ^ 2 * value) (localEnergy atom)
    rw [_root_.mul_add, _root_.mul_add] at multiplied
    simpa only [scaled, norm_smul, Real.norm_eq_abs, abs_of_pos sPositive,
      mul_pow] using multiplied
  have scaledNorm (edge : M.Edge) : ‖scaled edge‖ ^ 2 = gamma * ‖velocity edge‖ ^ 2 := by
    simp only [scaled, norm_smul, Real.norm_eq_abs, abs_of_pos sPositive, mul_pow, sSquare]
  have factorBound (atom : M.Atom) :
      1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ≤
      s⁻¹ * (1 + ‖scaled ((presentations atom).bottomEdgeAtSlot 0) -
        scaled ((presentations atom).bottomEdgeAtSlot 1)‖) := by
    have invOne : 1 ≤ s⁻¹ := (one_le_inv₀ sPositive).mpr sLeOne
    simp only [scaled, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos sPositive]
    rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ sPositive.ne', one_mul]
    exact add_le_add invOne (le_refl _)
  have atomCard : Fintype.card M.Atom = M.atomCount := by
    simpa only [RawIncidence.atomFinset, Finset.card_univ] using M.card_atomFinset
  have compare :
      (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
        velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      s⁻¹ ^ M.atomCount *
        ∏ atom : M.Atom, (1 + ‖scaled ((presentations atom).bottomEdgeAtSlot 0) -
          scaled ((presentations atom).bottomEdgeAtSlot 1)‖) := by
    calc
      _ ≤ ∏ atom : M.Atom, s⁻¹ *
          (1 + ‖scaled ((presentations atom).bottomEdgeAtSlot 0) -
            scaled ((presentations atom).bottomEdgeAtSlot 1)‖) :=
        Finset.prod_le_prod₀ (fun atom _ => add_nonneg zero_le_one (norm_nonneg _))
          (fun atom _ => factorBound atom)
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, atomCard]
  have gaussian := velocity_product_le_descendant_product_gaussian
    M hpath hacyclic oneParent presentations scaled scaledEnergy
  simp only [scaledNorm, ← Finset.mul_sum] at gaussian
  have finalBound := compare.trans (mul_le_mul_of_nonneg_left gaussian
    (pow_nonneg (inv_nonneg.mpr sPositive.le) _))
  dsimp only [s] at finalBound
  dsimp only
  refine finalBound.trans_eq ?_
  simp only [div_eq_mul_inv, mul_pow]
  ring

end

end Boltzmann.Molecule.ActualDescendantGaussianProduct
