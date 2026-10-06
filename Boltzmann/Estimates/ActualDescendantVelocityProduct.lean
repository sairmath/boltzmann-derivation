module

public import Boltzmann.Molecule.ActualAncestorWeightSummability
public import Boltzmann.Molecule.ActualDescendantEnergyTelescoping
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Complex.Exponential

/-!
# Actual descendant velocity product

Locked arXiv:2408.07818v3, printed91, equations(9.88)--(9.90).
The actual local energy equalities and actual descendant-boundary theorem
give a product estimate with the explicit universal constant `4 + A`, where
`A` is the convergent ancestor-weight series. The elementary square estimate
is the honest `2 + 4*energy`; its constant is absorbed into `4^atomCount`.

The first endpoint retains precisely the original bottom ends incident to
atoms. This is the carrier on which a later Gaussian absorption may charge
a constant per incident end. The second endpoint enlarges its nonnegative
sum to ALL original bottom ends, including isolated empty edges. Unary
branches are never removed or replaced by a childless-atom convention.

The assumptions are literal line-path well-formedness, parent acyclicity,
at most one parent, and the local energy equalities on the same original
edge velocities. No assumed product estimate, tree encoding, time-volume
formula, measure/source law, or physical error replacement is introduced.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualDescendantVelocityProduct

open Classical
open scoped BigOperators

noncomputable section

private theorem sum_three_halves_le {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (nonnegative : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i ^ (3 / 2 : ℝ)) ≤ (∑ i ∈ s, x i) ^ (3 / 2 : ℝ) := by
  classical
  revert nonnegative
  induction s using Finset.induction_on with
  | empty =>
      intro _
      norm_num
  | @insert a s absent ih =>
      intro nonnegative
      have rest : ∀ i ∈ s, 0 ≤ x i :=
        fun i member => nonnegative i (Finset.mem_insert_of_mem member)
      rw [Finset.sum_insert absent, Finset.sum_insert absent]
      calc
        x a ^ (3 / 2 : ℝ) + (∑ i ∈ s, x i ^ (3 / 2 : ℝ)) ≤
            x a ^ (3 / 2 : ℝ) + (∑ i ∈ s, x i) ^ (3 / 2 : ℝ) :=
          add_le_add (le_refl _) (ih rest)
        _ ≤ (x a + ∑ i ∈ s, x i) ^ (3 / 2 : ℝ) :=
          Real.add_rpow_le_rpow_add
            (nonnegative a (Finset.mem_insert_self a s))
            (Finset.sum_nonneg rest) (by norm_num)

private theorem one_add_three_halves_le_three_exp (Z : ℝ) (nonnegative : 0 ≤ Z) :
    1 + Z ^ (3 / 2 : ℝ) ≤ 3 * Real.exp Z := by
  have expOne : 1 ≤ Real.exp Z := Real.one_le_exp nonnegative
  by_cases small : Z ≤ 1
  · have power : Z ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one nonnegative small (by norm_num)
    nlinarith
  · have large : 1 ≤ Z := le_of_lt (lt_of_not_ge small)
    have power : Z ^ (3 / 2 : ℝ) ≤ Z ^ 2 := by
      calc
        _ ≤ Z ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le large (by norm_num)
        _ = Z ^ 2 := Real.rpow_two Z
    have quadratic := Real.pow_div_factorial_le_exp Z nonnegative 2
    norm_num at quadratic
    nlinarith

private theorem factor_le_weighted_exp (sigma W factor : ℝ)
    (sigmaOne : 1 ≤ sigma) (weightNonnegative : 0 ≤ W)
    (factorNonnegative : 0 ≤ factor)
    (squareBound : factor ^ 2 ≤ 2 + 4 * W ^ (3 / 2 : ℝ)) :
    factor ≤ 4 * sigma ^ (5 / 6 : ℝ) *
      Real.exp ((sigma ^ (-(10 / 9 : ℝ)) * W) / 2) := by
  have sigmaPositive : 0 < sigma := lt_of_lt_of_le zero_lt_one sigmaOne
  have sigmaNonnegative : 0 ≤ sigma := sigmaPositive.le
  let Z := sigma ^ (-(10 / 9 : ℝ)) * W
  have zNonnegative : 0 ≤ Z :=
    mul_nonneg (Real.rpow_nonneg sigmaNonnegative _) weightNonnegative
  have zPower : Z ^ (3 / 2 : ℝ) =
      sigma ^ (-(5 / 3 : ℝ)) * W ^ (3 / 2 : ℝ) := by
    dsimp only [Z]
    rw [Real.mul_rpow (Real.rpow_nonneg sigmaNonnegative _) weightNonnegative,
      ← Real.rpow_mul sigmaNonnegative]
    norm_num
  have cancel : sigma ^ (5 / 3 : ℝ) * Z ^ (3 / 2 : ℝ) = W ^ (3 / 2 : ℝ) := by
    rw [zPower, ← mul_assoc, ← Real.rpow_add sigmaPositive]
    norm_num
  have sigmaPowerOne : 1 ≤ sigma ^ (5 / 3 : ℝ) :=
    Real.one_le_rpow sigmaOne (by norm_num)
  have squared : factor ^ 2 ≤ 12 * sigma ^ (5 / 3 : ℝ) * Real.exp Z := by
    calc
      factor ^ 2 ≤ 2 + 4 * W ^ (3 / 2 : ℝ) := squareBound
      _ ≤ 4 * sigma ^ (5 / 3 : ℝ) +
          4 * (sigma ^ (5 / 3 : ℝ) * Z ^ (3 / 2 : ℝ)) := by
        rw [cancel]
        nlinarith
      _ = 4 * sigma ^ (5 / 3 : ℝ) * (1 + Z ^ (3 / 2 : ℝ)) := by ring
      _ ≤ 4 * sigma ^ (5 / 3 : ℝ) * (3 * Real.exp Z) :=
        mul_le_mul_of_nonneg_left (one_add_three_halves_le_three_exp Z zNonnegative)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg sigmaNonnegative _))
      _ = 12 * sigma ^ (5 / 3 : ℝ) * Real.exp Z := by ring
  have sigmaSquare : (sigma ^ (5 / 6 : ℝ)) ^ 2 = sigma ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_mul_natCast sigmaNonnegative]
    norm_num
  have expSquare : (Real.exp (Z / 2)) ^ 2 = Real.exp Z := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have comparisonSquare : (4 * sigma ^ (5 / 6 : ℝ) * Real.exp (Z / 2)) ^ 2 =
      16 * sigma ^ (5 / 3 : ℝ) * Real.exp Z := by
    simp only [mul_pow, sigmaSquare, expSquare]
    norm_num
  have comparisonNonnegative : 0 ≤ 4 * sigma ^ (5 / 6 : ℝ) * Real.exp (Z / 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg sigmaNonnegative _))
      (Real.exp_pos _).le
  apply (sq_le_sq₀ factorNonnegative comparisonNonnegative).mp
  rw [comparisonSquare]
  have productNonnegative : 0 ≤ sigma ^ (5 / 3 : ℝ) * Real.exp Z :=
    mul_nonneg (Real.rpow_nonneg sigmaNonnegative _) (Real.exp_pos _).le
  nlinarith

/-- The actual tree-velocity product with the stronger incident-bottom
exponent. The explicit constant is independent of dimension, atom count,
velocities and incidence. No isolated empty end is charged to an atom. -/
theorem velocity_product_le_incident_descendant_product_exp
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
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
        (4 + ActualAncestorWeightSummability.ancestorWeightConstant) ^ M.atomCount *
        Real.exp ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
          ∑ edge ∈ M.bottomEndEdges.filter (fun edge =>
            ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge),
            ‖velocity edge‖ ^ (4 / 3 : ℝ)) := by
  classical
  let sigma : M.Atom → ℝ := fun atom => (M.descendantsOf atom).card
  let factor : M.Atom → ℝ := fun atom =>
    1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖
  let ends := fun atom : M.Atom =>
    M.bottomEndEdges.filter fun edge => M.EdgeAtAtomOnSide atom .bottom edge
  let boundary := fun root : M.Atom => M.bottomEndEdges.filter fun edge =>
    ∃ atom ∈ M.descendantsOf root, M.EdgeAtAtomOnSide atom .bottom edge
  let incident := M.bottomEndEdges.filter fun edge =>
    ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge
  let weight : M.Edge → ℝ := fun edge => ‖velocity edge‖ ^ (4 / 3 : ℝ)
  let atomWeight : M.Atom → ℝ := fun atom => ∑ edge ∈ ends atom, weight edge
  let W : M.Atom → ℝ := fun root => ∑ edge ∈ boundary root, weight edge
  let S := ∑ edge ∈ incident, weight edge
  let C := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  have weightNonnegative (edge : M.Edge) : 0 ≤ weight edge :=
    Real.rpow_nonneg (norm_nonneg _) _
  have atomWeightNonnegative (atom : M.Atom) : 0 ≤ atomWeight atom :=
    Finset.sum_nonneg fun edge _ => weightNonnegative edge
  have wNonnegative (atom : M.Atom) : 0 ≤ W atom :=
    Finset.sum_nonneg fun edge _ => weightNonnegative edge
  have sNonnegative : 0 ≤ S := Finset.sum_nonneg fun edge _ => weightNonnegative edge
  have sigmaOne (atom : M.Atom) : 1 ≤ sigma atom := by
    dsimp only [sigma]
    exact_mod_cast ActualAncestorWeightSummability.one_le_descendant_count M atom
  have sigmaNonnegative (atom : M.Atom) : 0 ≤ sigma atom :=
    le_trans zero_le_one (sigmaOne atom)
  have factorNonnegative (atom : M.Atom) : 0 ≤ factor atom :=
    add_nonneg zero_le_one (norm_nonneg _)
  have endsDisjoint (atoms : Finset M.Atom) : Set.PairwiseDisjoint (↑atoms) ends := by
    intro first _ second _ different
    refine Finset.disjoint_left.mpr ?_
    intro edge firstMember secondMember
    exact different (hpath.eq_atom_of_edgeAtAtomOnSide
      (Finset.mem_filter.mp firstMember).2 (Finset.mem_filter.mp secondMember).2)
  have boundaryUnion (root : M.Atom) :
      boundary root = (M.descendantsOf root).biUnion ends := by
    ext edge
    simp only [boundary, ends, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨bottom, atom, member, atBottom⟩
      exact ⟨atom, member, bottom, atBottom⟩
    · rintro ⟨atom, member, bottom, atBottom⟩
      exact ⟨bottom, atom, member, atBottom⟩
  have incidentUnion : incident = (Finset.univ : Finset M.Atom).biUnion ends := by
    ext edge
    simp only [incident, ends, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨bottom, atom, atBottom⟩
      exact ⟨atom, bottom, atBottom⟩
    · rintro ⟨atom, bottom, atBottom⟩
      exact ⟨bottom, atom, atBottom⟩
  have descendantWeight (root : M.Atom) :
      W root = ∑ atom ∈ M.descendantsOf root, atomWeight atom := by
    dsimp only [W, atomWeight]
    rw [boundaryUnion, Finset.sum_biUnion (endsDisjoint (M.descendantsOf root))]
  have totalWeight : (∑ atom : M.Atom, atomWeight atom) = S := by
    dsimp only [S, atomWeight]
    rw [incidentUnion, Finset.sum_biUnion (endsDisjoint Finset.univ)]
  have energyWeight (root : M.Atom) :
      (∑ edge ∈ boundary root, ‖velocity edge‖ ^ 2) ≤ W root ^ (3 / 2 : ℝ) := by
    have edgePower (edge : M.Edge) : weight edge ^ (3 / 2 : ℝ) = ‖velocity edge‖ ^ 2 := by
      dsimp only [weight]
      rw [← Real.rpow_mul (norm_nonneg _)]
      norm_num [Real.rpow_two]
    calc
      _ = ∑ edge ∈ boundary root, weight edge ^ (3 / 2 : ℝ) := by
        apply Finset.sum_congr rfl
        intro edge _
        exact (edgePower edge).symm
      _ ≤ W root ^ (3 / 2 : ℝ) :=
        sum_three_halves_le (boundary root) weight (fun edge _ => weightNonnegative edge)
  have factorBound (atom : M.Atom) :
      factor atom ≤ 4 * sigma atom ^ (5 / 6 : ℝ) *
        Real.exp ((sigma atom ^ (-(10 / 9 : ℝ)) * W atom) / 2) := by
    have rawBound : factor atom ^ 2 ≤ 2 + 4 *
        (∑ edge ∈ boundary atom, ‖velocity edge‖ ^ 2) :=
      (ActualDescendantEnergyTelescoping.incoming_energy_and_relative_speed_le_bottom_boundary
        M hpath hacyclic presentations velocity localEnergy atom).2
    exact factor_le_weighted_exp (sigma atom) (W atom) (factor atom)
      (sigmaOne atom) (wNonnegative atom) (factorNonnegative atom)
      (rawBound.trans (add_le_add (le_refl 2)
        (mul_le_mul_of_nonneg_left (energyWeight atom) (show 0 ≤ (4 : ℝ) by norm_num))))
  have exponentBound :
      (∑ atom : M.Atom, sigma atom ^ (-(10 / 9 : ℝ)) * W atom) ≤
        ActualAncestorWeightSummability.ancestorWeightConstant * S := by
    calc
      _ = ∑ atom : M.Atom, sigma atom ^ (-(10 / 9 : ℝ)) *
          ∑ descendant ∈ M.descendantsOf atom, atomWeight descendant := by
        apply Finset.sum_congr rfl
        intro atom _
        rw [descendantWeight]
      _ ≤ ActualAncestorWeightSummability.ancestorWeightConstant *
          ∑ atom : M.Atom, atomWeight atom :=
        ActualAncestorWeightSummability.weighted_descendant_sum_le
          M hacyclic oneParent atomWeight atomWeightNonnegative
      _ = ActualAncestorWeightSummability.ancestorWeightConstant * S := by rw [totalWeight]
  have atomCard : Fintype.card M.Atom = M.atomCount := by
    simpa only [RawIncidence.atomFinset, Finset.card_univ] using M.card_atomFinset
  have productBound :
      (∏ atom : M.Atom, factor atom) ≤
        (∏ atom : M.Atom, sigma atom) ^ (5 / 6 : ℝ) * (4 : ℝ) ^ M.atomCount *
          Real.exp ((∑ atom : M.Atom, sigma atom ^ (-(10 / 9 : ℝ)) * W atom) / 2) := by
    calc
      _ ≤ ∏ atom : M.Atom, 4 * sigma atom ^ (5 / 6 : ℝ) *
          Real.exp ((sigma atom ^ (-(10 / 9 : ℝ)) * W atom) / 2) :=
        Finset.prod_le_prod₀ (fun atom _ => factorNonnegative atom) (fun atom _ => factorBound atom)
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Real.finsetProd_rpow Finset.univ sigma (fun atom _ => sigmaNonnegative atom),
          ← Real.exp_sum, ← Finset.sum_div]
        simp only [Finset.prod_const, Finset.card_univ, atomCard]
        ring
  have ancestorNonnegative := ActualAncestorWeightSummability.ancestorWeightConstant_nonneg
  have fourLe : 4 ≤ C := by dsimp only [C]; linarith
  have cNonnegative : 0 ≤ C := le_trans (by norm_num) fourLe
  have halfLe : ActualAncestorWeightSummability.ancestorWeightConstant / 2 ≤ C := by
    dsimp only [C]
    linarith
  have exponentLe :
      (∑ atom : M.Atom, sigma atom ^ (-(10 / 9 : ℝ)) * W atom) / 2 ≤ C * S := by
    calc
      _ ≤ (ActualAncestorWeightSummability.ancestorWeightConstant * S) / 2 :=
        div_le_div_of_nonneg_right exponentBound (by norm_num)
      _ = (ActualAncestorWeightSummability.ancestorWeightConstant / 2) * S := by ring
      _ ≤ C * S := mul_le_mul_of_nonneg_right halfLe sNonnegative
  have sigmaProductNonnegative : 0 ≤ (∏ atom : M.Atom, sigma atom) ^ (5 / 6 : ℝ) :=
    Real.rpow_nonneg (Finset.prod_nonneg fun atom _ => sigmaNonnegative atom) _
  exact productBound.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) fourLe M.atomCount) sigmaProductNonnegative)
    (Real.exp_le_exp.mpr exponentLe) (Real.exp_pos _).le
    (mul_nonneg sigmaProductNonnegative (pow_nonneg cNonnegative _)))

/-- Equation(9.90) on all original bottom ends. Isolated empty edges need
no artificial incident atom: their nonnegative weights are added only here. -/
theorem velocity_product_le_descendant_product_exp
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
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).bottomEdgeAtSlot 0) -
      velocity ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
      (∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
        (4 + ActualAncestorWeightSummability.ancestorWeightConstant) ^ M.atomCount *
        Real.exp ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
          ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ (4 / 3 : ℝ)) := by
  classical
  have incidentBound := velocity_product_le_incident_descendant_product_exp
    M hpath hacyclic oneParent presentations velocity localEnergy
  have sumBound :
      (∑ edge ∈ M.bottomEndEdges.filter (fun edge =>
        ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge),
        ‖velocity edge‖ ^ (4 / 3 : ℝ)) ≤
      ∑ edge ∈ M.bottomEndEdges, ‖velocity edge‖ ^ (4 / 3 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun edge _ _ => Real.rpow_nonneg (norm_nonneg _) _)
  have cNonnegative : 0 ≤ 4 + ActualAncestorWeightSummability.ancestorWeightConstant := by
    linarith [ActualAncestorWeightSummability.ancestorWeightConstant_nonneg]
  apply incidentBound.trans
  apply mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left sumBound cNonnegative))
  exact mul_nonneg
    (Real.rpow_nonneg (Finset.prod_nonneg fun atom _ => Nat.cast_nonneg _) _)
    (pow_nonneg cNonnegative _)

end

end Boltzmann.Molecule.ActualDescendantVelocityProduct
