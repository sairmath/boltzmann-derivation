module

public import Boltzmann.Estimates.ActualDescendantGaussianProduct

/-!
# Energy-only outgoing descendant velocity product


Locked arXiv:2408.07818v3, printed90--92, Proposition9.8 and(9.83)--(9.90).
The original TOP-pair relative velocity is controlled by the SAME original
bottom descendant energy, using only the literal local energy equality.
No momentum conservation or equality of incoming and outgoing relative
norms is assumed. The elementary square bound is the honest `2 + 4*energy`.

The incident endpoint uses precisely bottom ends incident to actual atoms.
Gaussian absorption charges only these ends, at most twice the atom count;
isolated empty bottom ends are retained by nonnegative enlargement in the
final Gaussian sum. Unary branches are not removed. The universal constants
are exactly `c = 4 + A` and `C = c * exp (2*c^3)`, as in the incoming bound.

This is a pointwise estimate on the actual incidence and its original edge
velocities. It introduces no source law, momentum premise, assumed product
estimate, physical weight replacement, or complete Proposition9.8 claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOutgoingDescendantProduct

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

/-- Original outgoing-pair factors, with the stronger incident-bottom
exponent and the same descendant weight. Only local energy is needed. -/
theorem outgoing_velocity_product_le_incident_descendant_product_exp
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
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).topEdgeAtSlot 0) -
      velocity ((presentations atom).topEdgeAtSlot 1)‖)) ≤
      (∏ atom : M.Atom, ((M.descendantsOf atom).card : ℝ)) ^ (5 / 6 : ℝ) *
        (4 + ActualAncestorWeightSummability.ancestorWeightConstant) ^ M.atomCount *
        Real.exp ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
          ∑ edge ∈ M.bottomEndEdges.filter (fun edge =>
            ∃ atom : M.Atom, M.EdgeAtAtomOnSide atom .bottom edge),
            ‖velocity edge‖ ^ (4 / 3 : ℝ)) := by
  classical
  let sigma : M.Atom → ℝ := fun atom => (M.descendantsOf atom).card
  let factor : M.Atom → ℝ := fun atom =>
    1 + ‖velocity ((presentations atom).topEdgeAtSlot 0) -
      velocity ((presentations atom).topEdgeAtSlot 1)‖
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
    have incomingEnergy :
        ‖velocity ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
            ‖velocity ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 ≤
          ∑ edge ∈ boundary atom, ‖velocity edge‖ ^ 2 :=
      (ActualDescendantEnergyTelescoping.incoming_energy_and_relative_speed_le_bottom_boundary
        M hpath hacyclic presentations velocity localEnergy atom).1
    have outgoingEnergy :
        ‖velocity ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
            ‖velocity ((presentations atom).topEdgeAtSlot 1)‖ ^ 2 ≤
          ∑ edge ∈ boundary atom, ‖velocity edge‖ ^ 2 := by
      rw [← localEnergy atom]
      exact incomingEnergy
    have rawBound : factor atom ^ 2 ≤ 2 + 4 *
        (∑ edge ∈ boundary atom, ‖velocity edge‖ ^ 2) := by
      have normSquare := (sq_le_sq₀
        (norm_nonneg (velocity ((presentations atom).topEdgeAtSlot 0) -
          velocity ((presentations atom).topEdgeAtSlot 1)))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
          (norm_sub_le (velocity ((presentations atom).topEdgeAtSlot 0))
            (velocity ((presentations atom).topEdgeAtSlot 1)))
      dsimp only [factor]
      nlinarith [sq_nonneg
        (‖velocity ((presentations atom).topEdgeAtSlot 0)‖ -
          ‖velocity ((presentations atom).topEdgeAtSlot 1)‖),
        sq_nonneg (‖velocity ((presentations atom).topEdgeAtSlot 0) -
          velocity ((presentations atom).topEdgeAtSlot 1)‖ - 1)]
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

/-- The outgoing-pair product has the same explicit Gaussian constant,
with ALL original bottom ends, including isolated empty edges. -/
theorem outgoing_velocity_product_le_descendant_product_gaussian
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
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).topEdgeAtSlot 0) -
      velocity ((presentations atom).topEdgeAtSlot 1)‖)) ≤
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
  have raw := outgoing_velocity_product_le_incident_descendant_product_exp
    M hpath hacyclic oneParent presentations velocity localEnergy
  change _ ≤ descendantProduct ^ (5 / 6 : ℝ) * c ^ M.atomCount *
    Real.exp (c * ∑ edge ∈ incident, ‖velocity edge‖ ^ (4 / 3 : ℝ)) at raw
  have absorption := Boltzmann.Estimates.FourThirdGaussianAbsorption.exp_fourThird_sum_le_gaussian
    incident (fun edge => ‖velocity edge‖) (delta := 1) cNonnegative
    (by norm_num) (fun edge _ => norm_nonneg _)
  simp only [one_pow, div_one, one_mul] at absorption
  have cardBound : (incident.card : ℝ) ≤ 2 * (M.atomCount : ℝ) := by
    exact_mod_cast ActualDescendantGaussianProduct.incident_bottom_card_le_twice_atomCount M presentations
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

/-- Exact Gaussian rescaling of the original outgoing-pair product.
The local energy equality is unchanged; no momentum premise is used. -/
theorem outgoing_velocity_product_le_descendant_product_scaled_gaussian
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
    (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).topEdgeAtSlot 0) -
      velocity ((presentations atom).topEdgeAtSlot 1)‖)) ≤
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
      1 + ‖velocity ((presentations atom).topEdgeAtSlot 0) -
        velocity ((presentations atom).topEdgeAtSlot 1)‖ ≤
      s⁻¹ * (1 + ‖scaled ((presentations atom).topEdgeAtSlot 0) -
        scaled ((presentations atom).topEdgeAtSlot 1)‖) := by
    have invOne : 1 ≤ s⁻¹ := (one_le_inv₀ sPositive).mpr sLeOne
    simp only [scaled, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos sPositive]
    rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ sPositive.ne', one_mul]
    exact add_le_add invOne (le_refl _)
  have atomCard : Fintype.card M.Atom = M.atomCount := by
    simpa only [RawIncidence.atomFinset, Finset.card_univ] using M.card_atomFinset
  have compare :
      (∏ atom : M.Atom, (1 + ‖velocity ((presentations atom).topEdgeAtSlot 0) -
        velocity ((presentations atom).topEdgeAtSlot 1)‖)) ≤
      s⁻¹ ^ M.atomCount *
        ∏ atom : M.Atom, (1 + ‖scaled ((presentations atom).topEdgeAtSlot 0) -
          scaled ((presentations atom).topEdgeAtSlot 1)‖) := by
    calc
      _ ≤ ∏ atom : M.Atom, s⁻¹ *
          (1 + ‖scaled ((presentations atom).topEdgeAtSlot 0) -
            scaled ((presentations atom).topEdgeAtSlot 1)‖) :=
        Finset.prod_le_prod₀ (fun atom _ => add_nonneg zero_le_one (norm_nonneg _))
          (fun atom _ => factorBound atom)
      _ = _ := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, atomCard]
  have gaussian := outgoing_velocity_product_le_descendant_product_gaussian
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

end Boltzmann.Molecule.ActualOutgoingDescendantProduct
