module

public import Boltzmann.Estimates.Prop1217ActualUniformGoodThree
public import Boltzmann.Molecule.Cutting.Definition94Toy

/-!
# Uniform original pair-A witnesses on actual components

The original fixed ports, pair shape and selected separation clause
give Definition 9.4(3b) on the entire restriction.  The layer alternative
reads the supplied original layer field; its agreement with the actual
layer data is explicit and does not change that field.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A fixed original pair-A witness supplies the actual support-wide
Definition 9.4(3b) clause with the original ports, epsilon and layers. -/
theorem q1217_actual_uniform_witness_good_pairA {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (D : M.SplittingData d) (T : M.proposition1217Tally) (ctx : GoodnessContext d M)
    (epsilon : ctx.epsilon = D.eps)
    (layers : ∀ n : M.Atom, D.layer n = (ctx.layers.atomLayer n).val)
    (sa : Finset M.Atom × Finset M.Atom) (w : q1217GoodWitness M) (kind : w.kind = 1)
    (nonempty : ctx.restriction.Nonempty)
    (uniform : ∀ z ∈ ctx.restriction, q1217GoodWitnessValid sa.1 sa.2
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D z) T) w) :
    ctx.IsGoodThirtyThreeA ((CutComponent.remainderOf M sa.1).piece sa.2) := by
  rcases w with ⟨kindCode, branch, first, second, third, fixed, left, right⟩
  dsimp only at kind
  subst kindCode
  obtain ⟨z₀, member₀⟩ := nonempty
  obtain ⟨shape, distinct, pair, firstFixed, secondFixed, alternative⟩ := uniform z₀ member₀
  have firstMember : first ∈ sa.2 := by rw [pair]; simp
  have secondMember : second ∈ sa.2 := by rw [pair]; simp
  have firstPort := q1217_actual_witness_fixed_port path acyclic regular sa.1 sa.2 firstMember firstFixed
  have secondPort := q1217_actual_witness_fixed_port path acyclic regular sa.1 sa.2 secondMember secondFixed
  refine ⟨(CutComponent.piece_remainderOf_isThirtyThreeA_iff M path acyclic regular sa.1 sa.2).mpr shape,
    first, second, distinct, pair, fixed, left, firstPort.1, firstPort.2, secondPort.1, secondPort.2, ?_⟩
  fin_cases branch
  · refine Or.inl ?_
    intro z member
    rw [epsilon]
    exact (uniform z member).2.2.2.2.2
  · refine Or.inr (Or.inl ?_)
    intro z member
    rw [epsilon]
    exact (uniform z member).2.2.2.2.2
  · refine Or.inr (Or.inr (Or.inl ?_))
    intro z member
    rw [epsilon]
    exact (uniform z member).2.2.2.2.2
  all_goals
    refine Or.inr (Or.inr (Or.inr ?_))
    intro same
    apply alternative
    change D.layer first = D.layer second
    rw [layers first, layers second, same]

end Boltzmann.HardSphere
