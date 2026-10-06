module

public import Boltzmann.Estimates.Prop1217ActualUniformGoodThree

/-!
# A uniform actual four-witness satisfies Definition 9.4

The witness names the same original ports on the whole support cell.
The original prior free/bond port is proved to lie in this tally's actual
earlier component list; links are read from the supplied physical data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A fixed original four-witness supplies the actual support-wide good
four clause, with the same tally, physical data and original links. -/
theorem q1217_actual_uniform_witness_good_four {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (D : M.SplittingData d) (T : M.proposition1217Tally) (ctx : GoodnessContext d M)
    (epsilon : ctx.epsilon = D.eps)
    (links : ∀ p q : M.Port, D.initialLink (M.portEdge p) (M.portEdge q) →
      LinksEdges ctx.links (M.portEdge p) (M.portEdge q))
    {i : ℕ} {sa : Finset M.Atom × Finset M.Atom} (atIndex : T.steps[i]? = some sa)
    (w : q1217GoodWitness M) (kind : w.kind = 4)
    (nonempty : ctx.restriction.Nonempty)
    (uniform : ∀ z ∈ ctx.restriction, q1217GoodWitnessValid sa.1 sa.2
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D z) T) w) :
    ctx.IsGoodFour ((q1217TallyComponents T).take i)
      ((CutComponent.remainderOf M sa.1).piece sa.2) := by
  rcases w with ⟨kindCode, branch, n, old, third, fixed, left, right⟩
  dsimp only at kind
  subst kindCode
  obtain ⟨z₀, member₀⟩ := nonempty
  obtain ⟨singleton, degree, alternative⟩ := uniform z₀ member₀
  have inside : n ∈ sa.2 := by rw [singleton]; simp
  refine ⟨(CutComponent.piece_remainderOf_isFour_iff M path acyclic regular sa.1 sa.2).mpr
    ⟨n, singleton, degree⟩, n, singleton, ?_⟩
  fin_cases branch
  · obtain ⟨first, second, distinct, serial, _close⟩ := alternative
    refine Or.inr ⟨left, right,
      q1217_actual_witness_end_pair path acyclic regular sa.1 sa.2 inside first second distinct serial,
      Or.inl ?_⟩
    intro z member
    rw [epsilon]
    exact (uniform z member).2.2.2.2.2.2
  · obtain ⟨free, prior, _close⟩ := alternative
    have earlier := q1217_actual_prior_free_bond_live_port path acyclic regular
      (q1217PhysicalStateData D z₀) T atIndex prior
    have freePort := q1217_actual_witness_free_port path acyclic regular sa.1 sa.2 inside free
    refine Or.inl ⟨old, right, earlier, left, freePort.1, freePort.2, Or.inl ?_⟩
    intro z member
    rw [epsilon]
    exact (uniform z member).2.2.2.2
  · obtain ⟨first, second, distinct, serial, _close⟩ := alternative
    refine Or.inr ⟨left, right,
      q1217_actual_witness_end_pair path acyclic regular sa.1 sa.2 inside first second distinct serial,
      Or.inr (Or.inl ?_)⟩
    intro z member
    rw [epsilon]
    exact (uniform z member).2.2.2.2.2.2
  · obtain ⟨first, second, distinct, serial, linked⟩ := alternative
    exact Or.inr ⟨left, right,
      q1217_actual_witness_end_pair path acyclic regular sa.1 sa.2 inside first second distinct serial,
      Or.inr (Or.inr (links left right linked))⟩
  all_goals
    obtain ⟨free, prior, linked⟩ := alternative
    have earlier := q1217_actual_prior_free_bond_live_port path acyclic regular
      (q1217PhysicalStateData D z₀) T atIndex prior
    have freePort := q1217_actual_witness_free_port path acyclic regular sa.1 sa.2 inside free
    exact Or.inl ⟨old, right, earlier, left, freePort.1, freePort.2, Or.inr (links left right linked)⟩

end Boltzmann.HardSphere
