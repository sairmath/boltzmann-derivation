module

public import Boltzmann.Estimates.Prop1217ActualWitnessPorts

/-!
# A uniform actual three-witness satisfies Definition 9.4

The SAME original atom, ports and clause work throughout the restriction.
The time and prior-port cases obtain their earlier live component from
the actual tally.  The supplied context must read the original epsilon
and original links; no field of D is replaced to obtain that agreement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A fixed original three-witness on a nonempty restriction is an
actual Definition 9.4 good component with this same tally's earlier list.
The link reader premise is explicitly physical metadata agreement, not
an assertion that arbitrary supplied edge relations are original links. -/
theorem q1217_actual_uniform_witness_good_three {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (D : M.SplittingData d) (T : M.proposition1217Tally) (ctx : GoodnessContext d M)
    (epsilon : ctx.epsilon = D.eps)
    (links : ∀ p q : M.Port, D.initialLink (M.portEdge p) (M.portEdge q) →
      LinksEdges ctx.links (M.portEdge p) (M.portEdge q))
    {i : ℕ} {sa : Finset M.Atom × Finset M.Atom} (atIndex : T.steps[i]? = some sa)
    (w : q1217GoodWitness M) (kind : w.kind = 0)
    (nonempty : ctx.restriction.Nonempty)
    (uniform : ∀ z ∈ ctx.restriction, q1217GoodWitnessValid sa.1 sa.2
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D z) T) w) :
    ctx.IsGoodThree ((q1217TallyComponents T).take i)
      ((CutComponent.remainderOf M sa.1).piece sa.2) := by
  rcases w with ⟨kindCode, branch, n, old, third, fixed, left, right⟩
  dsimp only at kind
  subst kindCode
  obtain ⟨z₀, member₀⟩ := nonempty
  obtain ⟨singleton, degree, fixedAt, alternative⟩ := uniform z₀ member₀
  have inside : n ∈ sa.2 := by rw [singleton]; simp
  have fixedPort := q1217_actual_witness_fixed_port path acyclic regular sa.1 sa.2 inside fixedAt
  refine ⟨(CutComponent.piece_remainderOf_isThree_iff M path acyclic regular sa.1 sa.2).mpr
    ⟨n, singleton, degree⟩, n, singleton, fixed, fixedPort.1, fixedPort.2, ?_⟩
  fin_cases branch
  · obtain ⟨p, earlier⟩ := q1217_actual_prior_atom_live_port path acyclic regular
      (q1217PhysicalStateData D z₀) T atIndex alternative.1
    refine Or.inl ⟨old, p, earlier, Or.inl ?_⟩
    intro z member
    rw [epsilon]
    exact (uniform z member).2.2.2.2
  · obtain ⟨first, second, distinct, serial, _close⟩ := alternative
    refine Or.inr ⟨left, right,
      q1217_actual_witness_end_pair path acyclic regular sa.1 sa.2 inside first second distinct serial,
      Or.inl ?_⟩
    intro z member
    rw [epsilon]
    exact (uniform z member).2.2.2.2.2.2.2
  · obtain ⟨free, prior, serial, _close⟩ := alternative
    have earlier := q1217_actual_prior_free_bond_live_port path acyclic regular
      (q1217PhysicalStateData D z₀) T atIndex prior
    have freePort := q1217_actual_witness_free_port path acyclic regular sa.1 sa.2 inside free
    refine Or.inl ⟨old, right, earlier,
      Or.inr ⟨left, freePort.1, freePort.2, fun isO => (serial isO).1, Or.inl ?_⟩⟩
    intro z member
    rw [epsilon]
    exact (uniform z member).2.2.2.2.2.2
  · obtain ⟨first, second, distinct, serial, _close⟩ := alternative
    refine Or.inr ⟨left, right,
      q1217_actual_witness_end_pair path acyclic regular sa.1 sa.2 inside first second distinct serial,
      Or.inr (Or.inl ?_)⟩
    intro z member
    rw [epsilon]
    exact (uniform z member).2.2.2.2.2.2.2
  · obtain ⟨first, second, distinct, serial, linked⟩ := alternative
    exact Or.inr ⟨left, right,
      q1217_actual_witness_end_pair path acyclic regular sa.1 sa.2 inside first second distinct serial,
      Or.inr (Or.inr (links left right linked))⟩
  · obtain ⟨free, prior, serial, linked⟩ := alternative
    have earlier := q1217_actual_prior_free_bond_live_port path acyclic regular
      (q1217PhysicalStateData D z₀) T atIndex prior
    have freePort := q1217_actual_witness_free_port path acyclic regular sa.1 sa.2 inside free
    exact Or.inl ⟨old, right, earlier,
      Or.inr ⟨left, freePort.1, freePort.2, fun isO => (serial isO).1, Or.inr (links left right linked)⟩⟩

end Boltzmann.HardSphere
