module

public import Boltzmann.Estimates.Prop1217ActualUniformGoodFour
public import Boltzmann.Estimates.Prop1217ActualUniformGoodPairA

/-!
# Uniform original witnesses on an actual component

When the actual recorded piece is neither a pair-B nor a forty-four,
its fixed original witness gives genuine support-wide Definition 9.4
goodness.  The excluded shapes are explicit geometric obligations, not
discarded alternatives or a new choice of cutting sequence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- A uniform original witness gives actual Definition 9.4 goodness on
the same component and earlier history, provided its actual shape lies
in the two/three/four/pair-A class of the constructed none-band cutting. -/
theorem q1217_actual_uniform_witness_good {M : RawIncidence} {d : ℕ}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (D : M.SplittingData d) (T : M.proposition1217Tally) (ctx : GoodnessContext d M)
    (epsilon : ctx.epsilon = D.eps)
    (links : ∀ p q : M.Port, D.initialLink (M.portEdge p) (M.portEdge q) →
      LinksEdges ctx.links (M.portEdge p) (M.portEdge q))
    (layers : ∀ n : M.Atom, D.layer n = (ctx.layers.atomLayer n).val)
    {i : ℕ} {sa : Finset M.Atom × Finset M.Atom} (atIndex : T.steps[i]? = some sa)
    (noB : ¬ M.PieceIsThirtyThreeB sa.1 sa.2) (no44 : ¬ M.PieceIsFortyFour sa.1 sa.2)
    (w : q1217GoodWitness M) (nonempty : ctx.restriction.Nonempty)
    (uniform : ∀ z ∈ ctx.restriction, q1217GoodWitnessValid sa.1 sa.2
      (q1217_actual_tally_splittingData (q1217PhysicalStateData D z) T) w) :
    ctx.IsGood ((q1217TallyComponents T).take i)
      ((CutComponent.remainderOf M sa.1).piece sa.2) := by
  rcases w with ⟨kind, branch, first, second, third, fixed, left, right⟩
  fin_cases kind
  · exact Or.inl (q1217_actual_uniform_witness_good_three path acyclic regular D T ctx
      epsilon links atIndex _ rfl nonempty uniform)
  · exact Or.inr (Or.inl (q1217_actual_uniform_witness_good_pairA path acyclic regular D T ctx
      epsilon layers sa _ rfl nonempty uniform))
  · obtain ⟨z, member⟩ := nonempty
    exact (noB (uniform z member).1).elim
  · obtain ⟨z, member⟩ := nonempty
    exact (no44 (uniform z member).1).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (q1217_actual_uniform_witness_good_four path acyclic regular D T ctx
        epsilon links atIndex _ rfl nonempty uniform))))

end Boltzmann.HardSphere
