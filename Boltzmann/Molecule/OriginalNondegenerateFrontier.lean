module

public import Boltzmann.Molecule.OriginalPointwiseNondegenerateCell

/-!
# The exact original nondegenerate event has only gap-level boundaries


Locked Proposition9.3(2)/(9.23) and the strict event complementary to
the actual pointwise weak predicates. Every original incident edge,
including fixed ends, is retained. The frontier is contained in the
clock equality or an actual distinct incident-edge velocity equality.
This is a topological inclusion only, not a measure-zero inference.
Its intended consumer must prove nullity under the SAME actual source.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNondegenerateFrontier

noncomputable section

/-- No new boundary can arise away from the literal gap levels. The
statement needs no molecular fullness, chosen presentation or source law. -/
theorem frontier_cell_subset_gap_levels {M : RawIncidence} {d : ℕ}
    (F G : M.Atom) (epsilon : ℝ) :
    frontier (OriginalPointwiseNondegenerateCell.cell (d := d) F G epsilon) ⊆
      {state : Definition73AllEdgeRealAssociatedVariables d M |
        |state.2 F - state.2 G| = epsilon ^ RawIncidence.upsilon d ∨
        ∃ (atom : M.Atom) (edge edge' : M.Edge),
          edge ≠ edge' ∧ edge ∈ M.edgesAtAtom atom ∧ edge' ∈ M.edgesAtAtom atom ∧
          ‖(state.1 edge).2 - (state.1 edge').2‖ = epsilon ^ RawIncidence.upsilon d} := by
  classical
  intro state atFrontier
  let cell := OriginalPointwiseNondegenerateCell.cell (d := d) F G epsilon
  let r := epsilon ^ RawIncidence.upsilon d
  have atClosure : state ∈ closure cell := atFrontier.1
  have clockClosed : IsClosed {x : Definition73AllEdgeRealAssociatedVariables d M |
      r ≤ |x.2 F - x.2 G|} := isClosed_le continuous_const (by fun_prop)
  have clockWeak : r ≤ |state.2 F - state.2 G| :=
    (closure_minimal (fun x (member : x ∈ cell) => member.1.le) clockClosed) atClosure
  have velocityWeak (atom : M.Atom) (edge edge' : M.Edge) (different : edge ≠ edge')
      (incident : ∃ side, M.EdgeAtAtomOnSide atom side edge)
      (incident' : ∃ side, M.EdgeAtAtomOnSide atom side edge') :
      r ≤ ‖(state.1 edge).2 - (state.1 edge').2‖ := by
    have closed : IsClosed {x : Definition73AllEdgeRealAssociatedVariables d M |
        r ≤ ‖(x.1 edge).2 - (x.1 edge').2‖} :=
      isClosed_le continuous_const (by fun_prop)
    exact (closure_minimal
      (fun x (member : x ∈ cell) =>
        (member.2 atom edge edge' different incident incident').le)
      closed) atClosure
  by_contra outside
  have clockDifferent : |state.2 F - state.2 G| ≠ r :=
    fun equality => outside (Or.inl equality)
  have velocityDifferent (atom : M.Atom) (edge edge' : M.Edge)
      (different : edge ≠ edge')
      (incident : ∃ side, M.EdgeAtAtomOnSide atom side edge)
      (incident' : ∃ side, M.EdgeAtAtomOnSide atom side edge') :
      ‖(state.1 edge).2 - (state.1 edge').2‖ ≠ r := by
    intro equality
    obtain ⟨side, atEdge⟩ := incident
    obtain ⟨side', atEdge'⟩ := incident'
    exact outside (Or.inr ⟨atom, edge, edge', different,
      M.mem_edgesAtAtom_of_edgeAtAtomOnSide atEdge,
      M.mem_edgesAtAtom_of_edgeAtAtomOnSide atEdge', equality⟩)
  have inside : state ∈ cell := by
    refine ⟨lt_of_le_of_ne clockWeak (Ne.symm clockDifferent), ?_⟩
    intro atom edge edge' different incident incident'
    exact lt_of_le_of_ne (velocityWeak atom edge edge' different incident incident')
      (Ne.symm (velocityDifferent atom edge edge' different incident incident'))
  have atInterior : state ∈ interior cell := by
    rwa [(OriginalPointwiseNondegenerateCell.isOpen_cell F G epsilon).interior_eq]
  exact atFrontier.2 atInterior

end

end Boltzmann.Molecule.OriginalNondegenerateFrontier
