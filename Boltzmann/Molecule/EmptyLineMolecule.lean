import Boltzmann.Molecule.LinePath

/-!
# The one-line, atom-free incidence carrier

A single particle line consisting of one empty end, with no atoms, no ports
and no initial links.  It is the smallest carrier exhibiting an atom-free
line, and the intended summand for adjoining such a line to an existing
molecule through the disjoint union.

This module builds the carrier and its line-path certificate only.  It does
not build layer data, does not build a labeled molecule, and makes no claim
about Definition-3.20 representatives.
-/

namespace Boltzmann.Molecule

namespace RawIncidence

/-- One particle line carrying a single empty end and nothing else. -/
def emptyLineIncidence : RawIncidence where
  atomCount := 0
  edgeCount := 1
  portCount := 0
  lineCount := 1
  linkCount := 0
  atomKind atom := (Identity.equivFin atom).elim0
  edgeForm _ := .emptyEnd
  portEdge port := (Identity.equivFin port).elim0
  portAtom port := (Identity.equivFin port).elim0
  portSide port := (Identity.equivFin port).elim0
  lineOfEdge _ := Identity.equivFin.symm 0

@[simp] theorem emptyLineIncidence_edgeForm (edge : emptyLineIncidence.Edge) :
    emptyLineIncidence.edgeForm edge = .emptyEnd := rfl

theorem emptyLineIncidence_port_isEmpty : IsEmpty emptyLineIncidence.Port :=
  ⟨fun port => (Identity.equivFin port).elim0⟩

theorem emptyLineIncidence_atom_isEmpty : IsEmpty emptyLineIncidence.Atom :=
  ⟨fun atom => (Identity.equivFin atom).elim0⟩

theorem emptyLineIncidence_edge_subsingleton
    (first second : emptyLineIncidence.Edge) : first = second := by
  have := Identity.equivFin (kind := .edge) (count := 1)
  exact this.injective (Subsingleton.elim _ _)

theorem emptyLineIncidence_line_subsingleton
    (first second : emptyLineIncidence.Line) : first = second := by
  have := Identity.equivFin (kind := .line) (count := 1)
  exact this.injective (Subsingleton.elim _ _)

@[simp] theorem emptyLineIncidence_portsOfEdge (edge : emptyLineIncidence.Edge) :
    emptyLineIncidence.portsOfEdge edge = ∅ := by
  classical
  refine Finset.eq_empty_of_forall_notMem ?_
  intro port _
  exact emptyLineIncidence_port_isEmpty.false port

/-- The empty end is a bottom end and a top end of its line. -/
theorem emptyLineIncidence_mem_endEdgesOnSide (side : Side)
    (edge : emptyLineIncidence.Edge) :
    edge ∈ emptyLineIncidence.endEdgesOnSide side := by
  classical
  simp [endEdgesOnSide]

theorem emptyLineIncidence_lineEndWellFormed :
    emptyLineIncidence.LineEndWellFormed where
  bottomEnd_card line := by
    classical
    refine Finset.card_eq_one.mpr ⟨Identity.equivFin.symm ⟨0, Nat.zero_lt_one⟩, ?_⟩
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · simp only [bottomEndsOfLine, Finset.mem_filter]
      exact ⟨emptyLineIncidence_mem_endEdgesOnSide .bottom _,
        emptyLineIncidence_line_subsingleton _ _⟩
    · intro other _
      exact emptyLineIncidence_edge_subsingleton _ _
  topEnd_card line := by
    classical
    refine Finset.card_eq_one.mpr ⟨Identity.equivFin.symm ⟨0, Nat.zero_lt_one⟩, ?_⟩
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · simp only [topEndsOfLine, Finset.mem_filter]
      exact ⟨emptyLineIncidence_mem_endEdgesOnSide .top _,
        emptyLineIncidence_line_subsingleton _ _⟩
    · intro other _
      exact emptyLineIncidence_edge_subsingleton _ _

theorem emptyLineIncidence_linePathWellFormed :
    emptyLineIncidence.LinePathWellFormed where
  bondOrientation :=
    { bottomPort_card := by
        intro edge hbond
        exact absurd hbond (by simp)
      topPort_card := by
        intro edge hbond
        exact absurd hbond (by simp) }
  nonemptyEndArity := by
    intro edge status hform
    exact absurd hform (by simp)
  emptyEndArity := by
    intro edge _
    simp
  lineEnds := emptyLineIncidence_lineEndWellFormed
  formsPath line := by
    classical
    refine Or.inl ⟨rfl, ?_⟩
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · simp only [mem_edgesOfLine]
      exact emptyLineIncidence_line_subsingleton _ _
    · intro other _
      exact emptyLineIncidence_edge_subsingleton _ _

end RawIncidence

end Boltzmann.Molecule
