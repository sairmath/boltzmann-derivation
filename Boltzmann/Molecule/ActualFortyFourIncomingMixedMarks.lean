module

public import Boltzmann.Molecule.ActualFortyFourFixedCarriers
public import Boltzmann.Molecule.FixedEndMarkMoleculeData
public import Boltzmann.Molecule.Definition73SharedBondReadAfterWrite

/-!
# Literal incoming-mixed marks in an actual whole-{44} molecule

Locked arXiv:2408.07818v3, Definition 8.11(5), printed page 71, and
Proposition 9.3(3), printed pages 78 and 83. The selected original labels
are F.top0 and G.bottom1, with the original bond at F.bottom(slot) and
G.top0. The slot is arbitrary. Both selected labels are proved to be
free nonempty ends, and their cross-side distinctness follows from the
actual nonempty-end arity, rather than an assumed endpoint inequality.

Whole-{44} supplies fullness. The unique bond and original incidence
exclude the bond locally; isolated empty edges elsewhere are retained.
The existing marked molecule-data construction then preserves actual
well-formedness and has exactly the two literal selected fixed labels.
This structural result has no atom-kind, no-empty, regularity, source,
conditional-disintegration or gained-case premise. It does not identify
an incoming-mixed source with a retained-top source or classify the
marked molecule as {33A}.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFortyFourIncomingMixedMarks

open Classical

noncomputable section

private theorem free_of_full_incident_nonbond {M : RawIncidence}
    (path : M.LinePathWellFormed) (full : M.IsFull)
    (atom : M.Atom) (side : Side) (edge : M.Edge)
    (incident : M.EdgeAtAtomOnSide atom side edge)
    (nonbond : M.edgeForm edge ≠ .bond) :
    M.edgeForm edge = .nonemptyEnd .free := by
  cases form : M.edgeForm edge with
  | bond => exact False.elim (nonbond form)
  | nonemptyEnd status =>
      cases status with
      | free => rfl
      | fixed =>
          exact False.elim ((M.isFull_iff_no_fixedEnd.mp full) edge form)
  | emptyEnd =>
      exact False.elim
        (path.not_edgeAtAtomOnSide_of_emptyEnd form atom side incident)

/-- The original F.top0 and G.bottom1 are distinct free nonempty ends,
for any original slot of the unique bond at F. -/
theorem incoming_mixed_free_and_distinct
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond) :
    data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) =
        .nonemptyEnd .free ∧
      data.incidence.edgeForm ((presentations G).bottomEdgeAtSlot 1) =
        .nonemptyEnd .free ∧
      (presentations F).topEdgeAtSlot 0 ≠ (presentations G).bottomEdgeAtSlot 1 := by
  have full := ActualFortyFourFixedCarriers.full_of_whole_shape data.incidence
    wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
    wellFormed.atomsHaveTwoBottomPorts shape
  have firstNonbond :
      data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) ≠ .bond := by
    intro form
    have same : (F, (0 : Fin 2)) = (G, (0 : Fin 2)) :=
      RawIncidence.definition73TopEdgeAtSlot_injective wellFormed.linePathWellFormed
        presentations ((uniqueBond _ form).trans secondBond.symm)
    exact different (congrArg Prod.fst same)
  have lastNonbond :
      data.incidence.edgeForm ((presentations G).bottomEdgeAtSlot 1) ≠ .bond := by
    intro form
    have same : (presentations G).bottomEdgeAtSlot 1 =
        (presentations F).bottomEdgeAtSlot slot :=
      (uniqueBond _ form).trans firstBond.symm
    have firstIncident := (presentations F).bottomEdgeAtSlot_incidence slot
    rw [← same] at firstIncident
    exact different (wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide
      firstIncident ((presentations G).bottomEdgeAtSlot_incidence 1))
  have firstFree := free_of_full_incident_nonbond wellFormed.linePathWellFormed
    full F .top _ ((presentations F).topEdgeAtSlot_incidence 0) firstNonbond
  have lastFree := free_of_full_incident_nonbond wellFormed.linePathWellFormed
    full G .bottom _ ((presentations G).bottomEdgeAtSlot_incidence 1) lastNonbond
  refine ⟨firstFree, lastFree, ?_⟩
  intro equal
  have endMember := (data.incidence.mem_endEdges _).mpr (Or.inl firstFree)
  have top : data.incidence.IsTopEnd ((presentations F).topEdgeAtSlot 0) := by
    exact (data.incidence.isTopEnd_iff _).mpr
      ⟨endMember, Or.inr ⟨(presentations F).topPortAtSlot 0,
        (data.incidence.mem_portsOfEdge _ _).mpr rfl,
        ((data.incidence.mem_topPortsAt F _).mp
          ((presentations F).topPortAtSlot_mem 0)).2⟩⟩
  have nonempty :
      data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) ≠ .emptyEnd := by
    rw [firstFree]
    simp
  have incidence := (presentations G).bottomEdgeAtSlot_incidence (1 : Fin 2)
  rw [← equal] at incidence
  exact wellFormed.linePathWellFormed.not_edgeAtAtomOnSide_bottom_of_topEnd
    top nonempty G incidence

/-- Actual incoming-mixed marking preserves the original molecule-data
well-formedness and leaves exactly F.top0 and G.bottom1 fixed. -/
theorem exists_markedData_wellFormed_and_fixed_shape
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond) :
    ∃ free : ∀ edge ∈
        ({(presentations F).topEdgeAtSlot 0, (presentations G).bottomEdgeAtSlot 1} :
          Finset data.incidence.Edge),
        data.incidence.edgeForm edge = .nonemptyEnd .free,
      (FixedEndMarkMoleculeData.markedData data
        {(presentations F).topEdgeAtSlot 0, (presentations G).bottomEdgeAtSlot 1}
        free).WellFormed ∧
      ∀ edge : data.incidence.Edge,
        edge ∈ (FixedEndMarkMoleculeData.markedData data
          {(presentations F).topEdgeAtSlot 0, (presentations G).bottomEdgeAtSlot 1}
          free).incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
          edge = (presentations G).bottomEdgeAtSlot 1 := by
  obtain ⟨firstFree, lastFree, _distinct⟩ :=
    incoming_mixed_free_and_distinct data wellFormed shape F G different presentations
      slot bond uniqueBond firstBond secondBond
  have free : ∀ edge ∈
      ({(presentations F).topEdgeAtSlot 0, (presentations G).bottomEdgeAtSlot 1} :
        Finset data.incidence.Edge),
      data.incidence.edgeForm edge = .nonemptyEnd .free := by
    intro edge member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl
    · exact firstFree
    · exact lastFree
  refine ⟨free, FixedEndMarkMoleculeData.markedData_wellFormed data _ free wellFormed, ?_⟩
  intro edge
  change edge ∈ (data.incidence.withFixedEndMarks
    {(presentations F).topEdgeAtSlot 0, (presentations G).bottomEdgeAtSlot 1}).fixedEndEdges ↔ _
  exact ActualFortyFourFixedCarriers.marked_fixed_iff data.incidence
    wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
    wellFormed.atomsHaveTwoBottomPorts shape
    ((presentations F).topEdgeAtSlot 0) ((presentations G).bottomEdgeAtSlot 1) edge

end

end Boltzmann.Molecule.ActualFortyFourIncomingMixedMarks
