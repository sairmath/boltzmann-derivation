module

public import Boltzmann.Molecule.ActualFortyFourFixedCarriers
public import Boltzmann.Molecule.FixedEndMarkMoleculeData
public import Boltzmann.Molecule.Definition73EdgeOutputDecomposition

/-!
# The literal two-top marks in an actual whole-{44} molecule

Locked arXiv:2408.07818v3, Definition 8.11(5), printed page 71, and
Proposition 9.3(3), printed pages 78 and 83. In the original two-atom
presentation with unique bond F.bottom1 = G.top0, the selected labels are
F.top0 and G.top1. Their free nonempty-end forms and their distinctness
are derived, not assumptions. The proof only needs the top-side bond
readback G.top0 = bond; the bottom-side readback is not needed here.

Whole-{44} shape supplies fullness. Actual top incidence excludes empty
ends locally, without excluding isolated empty particle lines. Marking
the pair then preserves the original molecule's well-formedness and
leaves exactly these two fixed edges. All atom kinds, original edge
identities, layer data and initial links remain those of the marked-data
construction. No regularity, marked {33A} classification, conditioned
source factorization or analytic gain is claimed by this structural step.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFortyFourTwoTopMarks

open Classical

noncomputable section

private theorem free_of_full_top_nonbond {M : RawIncidence}
    (path : M.LinePathWellFormed) (full : M.IsFull)
    (atom : M.Atom) (edge : M.Edge)
    (incident : M.EdgeAtAtomOnSide atom .top edge)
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
        (path.not_edgeAtAtomOnSide_of_emptyEnd form atom .top incident)

/-- The original F.top0 and G.top1 are distinct free nonempty ends.
No global absence of empty edges or separately supplied fullness is used. -/
theorem two_top_free_and_distinct
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond) :
    data.incidence.edgeForm ((presentations F).topEdgeAtSlot 0) =
        .nonemptyEnd .free ∧
      data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) =
        .nonemptyEnd .free ∧
      (presentations F).topEdgeAtSlot 0 ≠ (presentations G).topEdgeAtSlot 1 := by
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
      data.incidence.edgeForm ((presentations G).topEdgeAtSlot 1) ≠ .bond := by
    intro form
    have same : (1 : Fin 2) = 0 :=
      (presentations G).topEdgeAtSlot_injective wellFormed.linePathWellFormed
        ((uniqueBond _ form).trans secondBond.symm)
    exact (by decide : (1 : Fin 2) ≠ 0) same
  refine ⟨free_of_full_top_nonbond wellFormed.linePathWellFormed full F _
    ((presentations F).topEdgeAtSlot_incidence 0) firstNonbond,
    free_of_full_top_nonbond wellFormed.linePathWellFormed full G _
      ((presentations G).topEdgeAtSlot_incidence 1) lastNonbond, ?_⟩
  intro equal
  have same : (F, (0 : Fin 2)) = (G, (1 : Fin 2)) :=
    RawIncidence.definition73TopEdgeAtSlot_injective wellFormed.linePathWellFormed
      presentations equal
  exact different (congrArg Prod.fst same)

/-- The literal two-top marks admit the existing actual molecule-data
construction, whose well-formedness and exact fixed carrier are proved. -/
theorem exists_markedData_wellFormed_and_fixed_shape
    (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (uniqueBond : ∀ edge, data.incidence.edgeForm edge = .bond → edge = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond) :
    ∃ free : ∀ edge ∈
        ({(presentations F).topEdgeAtSlot 0, (presentations G).topEdgeAtSlot 1} :
          Finset data.incidence.Edge),
        data.incidence.edgeForm edge = .nonemptyEnd .free,
      (FixedEndMarkMoleculeData.markedData data
        {(presentations F).topEdgeAtSlot 0, (presentations G).topEdgeAtSlot 1}
        free).WellFormed ∧
      ∀ edge : data.incidence.Edge,
        edge ∈ (FixedEndMarkMoleculeData.markedData data
          {(presentations F).topEdgeAtSlot 0, (presentations G).topEdgeAtSlot 1}
          free).incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
          edge = (presentations G).topEdgeAtSlot 1 := by
  obtain ⟨firstFree, lastFree, _distinct⟩ :=
    two_top_free_and_distinct data wellFormed shape F G different presentations
      bond uniqueBond secondBond
  have free : ∀ edge ∈
      ({(presentations F).topEdgeAtSlot 0, (presentations G).topEdgeAtSlot 1} :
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
    {(presentations F).topEdgeAtSlot 0, (presentations G).topEdgeAtSlot 1}).fixedEndEdges ↔ _
  exact ActualFortyFourFixedCarriers.marked_fixed_iff data.incidence
    wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
    wellFormed.atomsHaveTwoBottomPorts shape
    ((presentations F).topEdgeAtSlot 0) ((presentations G).topEdgeAtSlot 1) edge

end

end Boltzmann.Molecule.ActualFortyFourTwoTopMarks
