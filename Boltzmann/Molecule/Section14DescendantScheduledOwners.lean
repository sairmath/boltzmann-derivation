module

public import Boltzmann.Molecule.Section14DescendantSchedule
public import Boltzmann.Molecule.Section14DescendantIncidenceCoordinates
public import Boltzmann.Molecule.ActualRootClockDomain
public import Boltzmann.Molecule.Definition73BackwardPrefixSuccessor

/-!
# Proposition 14.4: original owner pairs at inherited child positions

The actual independent child schedule and presentation read the same C/O
kind and ordered original particle owners. These alignment facts are
produced from the original finite construction, not supplied as premises.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantSubmolecule
open Classical BackwardPrefixSuccessor
noncomputable section

variable (source : MoleculeData) (hWF : source.WellFormed) (child : source.incidence.Atom)

/-- Decoding the owner of any actual child port gives its original owner. -/
theorem port_line (port : (molecule source hWF child).incidence.Port) :
    ((lineEquiv source hWF child).symm
      ((molecule source hWF child).incidence.lineOfEdge
        ((molecule source hWF child).incidence.portEdge port))).1 =
      source.incidence.lineOfEdge (source.incidence.portEdge ((portEquiv source hWF child).symm port).1) := by
  obtain ⟨original, rfl⟩ := (portEquiv source hWF child).surjective port
  rw [(port_readers source hWF child original).2.1, edge_line, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rfl

/-- At each inherited position the actual standalone branch has exactly
the original ordered particle-owner pair. -/
theorem inheritedSchedule_owners
    (original : source.incidence.Definition73AtomLinearization)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin (molecule source hWF child).incidence.atomCount) :
    let localPair := actualBottomOwnerPair (inheritedSchedule source hWF child original)
      (inheritedPresentations source hWF child presentations) index
    (((lineEquiv source hWF child).symm localPair.1).1,
      ((lineEquiv source hWF child).symm localPair.2).1) =
        actualBottomOwnerPair original presentations
          (inheritedScheduleEmbedding source hWF child original index) := by
  have readers := inheritedPresentations_readers source hWF child presentations
    ((inheritedSchedule source hWF child original).atomAt index)
  dsimp only [actualBottomOwnerPair]
  rw [port_line, port_line, inheritedSchedule_read]
  exact Prod.ext (congrArg (fun port => source.incidence.lineOfEdge (source.incidence.portEdge port)) readers.1)
    (congrArg (fun port => source.incidence.lineOfEdge (source.incidence.portEdge port)) readers.2.1)

/-- The exact original C/O kind is retained at the same inherited position. -/
theorem inheritedSchedule_kind
    (original : source.incidence.Definition73AtomLinearization)
    (index : Fin (molecule source hWF child).incidence.atomCount) :
    (molecule source hWF child).incidence.atomKind
      ((inheritedSchedule source hWF child original).atomAt index) =
        source.incidence.atomKind (original.atomAt
          (inheritedScheduleEmbedding source hWF child original index)) := by
  rw [inheritedSchedule_read]
  simpa only [Equiv.apply_symm_apply] using atomKind source hWF child
    ((atomEquiv source hWF child).symm ((inheritedSchedule source hWF child original).atomAt index))

/-- The independent child's entire root-clock domain is the original
descendant domain on the same original clocks, with the same endpoints. -/
theorem rootClockDomain_iff (times : Definition73RealAtomTimes source.incidence) (a b : ℝ) :
    (fun atom => times ((atomEquiv source hWF child).symm atom).1) ∈
      ActualRootClockDomain.rootClockDomain (molecule source hWF child).incidence
        (root source hWF child) a b ↔
      times ∈ ActualRootClockDomain.rootClockDomain source.incidence child a b := by
  simp only [ActualRootClockDomain.rootClockDomain, Set.mem_ofPred_eq,
    allDescendants, Finset.mem_univ, forall_const]
  constructor
  · intro member
    constructor
    · intro atom below
      simpa only [Equiv.symm_apply_apply] using member.1 (atomEquiv source hWF child ⟨atom, below⟩)
    · intro parent parentBelow descendant descendantBelow related
      have localRelated := (parent_iff source hWF child ⟨parent, parentBelow⟩
        ⟨descendant, descendantBelow⟩).mpr related
      simpa only [Equiv.symm_apply_apply] using member.2
        (atomEquiv source hWF child ⟨parent, parentBelow⟩)
        (atomEquiv source hWF child ⟨descendant, descendantBelow⟩) localRelated
  · intro member
    constructor
    · intro atom
      exact member.1 _ ((atomEquiv source hWF child).symm atom).2
    · intro parent descendant related
      have originalRelated := (parent_iff source hWF child
        ((atomEquiv source hWF child).symm parent) ((atomEquiv source hWF child).symm descendant)).mp
        (by simpa only [Equiv.apply_symm_apply] using related)
      exact member.2 _ ((atomEquiv source hWF child).symm parent).2
        _ ((atomEquiv source hWF child).symm descendant).2 originalRelated

end
end Boltzmann.Molecule.Section14DescendantSubmolecule
