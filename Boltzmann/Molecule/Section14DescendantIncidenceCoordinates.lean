module

public import Boltzmann.Molecule.Section14DescendantSubmolecule
public import Boltzmann.Molecule.AllLineAtomPrefixBranchPresentation
public import Boltzmann.Molecule.ComponentRestrictionTargetBranchPresentation

/-!
# Proposition 14.4: literal branch lines and ordered ports

These are coordinate readers for the already constructed actual child.
They reuse its existing prefix and component restriction, without choosing
another submolecule or assuming an alignment of the local collision inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantSubmolecule
open Classical
noncomputable section

variable (source : MoleculeData) (hWF : source.WellFormed) (child : source.incidence.Atom)

private theorem descendantClosed {ancestor descendant : source.incidence.Atom}
    (member : ancestor ∈ source.incidence.descendantsOf child)
    (below : source.incidence.IsDescendant descendant ancestor) :
    descendant ∈ source.incidence.descendantsOf child :=
  (source.incidence.mem_descendantsOf child descendant).mpr
    (RawIncidence.IsDescendant.trans source.incidence below
      ((source.incidence.mem_descendantsOf child ancestor).mp member))

private abbrev originalPrefix := source.allLineAtomPrefixOriginalBoundsMolecule hWF
  (source.incidence.descendantsOf child) (descendantClosed source child)

private theorem originalPrefixWF : (originalPrefix source hWF child).WellFormed :=
  source.allLineAtomPrefixOriginalBoundsMolecule_wellFormed hWF
    (source.incidence.descendantsOf child) (descendantClosed source child)

private def rootComponent : (originalPrefix source hWF child).incidence.MoleculeComponent :=
  let P := originalPrefix source hWF child
  let root := source.allLineAtomPrefixAtomEquivIdentity (source.incidence.descendantsOf child)
    ⟨child, source.incidence.self_mem_descendantsOf child⟩
  P.incidence.moleculeComponentOfEdge
    (P.incidence.portEdge (P.incidence.bottomPortPair
      (originalPrefixWF source hWF child).atomsHaveTwoBottomPorts root).first)

private def actualRestriction : ComponentRestrictionRealization
    (originalPrefix source hWF child) (molecule source hWF child) {rootComponent source hWF child} :=
  ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
    (originalPrefixWF source hWF child) {rootComponent source hWF child}

private theorem retainedEdgeLine (edge : RetainedSubmoleculeEdge source (source.incidence.descendantsOf child)) :
    source.incidence.LineIntersectsAtomSet (source.incidence.descendantsOf child)
      (source.incidence.lineOfEdge edge.1) := by
  obtain ⟨port, atEdge, member⟩ := edge.2
  exact ⟨source.incidence.portAtom port, member,
    ⟨port, rfl, congrArg source.incidence.lineOfEdge atEdge⟩⟩

/-- Every actual child edge keeps its precise original particle-line owner. -/
theorem edge_line (edge : RetainedSubmoleculeEdge source (source.incidence.descendantsOf child)) :
    (molecule source hWF child).incidence.lineOfEdge (edgeEquiv source hWF child edge) =
      lineEquiv source hWF child ⟨source.incidence.lineOfEdge edge.1, retainedEdgeLine source child edge⟩ := by
  change (molecule source hWF child).incidence.lineOfEdge
    ((actualRestriction source hWF child).edgeEquiv _) = (actualRestriction source hWF child).lineEquiv _
  rw [(actualRestriction source hWF child).lineOfEdge_map]
  apply congrArg (actualRestriction source hWF child).lineEquiv
  apply Subtype.ext
  exact source.allLineAtomPrefixRawIncidence_lineOfEdge_naming (source.incidence.descendantsOf child) (.inl edge)

private theorem decode_port (port : (molecule source hWF child).incidence.Port) :
    ((portEquiv source hWF child).symm port).1 =
      ((source.allLineAtomPrefixPortEquivIdentity (source.incidence.descendantsOf child)).symm
        ((actualRestriction source hWF child).portEquiv.symm port).1).1 := by
  obtain ⟨original, rfl⟩ := (portEquiv source hWF child).surjective port
  simp only [Equiv.symm_apply_apply]
  change original.1 = ((source.allLineAtomPrefixPortEquivIdentity _).symm
    (((actualRestriction source hWF child).portEquiv.symm
      ((actualRestriction source hWF child).portEquiv _)).1)).1
  simp only [Equiv.symm_apply_apply]
  change original.1 = ((source.allLineAtomPrefixPortEquivIdentity _).symm
    (source.allLineAtomPrefixPortEquivIdentity _ original)).1
  rw [Equiv.symm_apply_apply]

/-- The genuine target presentation retaining the original four ports
in their original order. Both existing transports are used literally. -/
def inheritedPresentations (original : source.incidence.Definition73AtomBranchPresentationFamily) :
    (molecule source hWF child).incidence.Definition73AtomBranchPresentationFamily := fun atom =>
  (actualRestriction source hWF child).targetAtomBranchPresentation
    (source.allLineAtomPrefixBranchPresentationFamily (source.incidence.descendantsOf child) original
      ((actualRestriction source hWF child).atomEquiv.symm atom).1)

/-- All four inverse port readers agree exactly with the original
presentation at the decoded original atom. -/
theorem inheritedPresentations_readers
    (original : source.incidence.Definition73AtomBranchPresentationFamily)
    (atom : (molecule source hWF child).incidence.Atom) :
    let p := inheritedPresentations source hWF child original atom
    let q := original ((atomEquiv source hWF child).symm atom).1
    ((portEquiv source hWF child).symm p.bottomFirst).1 = q.bottomFirst ∧
      ((portEquiv source hWF child).symm p.bottomSecond).1 = q.bottomSecond ∧
      ((portEquiv source hWF child).symm p.topFirst).1 = q.topFirst ∧
      ((portEquiv source hWF child).symm p.topSecond).1 = q.topSecond := by
  let R := actualRestriction source hWF child
  let p := source.allLineAtomPrefixBranchPresentationFamily (source.incidence.descendantsOf child) original
    (R.atomEquiv.symm atom).1
  have direct := R.targetAtomBranchPresentation_source_direct p
  have readers := source.allLineAtomPrefixBranchPresentationFamily_readers
    (source.incidence.descendantsOf child) original (R.atomEquiv.symm atom).1
  dsimp only
  simp only [decode_port]
  change
    ((source.allLineAtomPrefixPortEquivIdentity _).symm (R.portEquiv.symm (R.targetAtomBranchPresentation p).bottomFirst).1).1 = _ ∧
    ((source.allLineAtomPrefixPortEquivIdentity _).symm (R.portEquiv.symm (R.targetAtomBranchPresentation p).bottomSecond).1).1 = _ ∧
    ((source.allLineAtomPrefixPortEquivIdentity _).symm (R.portEquiv.symm (R.targetAtomBranchPresentation p).topFirst).1).1 = _ ∧
    ((source.allLineAtomPrefixPortEquivIdentity _).symm (R.portEquiv.symm (R.targetAtomBranchPresentation p).topSecond).1).1 = _
  change
    (R.portEquiv.symm (R.targetAtomBranchPresentation p).bottomFirst).1 = p.bottomFirst ∧
    (R.portEquiv.symm (R.targetAtomBranchPresentation p).bottomSecond).1 = p.bottomSecond ∧
    (R.portEquiv.symm (R.targetAtomBranchPresentation p).topFirst).1 = p.topFirst ∧
    (R.portEquiv.symm (R.targetAtomBranchPresentation p).topSecond).1 = p.topSecond at direct
  rw [direct.1, direct.2.1, direct.2.2.1, direct.2.2.2]
  exact readers.2

end
end Boltzmann.Molecule.Section14DescendantSubmolecule
