module

public import Boltzmann.Molecule.Section14OriginalTreeFreeBranchLines
public import Boltzmann.Molecule.Section14DescendantTopEnds

/-!
# Proposition 14.4: the actual child inherits the original free coordinate

The independently rooted child uses exactly the original free top at every
retained atom. Its entering bond becomes its fixed root, while every old
free coordinate remains complementary. This is a geometric consequence
of the actual constructors, not an assumed coordinate correspondence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical RetainedFixedTopDisintegration
open Section14DescendantSubmolecule
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
  (allDescendants : M.data.incidence.descendantsOf
    (M.section14RootAtom uniqueRoot connected hasAtom) = Finset.univ)
  (rhoZero : M.data.incidence.recollisionNumber M.wellFormed.bondOrientation Finset.univ = 0)

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)

/-- The child's actual atom-indexed free top is the very same original
particle line as the original tree's free top at that retained atom. -/
theorem section14_descendant_free_top_alignment
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (presentations : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    (parent child : M.data.incidence.Atom) (edge : M.data.incidence.Edge)
    (via : M.data.incidence.ParentVia edge parent child)
    (atom : RetainedSubmoleculeAtom M.data (M.data.incidence.descendantsOf child)) :
    let C := Section14DescendantRootedMolecule.rooted M.data M.wellFormed parent child edge via
    let cu := Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed parent child edge via
    let cc := Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed parent child edge via
    let ch : Nonempty C.data.incidence.Atom := ⟨root M.data M.wellFormed child⟩
    let ca := Section14DescendantRootedMolecule.intrinsicAllDescendants M.data M.wellFormed parent child edge via
    let cr : C.data.incidence.recollisionNumber C.wellFormed.bondOrientation Finset.univ = 0 :=
      recollisionZero M.data M.wellFormed child (M.section14RootAtom uniqueRoot connected hasAtom) allDescendants rhoZero
    ((lineEquiv M.data M.wellFormed child).symm
      ((C.section14OriginalTreeFreeTopLineEquiv cu cc ch ca cr)
        (atomEquiv M.data M.wellFormed child atom)).1).1 =
      (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero atom.1).1 := by
  let C := Section14DescendantRootedMolecule.rooted M.data M.wellFormed parent child edge via
  let cu := Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed parent child edge via
  let cc := Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed parent child edge via
  let ch : Nonempty C.data.incidence.Atom := ⟨root M.data M.wellFormed child⟩
  let ca := Section14DescendantRootedMolecule.intrinsicAllDescendants M.data M.wellFormed parent child edge via
  have cr : C.data.incidence.recollisionNumber C.wellFormed.bondOrientation Finset.univ = 0 :=
    recollisionZero M.data M.wellFormed child (M.section14RootAtom uniqueRoot connected hasAtom) allDescendants rhoZero
  let CB := C.section14RootBoundary cu cc ch
  let oldLine := M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero atom.1
  obtain ⟨port, portMember, attached⟩ := M.section14OriginalTreeFreeTopLineEquiv_top_at_atom
    uniqueRoot connected hasAtom allDescendants rhoZero atom.1
  have originalMember : port ∈ M.data.incidence.topPortsAt atom.1 := portMember
  have portAtom := ((M.data.incidence.mem_topPortsAt atom.1 port).mp originalMember).1
  let retained : RetainedSubmoleculePort M.data (M.data.incidence.descendantsOf child) :=
    ⟨port, portAtom ▸ atom.2⟩
  have oldTop : M.data.incidence.IsTopEnd (M.data.incidence.portEdge port) :=
    (M.section14RootBoundary_isEndOnSide_iff uniqueRoot connected hasAtom .top _).mp
      (attached.symm ▸ ((B).wellFormed.lineEndWellFormed.topEndOf oldLine.1).2)
  have oldOwner : M.data.incidence.lineOfEdge (M.data.incidence.portEdge port) = oldLine.1 :=
    (congrArg (B).data.incidence.lineOfEdge attached).trans
      ((B).wellFormed.lineEndWellFormed.lineOfEdge_topEndOf oldLine.1)
  let mappedEnd : C.data.incidence.TopEnd :=
    ⟨edgeEquiv M.data M.wellFormed child retained.edge,
      topEnd_map M.data M.wellFormed child retained.edge oldTop⟩
  let mappedLine := C.data.incidence.lineOfEdge mappedEnd.1
  have decodeLine : ((lineEquiv M.data M.wellFormed child).symm mappedLine).1 = oldLine.1 := by
    change ((lineEquiv M.data M.wellFormed child).symm
      ((molecule M.data M.wellFormed child).incidence.lineOfEdge
        (edgeEquiv M.data M.wellFormed child retained.edge))).1 = oldLine.1
    rw [edge_line, Equiv.symm_apply_apply]
    exact oldOwner
  have notRoot : mappedLine ≠ C.section14RootLine cu := by
    intro same
    have decoded := congrArg (fun line : C.data.incidence.Line =>
      ((lineEquiv M.data M.wellFormed child).symm line).1) same
    have rootDecoded : ((lineEquiv M.data M.wellFormed child).symm (C.section14RootLine cu)).1 =
        M.data.incidence.lineOfEdge edge := by
      rw [Section14DescendantRootedMolecule.intrinsicRootLine]
      exact Section14DescendantRootedMolecule.rootLine_original M.data M.wellFormed parent child edge via
    exact M.section14OriginalTreeFreeTop_ne_entering_line uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations parent child edge via atom.1 atom.2
      (decodeLine.symm.trans (decoded.trans rootDecoded))
  let newLine : ComplementTopLine CB.wellFormed.linePathWellFormed := ⟨mappedLine, by
    intro fixed
    have same := (C.section14RootBoundary_fixed_iff cu cc ch _).mp
      ((CB.data.incidence.mem_fixedEndEdges _).mp fixed)
    have owners := congrArg C.data.incidence.lineOfEdge same
    exact notRoot ((CB.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf mappedLine).symm.trans
      (owners.trans (C.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf (C.section14RootLine cu))))⟩
  have topReader : (CB.wellFormed.lineEndWellFormed.topEndOf mappedLine).1 = mappedEnd.1 :=
    (C.section14RootBoundary_end_readers cu cc ch mappedLine).2.trans
      (congrArg Subtype.val (C.wellFormed.lineEndWellFormed.topEndOf_lineOfEdge mappedEnd))
  have originalAt : M.data.incidence.EdgeAtAtomOnSide atom.1 .top retained.edge.1 :=
    ⟨port, originalMember, rfl⟩
  have mappedAt := (edgeAt_iff M.data M.wellFormed child atom .top retained.edge).mpr originalAt
  have atTop : CB.data.incidence.EdgeAtAtomOnSide (atomEquiv M.data M.wellFormed child atom) .top
      (CB.wellFormed.lineEndWellFormed.topEndOf newLine.1).1 := by
    change CB.data.incidence.EdgeAtAtomOnSide (atomEquiv M.data M.wellFormed child atom) .top
      (CB.wellFormed.lineEndWellFormed.topEndOf mappedLine).1
    rw [topReader]
    exact mappedAt
  have aligned := C.section14OriginalTreeFreeTopLineEquiv_unique cu cc ch ca cr
    (atomEquiv M.data M.wellFormed child atom) newLine atTop
  exact (congrArg (fun line : ComplementTopLine CB.wellFormed.linePathWellFormed =>
    ((lineEquiv M.data M.wellFormed child).symm line.1).1) aligned).trans decodeLine

end
end Boltzmann.Molecule.LabeledMolecule
