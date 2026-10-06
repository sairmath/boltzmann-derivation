module

public import Boltzmann.Molecule.Section14OriginalTopPrefixFreshness
public import Boltzmann.Molecule.Section14RootBoundaryGeometry

/-!
# Proposition 14.4: the original free top belongs to its descendant branch

The actual free-top coordinate is uniquely determined by its top incidence.
For an atom in a child subtree its original free line cannot be the entering
parent-bond line. This follows from the original schedule and top-end
freshness, and is needed when that entering line becomes the child root.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical BackwardPrefixSuccessor
open RetainedFixedTopDisintegration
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

/-- Any complementary original top end incident to this atom is its
actual atom-indexed free coordinate. No presentation choice remains. -/
theorem section14OriginalTreeFreeTopLineEquiv_unique (atom : M.data.incidence.Atom)
    (line : ComplementTopLine (B).wellFormed.linePathWellFormed)
    (attached : (B).data.incidence.EdgeAtAtomOnSide atom .top
      ((B).wellFormed.lineEndWellFormed.topEndOf line.1).1) :
    M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero atom = line := by
  let coordinates := M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero
  let other := coordinates.symm line
  have incident := M.section14OriginalTreeFreeTopLineEquiv_top_at_atom
    uniqueRoot connected hasAtom allDescendants rhoZero other
  have value : coordinates other = line := coordinates.apply_symm_apply line
  change (B).data.incidence.EdgeAtAtomOnSide other .top
    ((B).wellFormed.lineEndWellFormed.topEndOf (coordinates other).1).1 at incident
  rw [value] at incident
  have same := (B).wellFormed.linePathWellFormed.eq_atom_of_edgeAtAtomOnSide attached incident
  exact (congrArg coordinates same).trans value

/-- A descendant's actual free top never lies on the original bond that
enters its branch. The latter can therefore be fixed as the child root
without removing any inherited free coordinate. -/
theorem section14OriginalTreeFreeTop_ne_entering_line
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (presentations : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    (parent child : M.data.incidence.Atom) (edge : M.data.incidence.Edge)
    (via : M.data.incidence.ParentVia edge parent child)
    (atom : M.data.incidence.Atom) (below : atom ∈ M.data.incidence.descendantsOf child) :
    (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero atom).1 ≠
      M.data.incidence.lineOfEdge edge := by
  have before : M.data.incidence.Precedes atom parent :=
    Relation.TransGen.head' ⟨edge, via⟩ ((M.data.incidence.mem_descendantsOf child atom).mp below)
  have boundaryBefore : (B).data.incidence.Precedes atom parent :=
    Relation.TransGen.mono (fun first second step =>
      (M.section14RootBoundary_parent_iff uniqueRoot connected hasAtom first second).mpr step) _ _ before
  have earlier := schedule.indexOf_lt_of_precedes boundaryBefore
  have different := M.section14OriginalTreeFreeTop_ne_later_owners uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations (schedule.indexOf atom) (schedule.indexOf parent) earlier
  simp only [RawIncidence.Definition73AtomLinearization.atomAt_indexOf, actualBottomOwnerPair] at different
  obtain ⟨port, atParent, atEdge⟩ := via.2.1
  have member : port ∈ (B).data.incidence.bottomPortsAt parent := atParent
  rcases (presentations parent).bottom_exhaustive port member with first | second
  · intro equal
    apply different.1
    have owner : M.data.incidence.lineOfEdge edge =
        M.data.incidence.lineOfEdge (M.data.incidence.portEdge (presentations parent).bottomFirst) :=
      congrArg M.data.incidence.lineOfEdge (atEdge.symm.trans (congrArg M.data.incidence.portEdge first))
    exact equal.trans (owner.trans (congrArg (fun current : (B).data.incidence.Atom =>
      (B).data.incidence.lineOfEdge ((B).data.incidence.portEdge (presentations current).bottomFirst))
      (schedule.atomAt_indexOf parent)).symm)
  · intro equal
    apply different.2
    have owner : M.data.incidence.lineOfEdge edge =
        M.data.incidence.lineOfEdge (M.data.incidence.portEdge (presentations parent).bottomSecond) :=
      congrArg M.data.incidence.lineOfEdge (atEdge.symm.trans (congrArg M.data.incidence.portEdge second))
    exact equal.trans (owner.trans (congrArg (fun current : (B).data.incidence.Atom =>
      (B).data.incidence.lineOfEdge ((B).data.incidence.portEdge (presentations current).bottomSecond))
      (schedule.atomAt_indexOf parent)).symm)

end
end Boltzmann.Molecule.LabeledMolecule
