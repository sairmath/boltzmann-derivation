module

public import Boltzmann.Molecule.Section14OriginalTopPrefixFreshness

/-!
# Original tree free owners in the actual atom schedule

The existing free-top chart and actual schedule give an injective original
line for every index. Its actual top incidence proves it is one of that
atom's two owner lines. The proved frontier invariant excludes it from
both owners at later indices. These are geometric producers for applying
the two-slot angular recursion, not assumed coordinate alignment.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical BackwardPrefixSuccessor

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
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)

/-- The actual free top's original owner line at each actual schedule index. -/
def section14OriginalTreeFreeOwner (index : Fin M.data.incidence.atomCount) : M.data.incidence.Line :=
  ((M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero)
    (schedule.atomAt index)).1

/-- Different scheduled atoms have different original free top owners. -/
theorem section14OriginalTreeFreeOwner_injective :
    Function.Injective (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule) := by
  intro first second equal
  apply schedule.atomAt.injective
  apply (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero).injective
  exact Subtype.ext equal

/-- The selected original free coordinate is one of the SAME two owner
lines used by the actual backward step, in its original presentation. -/
theorem section14OriginalTreeFreeOwner_is_owner
    (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (index : Fin M.data.incidence.atomCount) :
    M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index =
        (actualBottomOwnerPair schedule presentations index).1 ∨
      M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index =
        (actualBottomOwnerPair schedule presentations index).2 := by
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let freeLine := M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index
  obtain ⟨port, member, attached⟩ := M.section14OriginalTreeFreeTopLineEquiv_top_at_atom
    uniqueRoot connected hasAtom allDescendants rhoZero (schedule.atomAt index)
  have owner : B.data.incidence.lineOfEdge (B.data.incidence.portEdge port) = freeLine :=
    (congrArg B.data.incidence.lineOfEdge attached).trans
      (B.wellFormed.lineEndWellFormed.lineOfEdge_topEndOf freeLine)
  let p := presentations (schedule.atomAt index)
  rcases p.top_exhaustive port member with first | second
  · exact Or.inl (owner.symm.trans
      ((congrArg (fun port => B.data.incidence.lineOfEdge (B.data.incidence.portEdge port)) first).trans
        p.first_serial.2.2.symm))
  · exact Or.inr (owner.symm.trans
      ((congrArg (fun port => B.data.incidence.lineOfEdge (B.data.incidence.portEdge port)) second).trans
        p.second_serial.2.2.symm))

/-- Every earlier active free input is disjoint from both actual owners
of the current angular step; no freshness certificate is supplied. -/
theorem section14OriginalTreeFreeOwner_ne_later
    (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
    (index later : Fin M.data.incidence.atomCount) (before : index.val < later.val) :
    M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index ≠
        (actualBottomOwnerPair schedule presentations later).1 ∧
      M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index ≠
        (actualBottomOwnerPair schedule presentations later).2 :=
  M.section14OriginalTreeFreeTop_ne_later_owners uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations index later before

end

end Boltzmann.Molecule.LabeledMolecule
