module

public import Boltzmann.Molecule.Section14OriginalTreeFreeOwners
public import Boltzmann.Molecule.Section14BackwardPrefixSlotsAngular

/-!
# Section 14: actual free-owner updates in the original two-slot chart

The original tree itself selects the free owner and the other anchored
slot. The chart formula holds for every complete background live tuple;
no alignment is assumed and the actual branch presentation is unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule

open Classical MeasureTheory BackwardPrefixSuccessor FixedTopSlotSurface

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
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

/-- The other, anchored slot in the original two-branch presentation. -/
def section14OriginalTreeAnchorSlot (index : Fin M.data.incidence.atomCount) : Fin 2 :=
  if M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index =
    (actualBottomOwnerPair schedule presentations index).1 then 1 else 0

/-- The other actual owner line supplies the anchor of the angular step. -/
def section14OriginalTreeAnchorLine (index : Fin M.data.incidence.atomCount) : M.data.incidence.Line :=
  if M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index =
    (actualBottomOwnerPair schedule presentations index).1 then
      (actualBottomOwnerPair schedule presentations index).2
  else (actualBottomOwnerPair schedule presentations index).1

/-- Updating the ACTUAL original free owner is precisely the two-slot
chart, with the other actual owner anchored and all spectators retained. -/
theorem section14OriginalTree_free_update_chart {d : ℕ}
    (index : Fin M.data.incidence.atomCount)
    (base : Definition73LinePhaseConfiguration d M.data.incidence) (phase : PhasePoint d) :
    let B := M.section14RootBoundary uniqueRoot connected hasAtom
    let owners := actualBottomOwnerPair schedule presentations index
    let chart := definition73TwoLinePhaseMeasurableEquiv (d := d) owners.1 owners.2
      (actualBottomOwnerPair_distinct schedule B.wellFormed.linePathWellFormed presentations index)
    chart.symm (topAtSlot
      (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
      (base (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)) phase,
      (chart base).2) =
      Function.update base
        (M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index) phase := by
  dsimp only
  let B := M.section14RootBoundary uniqueRoot connected hasAtom
  let owners := actualBottomOwnerPair schedule presentations index
  let freeLine := M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index
  have distinct := actualBottomOwnerPair_distinct schedule B.wellFormed.linePathWellFormed presentations index
  have owner := M.section14OriginalTreeFreeOwner_is_owner uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index
  apply (definition73TwoLinePhaseMeasurableEquiv owners.1 owners.2 distinct).injective
  rw [MeasurableEquiv.apply_symm_apply, definition73TwoLinePhaseMeasurableEquiv_apply,
    definition73TwoLinePhaseMeasurableEquiv_apply]
  apply Prod.ext
  · unfold section14OriginalTreeAnchorSlot section14OriginalTreeAnchorLine
    by_cases first : freeLine = owners.1
    · simp only [show M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index =
          (actualBottomOwnerPair schedule presentations index).1 from first]
      change (phase, base owners.2) =
        (Function.update base owners.1 phase owners.1, Function.update base owners.1 phase owners.2)
      exact Prod.ext (Function.update_self owners.1 phase base).symm
        (Function.update_of_ne distinct.symm phase base).symm
    · have second : freeLine = owners.2 := owner.resolve_left first
      simp only [show ¬ M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule index =
          (actualBottomOwnerPair schedule presentations index).1 from first, ite_false]
      change topAtSlot 0 (base owners.1) phase =
        (Function.update base freeLine phase owners.1, Function.update base freeLine phase owners.2)
      rw [second]
      change (base owners.1, phase) =
        (Function.update base owners.2 phase owners.1, Function.update base owners.2 phase owners.2)
      exact Prod.ext (Function.update_of_ne distinct phase base).symm
        (Function.update_self owners.2 phase base).symm
  · funext line
    have different : line.1 ≠ freeLine := by
      intro equal
      rcases owner with first | second
      · exact line.2 (Or.inl (equal.trans first))
      · exact line.2 (Or.inr (equal.trans second))
    exact (Function.update_of_ne different phase base).symm

/-- The actual anchor is untouched by every earlier free-top assignment. -/
theorem section14OriginalTreeAnchor_ne_earlier
    (earlier index : Fin M.data.incidence.atomCount) (before : earlier.val < index.val) :
    M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule earlier ≠
      M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index := by
  have absent := M.section14OriginalTreeFreeOwner_ne_later uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations earlier index before
  unfold section14OriginalTreeAnchorLine
  split_ifs
  · exact absent.2
  · exact absent.1

end

end Boltzmann.Molecule.LabeledMolecule
