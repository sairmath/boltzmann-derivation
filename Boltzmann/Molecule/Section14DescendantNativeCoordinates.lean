module

public import Boltzmann.Molecule.Section14DescendantFreeTopAlignment
public import Boltzmann.Molecule.Section14DescendantScheduledOwners
public import Boltzmann.Molecule.Section14RootBoundaryFiniteCoordinates
public import Boltzmann.Molecule.Section14OriginalTreeFreeUpdate

/-!
# Proposition 14.4: actual child coordinates for the native tree recursion

The original boundary schedule and presentations are transported into the
already constructed standalone child and then into its own fixed-root
convention. Its kind, free owner and ordered bottom owners are proved to
be the original ones at the inherited original schedule position.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantNativeCoordinates
open Classical BackwardPrefixSuccessor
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

variable (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)
  (parent child : M.data.incidence.Atom) (edge : M.data.incidence.Edge)
  (via : M.data.incidence.ParentVia edge parent child)

local notation "C" => Section14DescendantRootedMolecule.rooted M.data M.wellFormed parent child edge via
local notation "cu" => Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed parent child edge via
local notation "cc" => Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed parent child edge via
local notation "ch" => Nonempty.intro (root M.data M.wellFormed child)
local notation "ca" => Section14DescendantRootedMolecule.intrinsicAllDescendants M.data M.wellFormed parent child edge via
local notation "CB" => LabeledMolecule.section14RootBoundary (C) (cu) (cc) (ch)

include allDescendants rhoZero in
private theorem childRho : (C).data.incidence.recollisionNumber (C).wellFormed.bondOrientation Finset.univ = 0 :=
  recollisionZero M.data M.wellFormed child (M.section14RootAtom uniqueRoot connected hasAtom) allDescendants rhoZero

private def sourceSchedule (original : (B).data.incidence.Definition73AtomLinearization) :
    M.data.incidence.Definition73AtomLinearization :=
  (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom).symm original

private def sourcePresentations (original : (B).data.incidence.Definition73AtomBranchPresentationFamily) :
    M.data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
  (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom).symm (original atom)

/-- The actual child-native schedule in its own one-fixed-root convention. -/
def childSchedule (original : (B).data.incidence.Definition73AtomLinearization) :
    (CB).data.incidence.Definition73AtomLinearization :=
  (C).section14RootBoundaryScheduleEquiv (cu) (cc) (ch)
    (inheritedSchedule M.data M.wellFormed child (sourceSchedule M uniqueRoot connected hasAtom original))

/-- The actual child-native presentation retains every original ordered port. -/
def childPresentations (original : (B).data.incidence.Definition73AtomBranchPresentationFamily) :
    (CB).data.incidence.Definition73AtomBranchPresentationFamily := fun atom =>
  (C).section14RootBoundaryPresentationEquiv (cu) (cc) (ch) atom
    (inheritedPresentations M.data M.wellFormed child
      (sourcePresentations M uniqueRoot connected hasAtom original) atom)

/-- The original position of each actual child-native step. -/
def childIndex (original : (B).data.incidence.Definition73AtomLinearization) : Fin (molecule M.data M.wellFormed child).incidence.atomCount ↪o Fin M.data.incidence.atomCount :=
  inheritedScheduleEmbedding M.data M.wellFormed child (sourceSchedule M uniqueRoot connected hasAtom original)

/-- Kind, free top owner and both ordered bottom owners agree at every
actual child step, with no alignment premise on either source. -/
theorem child_local_coordinates
    (index : Fin (molecule M.data M.wellFormed child).incidence.atomCount) :
    let childOrder := childSchedule M uniqueRoot connected hasAtom parent child edge via schedule
    let childPorts := childPresentations M uniqueRoot connected hasAtom parent child edge via presentations
    let originalIndex := childIndex M uniqueRoot connected hasAtom child schedule index
    let decode := fun line : (C).data.incidence.Line => ((lineEquiv M.data M.wellFormed child).symm line).1
    (CB).data.incidence.atomKind (childOrder.atomAt index) =
        (B).data.incidence.atomKind (schedule.atomAt originalIndex) ∧
      decode ((C).section14OriginalTreeFreeOwner (cu) (cc) (ch) (ca)
        (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via) childOrder index) =
        M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule originalIndex ∧
      (decode (actualBottomOwnerPair childOrder childPorts index).1,
        decode (actualBottomOwnerPair childOrder childPorts index).2) =
          actualBottomOwnerPair schedule presentations originalIndex := by
  constructor
  · exact inheritedSchedule_kind M.data M.wellFormed child
      (sourceSchedule M uniqueRoot connected hasAtom schedule) index
  constructor
  · let localAtom := (childSchedule M uniqueRoot connected hasAtom parent child edge via schedule).atomAt index
    have aligned := M.section14_descendant_free_top_alignment uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations parent child edge via ((atomEquiv M.data M.wellFormed child).symm localAtom)
    dsimp only at aligned
    simp only [Equiv.apply_symm_apply] at aligned
    have reader := inheritedSchedule_read M.data M.wellFormed child
      (sourceSchedule M uniqueRoot connected hasAtom schedule) index
    exact aligned.trans (congrArg (fun atom =>
      (M.section14OriginalTreeFreeTopLineEquiv uniqueRoot connected hasAtom allDescendants rhoZero atom).1) reader.symm)
  · exact inheritedSchedule_owners M.data M.wellFormed child
      (sourceSchedule M uniqueRoot connected hasAtom schedule)
      (sourcePresentations M uniqueRoot connected hasAtom presentations) index

end
end Boltzmann.Molecule.Section14DescendantNativeCoordinates
