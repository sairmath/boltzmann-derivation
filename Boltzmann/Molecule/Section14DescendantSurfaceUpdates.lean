module

public import Boltzmann.Molecule.Section14DescendantAngularDraw
public import Boltzmann.Molecule.Definition73LiveLineRestriction

/-! # Proposition 14.4: original angular writes in actual child coordinates -/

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

/-- Both original owner writes restrict to the actual independent child
writes, including the ordered phases of the full angular draw. -/
theorem child_surface_update {d : ℕ}
    (index : Fin (molecule M.data M.wellFormed child).incidence.atomCount)
    (epsilon : ℝ) (background : M.data.incidence.Line → PhasePoint d)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    let childOrder := childSchedule M uniqueRoot connected hasAtom parent child edge via schedule
    let childPorts := childPresentations M uniqueRoot connected hasAtom parent child edge via presentations
    let originalIndex := childIndex M uniqueRoot connected hasAtom child schedule index
    let decode := fun line : (C).data.incidence.Line => ((lineEquiv M.data M.wellFormed child).symm line).1
    let originalOwners := actualBottomOwnerPair schedule presentations originalIndex
    let childOwners := actualBottomOwnerPair childOrder childPorts index
    let originalDraw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt originalIndex))
      (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations originalIndex)
      epsilon (background (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations originalIndex)) parameters
    let childDraw := section14AngularSurfaceDraw ((CB).data.incidence.atomKind (childOrder.atomAt index))
      ((C).section14OriginalTreeAnchorSlot (cu) (cc) (ch) (ca)
        (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via) childOrder childPorts index)
      epsilon (background (decode ((C).section14OriginalTreeAnchorLine (cu) (cc) (ch) (ca)
        (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via) childOrder childPorts index))) parameters
    (fun line => Function.update (Function.update background originalOwners.1 originalDraw.2.1.2.1)
      originalOwners.2 originalDraw.2.1.2.2 (decode line)) =
    Function.update (Function.update (fun line => background (decode line)) childOwners.1 childDraw.2.1.2.1)
      childOwners.2 childDraw.2.1.2.2 := by
  let decode : (C).data.incidence.Line ↪ M.data.incidence.Line :=
    ⟨fun line => ((lineEquiv M.data M.wellFormed child).symm line).1,
      Subtype.val_injective.comp (lineEquiv M.data M.wellFormed child).symm.injective⟩
  have coordinates := child_local_coordinates M uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations parent child edge via index
  have draw := child_surface_draw M uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations parent child edge via index epsilon background parameters
  dsimp only at coordinates draw ⊢
  rw [draw, ← coordinates.2.2]
  exact LiveLineRestriction.lineRestrict_two_update decode _ _ background _

end
end Boltzmann.Molecule.Section14DescendantNativeCoordinates
