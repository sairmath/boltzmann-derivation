module

public import Boltzmann.Molecule.Section14DescendantNativeCoordinates
public import Boltzmann.Molecule.Section14AngularSurfaceForm

/-!
# Proposition 14.4: actual child angular draw agrees with the original

The inherited kind and owner data determine the very same anchored slot.
The full native surface draw, including both outputs, time and flux, then
agrees pointwise for every background, parameter triple and diameter.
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

/-- The actual anchored slot and its particle line are unchanged when
an original step is read in its independently constructed child. -/
theorem child_anchor_coordinates
    (index : Fin (molecule M.data M.wellFormed child).incidence.atomCount) :
    let childOrder := childSchedule M uniqueRoot connected hasAtom parent child edge via schedule
    let childPorts := childPresentations M uniqueRoot connected hasAtom parent child edge via presentations
    let originalIndex := childIndex M uniqueRoot connected hasAtom child schedule index
    let decode := fun line : (C).data.incidence.Line => ((lineEquiv M.data M.wellFormed child).symm line).1
    (C).section14OriginalTreeAnchorSlot (cu) (cc) (ch) (ca)
        (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via) childOrder childPorts index =
      M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations originalIndex ∧
    decode ((C).section14OriginalTreeAnchorLine (cu) (cc) (ch) (ca)
        (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via) childOrder childPorts index) =
      M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations originalIndex := by
  let childOrder := childSchedule M uniqueRoot connected hasAtom parent child edge via schedule
  let childPorts := childPresentations M uniqueRoot connected hasAtom parent child edge via presentations
  let originalIndex := childIndex M uniqueRoot connected hasAtom child schedule index
  let decode := fun line : (C).data.incidence.Line => ((lineEquiv M.data M.wellFormed child).symm line).1
  let childOwners := actualBottomOwnerPair childOrder childPorts index
  let originalOwners := actualBottomOwnerPair schedule presentations originalIndex
  let childFree := (C).section14OriginalTreeFreeOwner (cu) (cc) (ch) (ca)
    (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via) childOrder index
  let originalFree := M.section14OriginalTreeFreeOwner uniqueRoot connected hasAtom allDescendants rhoZero schedule originalIndex
  have data := child_local_coordinates M uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations parent child edge via index
  have free : decode childFree = originalFree := data.2.1
  have first : decode childOwners.1 = originalOwners.1 := congrArg Prod.fst data.2.2
  have second : decode childOwners.2 = originalOwners.2 := congrArg Prod.snd data.2.2
  have injective : Function.Injective decode :=
    Subtype.val_injective.comp (lineEquiv M.data M.wellFormed child).symm.injective
  have condition : childFree = childOwners.1 ↔ originalFree = originalOwners.1 := by
    constructor
    · intro same
      exact free.symm.trans ((congrArg decode same).trans first)
    · intro same
      exact injective (free.trans (same.trans first.symm))
  change (if childFree = childOwners.1 then (1 : Fin 2) else 0) =
      (if originalFree = originalOwners.1 then (1 : Fin 2) else 0) ∧
    decode (if childFree = childOwners.1 then childOwners.2 else childOwners.1) =
      (if originalFree = originalOwners.1 then originalOwners.2 else originalOwners.1)
  by_cases same : childFree = childOwners.1
  · simp only [ite_eq_left same, ite_eq_left (condition.mp same)]
    exact ⟨True.intro, second⟩
  · simp only [ite_eq_right same, ite_eq_right (fun equal => same (condition.mpr equal))]
    exact ⟨True.intro, first⟩

/-- The entire actual angular draw commutes with restriction to the
independent child: partner top, physical signed clock, both ordered
bottom phases and the flux agree for every diameter, including zero. -/
theorem child_surface_draw {d : ℕ}
    (index : Fin (molecule M.data M.wellFormed child).incidence.atomCount)
    (epsilon : ℝ) (background : M.data.incidence.Line → PhasePoint d)
    (parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    let childOrder := childSchedule M uniqueRoot connected hasAtom parent child edge via schedule
    let childPorts := childPresentations M uniqueRoot connected hasAtom parent child edge via presentations
    let originalIndex := childIndex M uniqueRoot connected hasAtom child schedule index
    let decode := fun line : (C).data.incidence.Line => ((lineEquiv M.data M.wellFormed child).symm line).1
    section14AngularSurfaceDraw ((CB).data.incidence.atomKind (childOrder.atomAt index))
      ((C).section14OriginalTreeAnchorSlot (cu) (cc) (ch) (ca)
        (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via) childOrder childPorts index)
      epsilon (background (decode ((C).section14OriginalTreeAnchorLine (cu) (cc) (ch) (ca)
        (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via) childOrder childPorts index))) parameters =
    section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt originalIndex))
      (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations originalIndex)
      epsilon (background (M.section14OriginalTreeAnchorLine uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations originalIndex)) parameters := by
  have data := child_local_coordinates M uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations parent child edge via index
  have anchor := child_anchor_coordinates M uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations parent child edge via index
  dsimp only
  have anchorLine := anchor.2
  dsimp only at anchorLine
  rw [data.1, anchor.1, anchorLine]

end
end Boltzmann.Molecule.Section14DescendantNativeCoordinates
