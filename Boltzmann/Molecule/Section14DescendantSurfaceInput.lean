module

public import Boltzmann.Molecule.Section14DescendantSurfaceComplete

/-! # Proposition 14.4: actual descendant input product of the original reconstruction -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantNativeCoordinates
open Classical BackwardPrefixSuccessor
open Section14DescendantSubmolecule
open scoped ENNReal BigOperators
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

local notation "originalOrder" => Equiv.symm (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom) schedule
local notation "embedding" => childIndex M uniqueRoot connected hasAtom child schedule
local notation "selectedCount" => inheritedPrefixCount M.data M.wellFormed child (originalOrder)
local notation "childOrder" => childSchedule M uniqueRoot connected hasAtom parent child edge via schedule
local notation "childPorts" => childPresentations M uniqueRoot connected hasAtom parent child edge via presentations
local notation "decode" => (fun line : (C).data.incidence.Line => Subtype.val (Equiv.symm (lineEquiv M.data M.wellFormed child) line))
local notation "originalSurface" => M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
local notation "childSurface" => LabeledMolecule.section14OriginalTreeSurfaceRealization (C) (cu) (cc) (ch) (ca) (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via) (childOrder) (childPorts)

/-- The original branch's complete initial-input product equals the
input product of its independently constructed actual child. Every
particle is reindexed by the proved actual line and bottom-end bijections. -/
theorem child_surface_input_product {d : ℕ} {A : Type*} [CommMonoid A]
    (parentIsRoot : parent = M.section14RootAtom uniqueRoot connected hasAtom)
    (epsilon : ℝ) (base : M.data.incidence.Line → PhasePoint d)
    (parameters : Fin M.data.incidence.atomCount → ℝ × (HardSphere.CollisionNormal d × Velocity d))
    (input : PhasePoint d → A) :
    let count := ((originalOrder).indexOf parent).val
    let original := (originalSurface) epsilon count ((originalOrder).indexOf parent).isLt.le base
      (fun index => parameters ⟨index.val, Nat.lt_of_lt_of_le index.isLt ((originalOrder).indexOf parent).isLt.le⟩)
    let actualChild := (childSurface) epsilon (molecule M.data M.wellFormed child).incidence.atomCount le_rfl
      (fun line => base ((decode) line)) (fun index => parameters ((embedding) index))
    (∏ line ∈ Finset.univ.filter (M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf child)),
      input (original.1.2.1 ((B).wellFormed.lineEndWellFormed.bottomEndOf line))) =
      ∏ endpoint : (CB).data.incidence.BottomEnd, input (actualChild.1.2.1 endpoint) := by
  let count := ((originalOrder).indexOf parent).val
  let original := (originalSurface) epsilon count ((originalOrder).indexOf parent).isLt.le base
    (fun index => parameters ⟨index.val, Nat.lt_of_lt_of_le index.isLt ((originalOrder).indexOf parent).isLt.le⟩)
  let actualChild := (childSurface) epsilon (molecule M.data M.wellFormed child).incidence.atomCount le_rfl
    (fun line => base ((decode) line)) (fun index => parameters ((embedding) index))
  have phases := child_surface_bottom_at_root M uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations parent child edge via parentIsRoot epsilon base parameters
  have retained := Finset.prod_subtype
    (p := M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf child)) (F := inferInstance)
    (Finset.univ.filter (M.data.incidence.LineIntersectsAtomSet (M.data.incidence.descendantsOf child)))
    (fun line => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun line => input (original.1.2.1 ((B).wellFormed.lineEndWellFormed.bottomEndOf line)))
  have lines := Fintype.prod_equiv (lineEquiv M.data M.wellFormed child).symm
    (fun line => input (actualChild.1.2.1 ((CB).wellFormed.lineEndWellFormed.bottomEndOf line)))
    (fun retained => input (original.1.2.1 ((B).wellFormed.lineEndWellFormed.bottomEndOf retained.val)))
    (fun line => congrArg input (congrFun phases line).symm)
  have endpoints := Fintype.prod_equiv (CB).wellFormed.lineEndWellFormed.lineEquivBottomEnd
    (fun line => input (actualChild.1.2.1 ((CB).wellFormed.lineEndWellFormed.bottomEndOf line)))
    (fun endpoint => input (actualChild.1.2.1 endpoint)) (fun _ => rfl)
  exact retained.trans (lines.symm.trans endpoints)

end
end Boltzmann.Molecule.Section14DescendantNativeCoordinates
