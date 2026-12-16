module

public import Boltzmann.Molecule.Section14DescendantSurfaceFlux

/-! # Proposition 14.4: actual complete child reconstructions at the original root -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14DescendantNativeCoordinates
open Classical BackwardPrefixSuccessor
open Section14DescendantSubmolecule
open scoped ENNReal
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

/-- At its entering parent, the prefix is the complete independent child
flux, with one original parameter triple for every retained child atom. -/
theorem childPrefixFlux_at_parent {d : ℕ} (epsilon : ℝ)
    (base : M.data.incidence.Line → PhasePoint d)
    (parameters : Fin M.data.incidence.atomCount → ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    childPrefixFlux M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations parent child edge via
      epsilon ((originalOrder).indexOf parent).val base parameters =
    ((childSurface) epsilon (molecule M.data M.wellFormed child).incidence.atomCount le_rfl
      (fun line => base ((decode) line)) (fun index => parameters ((embedding) index))).2 := by
  have full := inheritedPrefixCount_at_parent M.data M.wellFormed child (originalOrder) parent ⟨edge, via⟩
  let count := ((originalOrder).indexOf parent).val
  let bound := inheritedPrefixCount_le M.data M.wellFormed child (originalOrder) count
  exact congrArg (fun position : Fin ((molecule M.data M.wellFormed child).incidence.atomCount + 1) =>
    ((childSurface) epsilon position.val (Nat.le_of_lt_succ position.isLt) (fun line => base ((decode) line))
      (fun index => parameters ((embedding) ⟨index.val, Nat.lt_of_lt_of_le index.isLt (Nat.le_of_lt_succ position.isLt)⟩))).2)
    (show (⟨(selectedCount) count, Nat.lt_succ_of_le bound⟩ :
      Fin ((molecule M.data M.wellFormed child).incidence.atomCount + 1)) =
      ⟨(molecule M.data M.wellFormed child).incidence.atomCount, Nat.lt_succ_self _⟩ from Fin.ext full)

/-- Just before the original root, the restricted original bottom tuple
is the complete actual independent child's bottom tuple. -/
theorem child_surface_bottom_at_root {d : ℕ}
    (parentIsRoot : parent = M.section14RootAtom uniqueRoot connected hasAtom)
    (epsilon : ℝ) (base : M.data.incidence.Line → PhasePoint d)
    (parameters : Fin M.data.incidence.atomCount → ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    let count := ((originalOrder).indexOf parent).val
    (fun line => ((originalSurface) epsilon count ((originalOrder).indexOf parent).isLt.le base
      (fun index => parameters ⟨index.val, Nat.lt_of_lt_of_le index.isLt ((originalOrder).indexOf parent).isLt.le⟩)).1.2.1
      ((B).wellFormed.lineEndWellFormed.bottomEndOf ((decode) line))) =
    (fun line => ((childSurface) epsilon (molecule M.data M.wellFormed child).incidence.atomCount le_rfl
      (fun line => base ((decode) line)) (fun index => parameters ((embedding) index))).1.2.1
      ((CB).wellFormed.lineEndWellFormed.bottomEndOf line)) := by
  let count := ((originalOrder).indexOf parent).val
  let bound := inheritedPrefixCount_le M.data M.wellFormed child (originalOrder) count
  have prefixEquality := child_surface_bottom M uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
    parent child edge via parentIsRoot epsilon count ((originalOrder).indexOf parent).isLt.le le_rfl base
    (fun index => parameters ⟨index.val, Nat.lt_of_lt_of_le index.isLt ((originalOrder).indexOf parent).isLt.le⟩)
  have full := inheritedPrefixCount_at_parent M.data M.wellFormed child (originalOrder) parent ⟨edge, via⟩
  exact prefixEquality.trans (congrArg (fun position : Fin ((molecule M.data M.wellFormed child).incidence.atomCount + 1) =>
    fun line => ((childSurface) epsilon position.val (Nat.le_of_lt_succ position.isLt) (fun line => base ((decode) line))
      (fun index => parameters ((embedding) ⟨index.val, Nat.lt_of_lt_of_le index.isLt (Nat.le_of_lt_succ position.isLt)⟩))).1.2.1
      ((CB).wellFormed.lineEndWellFormed.bottomEndOf line))
    (show (⟨(selectedCount) count, Nat.lt_succ_of_le bound⟩ :
      Fin ((molecule M.data M.wellFormed child).incidence.atomCount + 1)) =
      ⟨(molecule M.data M.wellFormed child).incidence.atomCount, Nat.lt_succ_self _⟩ from Fin.ext full))

end
end Boltzmann.Molecule.Section14DescendantNativeCoordinates
