module

public import Boltzmann.Molecule.Section14OriginalSurfaceRootBackground
public import Boltzmann.Molecule.Section14DescendantSurfaceComplete

/-! # Proposition 14.4: the actual child uses the phase of its original entering line -/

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

/-- The actual independent child may replace the restricted original
background by the constant phase on its original entering bond. Both
its full bottom tuple and its literal accumulated flux are unchanged. -/
theorem child_surface_root_background {d : ℕ} (epsilon : ℝ)
    (base : M.data.incidence.Line → PhasePoint d)
    (parameters : Fin (molecule M.data M.wellFormed child).incidence.atomCount →
      ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    let actual := (childSurface) epsilon (molecule M.data M.wellFormed child).incidence.atomCount le_rfl
      (fun line => base ((decode) line)) parameters
    let rooted := (childSurface) epsilon (molecule M.data M.wellFormed child).incidence.atomCount le_rfl
      (fun _ => base (M.data.incidence.lineOfEdge edge)) parameters
    (actual.1.2.1, actual.2) = (rooted.1.2.1, rooted.2) := by
  apply (C).section14OriginalTreeSurfaceRealization_root_background (cu) (cc) (ch) (ca)
    (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via)
    (childOrder) (childPorts) epsilon (fun line => base ((decode) line))
    (fun _ => base (M.data.incidence.lineOfEdge edge)) parameters
  apply congrArg base
  exact (congrArg (decode) (Section14DescendantRootedMolecule.intrinsicRootLine M.data M.wellFormed parent child edge via)).trans
    (Section14DescendantRootedMolecule.rootLine_original M.data M.wellFormed parent child edge via)

end
end Boltzmann.Molecule.Section14DescendantNativeCoordinates
