module

public import Boltzmann.Molecule.Section14ActualBranchSource
public import Boltzmann.Molecule.Section14OriginalBranchSurfaceFlux
public import Boltzmann.Molecule.Section14OriginalBranchSurfaceInput
public import Boltzmann.Molecule.Section14DescendantSurfaceComplete

/-! # Proposition 14.4: common actual branch readers for the source factorization -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical BackwardPrefixSuccessor BackwardPrefixBase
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
  (schedule : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomLinearization)
  (presentations : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Definition73AtomBranchPresentationFamily)

variable {d : ℕ}

local notation "B" => (M.section14RootBoundary uniqueRoot connected hasAtom)
local notation "Lines" => Definition73LinePhaseConfiguration d M.data.incidence
local notation "Parameters" => ℝ × (HardSphere.CollisionNormal d × Velocity d)

local notation "R" => M.section14RootAtom uniqueRoot connected hasAtom
local notation "originalOrder" => Equiv.symm (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom) schedule
local notation "rootPorts" => Equiv.symm (M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom (R)) (presentations (R))
local notation "childAt" => M.section14OriginalChildAtSlot (R) (rootPorts)
local notation "childAtoms" => M.section14OriginalChildDescendants (R) (rootPorts)

/-- The actual empty branch contributes unit flux and its one original
particle input, both in the input product and in the complete branch source. -/
theorem section14OriginalBranch_empty_readers (slot : Fin 2)
    (absent : (childAt) slot = none) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters) :
    let phase := base (M.data.incidence.lineOfEdge (M.data.incidence.portEdge
      (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond)))
    (M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot 0 ((originalOrder).indexOf (R)).val base parameters,
      M.section14OriginalBranchInputProduct uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot 0 base parameters input,
      M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot tau time input phase (fun atom => parameters ((originalOrder).indexOf atom.val))) =
      (1, input phase, input phase) := by
  apply Prod.ext
  · unfold section14OriginalBranchPrefixFlux
    split
    · rfl
    · rename_i child occupied
      rw [absent] at occupied
      cases occupied
  · apply Prod.ext
    · unfold section14OriginalBranchInputProduct
      split
      · rfl
      · rename_i child occupied
        rw [absent] at occupied
        cases occupied
    · unfold section14OriginalBranchSource
      split
      · rfl
      · rename_i child occupied
        rw [absent] at occupied
        cases occupied

variable (slot : Fin 2) (child : M.data.incidence.Atom)
    (occupied : M.section14OriginalChildAtSlot (M.section14RootAtom uniqueRoot connected hasAtom)
      ((M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom
        (M.section14RootAtom uniqueRoot connected hasAtom)).symm
        (presentations (M.section14RootAtom uniqueRoot connected hasAtom))) slot = some child)
private def actualBranchEdge (branchSlot : Fin 2) : M.data.incidence.Edge :=
  M.data.incidence.portEdge (if branchSlot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond)

local notation "branchEdge" => actualBranchEdge M uniqueRoot connected hasAtom presentations slot
local notation "branchVia" => Iff.mp (M.section14OriginalChildAtSlot_some_iff (R) (rootPorts) slot child) occupied
local notation "C" => Section14DescendantRootedMolecule.rooted M.data M.wellFormed (R) child (branchEdge) (branchVia)
local notation "cu" => Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed (R) child (branchEdge) (branchVia)
local notation "cc" => Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed (R) child (branchEdge) (branchVia)
local notation "ch" => Nonempty.intro (Section14DescendantSubmolecule.root M.data M.wellFormed child)
local notation "ca" => Section14DescendantRootedMolecule.intrinsicAllDescendants M.data M.wellFormed (R) child (branchEdge) (branchVia)
local notation "cr" => Section14DescendantSubmolecule.recollisionZero M.data M.wellFormed child (R) allDescendants rhoZero
local notation "childOrder" => Section14DescendantNativeCoordinates.childSchedule M uniqueRoot connected hasAtom (R) child (branchEdge) (branchVia) schedule
local notation "childPorts" => Section14DescendantNativeCoordinates.childPresentations M uniqueRoot connected hasAtom (R) child (branchEdge) (branchVia) presentations
local notation "childCount" => RawIncidence.atomCount (MoleculeData.incidence (Section14DescendantSubmolecule.molecule M.data M.wellFormed child))
local notation "embedding" => Section14DescendantNativeCoordinates.childIndex M uniqueRoot connected hasAtom child schedule

/-- Restricting an original native family to this actual branch and using
its produced child chart returns the same inherited native parameters. -/
theorem section14ActualBranchParameterEquiv_original
    (parameters : Fin M.data.incidence.atomCount → Parameters) :
    M.section14ActualBranchParameterEquiv (R) (rootPorts) (originalOrder) slot child occupied d
      (fun atom => parameters ((originalOrder).indexOf atom.val)) =
      (fun index => parameters ((embedding) index)) := by
  funext index
  have reader := M.section14ActualBranchParameterEquiv_read (R) (rootPorts) (originalOrder) slot child occupied d
    (fun atom => parameters ((originalOrder).indexOf atom.val)) index
  dsimp only at reader
  rw [reader]
  have position := congrArg (originalOrder).indexOf
    (Section14DescendantSubmolecule.inheritedSchedule_read M.data M.wellFormed child (originalOrder) index)
  rw [(originalOrder).indexOf_atomAt] at position
  exact congrArg parameters position.symm

/-- Every occupied branch reader uses the same independently constructed
complete child: its flux, full input product and complete native source
all retain the same actual original parameter entries. -/
theorem section14OriginalBranch_occupied_readers (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters) :
    let nativeParameters := fun index => parameters ((embedding) index)
    let actual := (C).section14OriginalTreeSurfaceRealization (cu) (cc) (ch) (ca) (cr) (childOrder) (childPorts)
      0 (childCount) le_rfl
      (fun line => base ((Section14DescendantSubmolecule.lineEquiv M.data M.wellFormed child).symm line).val) nativeParameters
    (M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot 0 ((originalOrder).indexOf (R)).val base parameters,
      M.section14OriginalBranchInputProduct uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot 0 base parameters input,
      M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot tau time input (base (M.data.incidence.lineOfEdge (branchEdge)))
        (fun atom => parameters ((originalOrder).indexOf atom.val))) =
      (actual.2, ∏ endpoint, input (actual.1.2.1 endpoint),
        (C).section14ZeroTreeInputSource (cu) (cc) (ch) (ca) (cr) (childOrder) (childPorts) tau time
          (fun _ => input) (base (M.data.incidence.lineOfEdge (branchEdge))) nativeParameters) := by
  apply Prod.ext
  · unfold section14OriginalBranchPrefixFlux
    split
    · rename_i absent
      rw [occupied] at absent
      cases absent
    · rename_i actualChild found
      have same : actualChild = child := Option.some.inj (found.symm.trans occupied)
      subst actualChild
      exact Section14DescendantNativeCoordinates.childPrefixFlux_at_parent M uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations (R) child (branchEdge) (branchVia) 0 base parameters
  · apply Prod.ext
    · unfold section14OriginalBranchInputProduct
      split
      · rename_i absent
        rw [occupied] at absent
        cases absent
      · rename_i actualChild found
        have same : actualChild = child := Option.some.inj (found.symm.trans occupied)
        subst actualChild
        rfl
    · unfold section14OriginalBranchSource
      split
      · rename_i absent
        rw [occupied] at absent
        cases absent
      · rename_i actualChild found
        have same : actualChild = child := Option.some.inj (found.symm.trans occupied)
        subst actualChild
        exact congrArg ((C).section14ZeroTreeInputSource (cu) (cc) (ch) (ca) (cr) (childOrder) (childPorts)
          tau time (fun _ => input) (base (M.data.incidence.lineOfEdge (branchEdge))))
          (M.section14ActualBranchParameterEquiv_original uniqueRoot connected hasAtom schedule presentations slot child occupied parameters)

end
end Boltzmann.Molecule.LabeledMolecule
