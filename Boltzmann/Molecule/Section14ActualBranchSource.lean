module

public import Boltzmann.Molecule.Section14ZeroTreeInputSource
public import Boltzmann.Molecule.Section14ActualBranchParameterLaw
public import Boltzmann.Molecule.Section14DescendantNativeCoordinates

/-! # Proposition 14.4: literal actual child source on its original parameter branch -/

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

/-- The actual independent child source on its own original branch
parameter family. A missing child is precisely its initial particle input;
an occupied child uses the existing native zero-tree source and whole D. -/
def section14OriginalBranchSource (slot : Fin 2) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d)
    (values : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) slot} → Parameters) : ℝ :=
  match occupied : (childAt) slot with
  | none => input rootPhase
  | some child =>
      let edge := M.data.incidence.portEdge (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond)
      let via := (M.section14OriginalChildAtSlot_some_iff (R) (rootPorts) slot child).mp occupied
      let C := Section14DescendantRootedMolecule.rooted M.data M.wellFormed (R) child edge via
      let cu := Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed (R) child edge via
      let cc := Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed (R) child edge via
      let ch := Nonempty.intro (Section14DescendantSubmolecule.root M.data M.wellFormed child)
      let ca := Section14DescendantRootedMolecule.intrinsicAllDescendants M.data M.wellFormed (R) child edge via
      let cr := Section14DescendantSubmolecule.recollisionZero M.data M.wellFormed child (R) allDescendants rhoZero
      let childOrder := Section14DescendantNativeCoordinates.childSchedule M uniqueRoot connected hasAtom (R) child edge via schedule
      let childPorts := Section14DescendantNativeCoordinates.childPresentations M uniqueRoot connected hasAtom (R) child edge via presentations
      let nativeParameters := M.section14ActualBranchParameterEquiv (R) (rootPorts) (originalOrder)
        slot child occupied d values
      C.section14ZeroTreeInputSource cu cc ch ca cr childOrder childPorts tau time
        (fun _ => input) rootPhase nativeParameters

/-- The actual branch source is measurable in its complete original
branch family, including the unit-mass empty family at a leaf. -/
theorem measurable_section14OriginalBranchSource (slot : Fin 2) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (hInput : Measurable input) (rootPhase : PhasePoint d) :
    Measurable (M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations slot tau time input rootPhase) := by
  unfold section14OriginalBranchSource
  split
  · exact measurable_const
  · rename_i child occupied
    let edge := M.data.incidence.portEdge (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond)
    let via := (M.section14OriginalChildAtSlot_some_iff (R) (rootPorts) slot child).mp occupied
    let C := Section14DescendantRootedMolecule.rooted M.data M.wellFormed (R) child edge via
    let cu := Section14DescendantRootedMolecule.uniqueRoot M.data M.wellFormed (R) child edge via
    let cc := Section14DescendantRootedMolecule.connectedRoot M.data M.wellFormed (R) child edge via
    let ch := Nonempty.intro (Section14DescendantSubmolecule.root M.data M.wellFormed child)
    let ca := Section14DescendantRootedMolecule.intrinsicAllDescendants M.data M.wellFormed (R) child edge via
    let cr := Section14DescendantSubmolecule.recollisionZero M.data M.wellFormed child (R) allDescendants rhoZero
    let childOrder := Section14DescendantNativeCoordinates.childSchedule M uniqueRoot connected hasAtom (R) child edge via schedule
    let childPorts := Section14DescendantNativeCoordinates.childPresentations M uniqueRoot connected hasAtom (R) child edge via presentations
    have actual := C.measurable_section14ZeroTreeInputSource cu cc ch ca cr childOrder childPorts
      tau time (fun _ => input) (fun _ => hInput) rootPhase
    exact actual.comp
      (f := fun values => M.section14ActualBranchParameterEquiv (R) (rootPorts) (originalOrder) slot child occupied d values)
      (M.section14ActualBranchParameterEquiv (R) (rootPorts) (originalOrder) slot child occupied d).measurable

end
end Boltzmann.Molecule.LabeledMolecule
