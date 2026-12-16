module

public import Boltzmann.Estimates.Section14ActualBranchIntegral
public import Boltzmann.Molecule.Section14DescendantOverlapCount

/-! # Proposition 14.4: the actual signed independent child integrals -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory BackwardPrefixSuccessor BackwardPrefixBase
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

/-- The signed actual branch contribution in (14.18), with its original
retained overlap coefficient and the existing independent child integral. -/
def section14OriginalSignedBranchInputIntegral (slot : Fin 2) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) : ℝ :=
  (-1 : ℝ) ^ (((childAtoms) slot).filter (fun atom => M.data.incidence.atomKind atom = .O)).card *
    M.section14OriginalBranchInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      slot tau time input rootPhase

/-- An actual absent child has positive unit sign and gives its initial input. -/
theorem section14OriginalSignedBranchInputIntegral_none (slot : Fin 2)
    (absent : (childAt) slot = none) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) :
    M.section14OriginalSignedBranchInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
      slot tau time input rootPhase = input rootPhase := by
  unfold section14OriginalSignedBranchInputIntegral
  simp only [section14OriginalChildDescendants, absent, Finset.filter_empty, Finset.card_empty, pow_zero, one_mul]
  unfold section14OriginalBranchInputIntegral
  split
  · rfl
  · rename_i child occupied
    rw [absent] at occupied
    cases occupied

/-- An occupied signed branch is precisely the existing actual child
integral with that independent child's own overlap sign. -/
theorem section14OriginalSignedBranchInputIntegral_some (slot : Fin 2) (child : M.data.incidence.Atom)
    (occupied : (childAt) slot = some child) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) :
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
    M.section14OriginalSignedBranchInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot tau time input rootPhase =
      (-1 : ℝ) ^ C.data.incidence.overlapAtoms.card *
        C.section14ZeroTreeInputIntegral cu cc ch ca cr childOrder childPorts tau time (fun _ => input) rootPhase := by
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
  have count : (((childAtoms) slot).filter (fun atom => M.data.incidence.atomKind atom = .O)).card =
      C.data.incidence.overlapAtoms.card := by
    simpa only [section14OriginalChildDescendants, occupied] using
      (Section14DescendantSubmolecule.rootedOverlapCount M.data M.wellFormed (R) child edge via).symm
  unfold section14OriginalSignedBranchInputIntegral
  apply congrArg₂ (· * ·) (congrArg (fun count : ℕ => (-1 : ℝ) ^ count) count)
  unfold section14OriginalBranchInputIntegral
  split
  · rename_i absent
    rw [occupied] at absent
    cases absent
  · rename_i actualChild found
    have same : actualChild = child := Option.some.inj (found.symm.trans occupied)
    subst actualChild
    rfl

end
end Boltzmann.Molecule.LabeledMolecule
