module

public import Boltzmann.Molecule.Section14ActualBranchSource
public import Boltzmann.Estimates.Section14ZeroTreeSourceIntegral

/-! # Proposition 14.4: actual branch integrals, including empty leaves -/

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

/-- The existing independent child integral, or the initial input for a missing child. -/
def section14OriginalBranchInputIntegral (slot : Fin 2) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d)
    : ℝ :=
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
      C.section14ZeroTreeInputIntegral cu cc ch ca cr childOrder childPorts tau time
        (fun _ => input) rootPhase

local notation "angularVolume" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

/-- Integrating an actual branch source gives exactly its existing child
integral (14.18), with coefficient one; the empty family has unit mass and
returns precisely its one initial particle input. -/
theorem section14OriginalBranchSource_integral (slot : Fin 2) (tau : PositiveLayerWidth) (time : ℝ)
    (input : PhasePoint d → ℝ) (rootPhase : PhasePoint d) :
    (∫ values, M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations slot tau time input rootPhase values
      ∂Measure.pi (fun _ : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) slot} => angularVolume)) =
      M.section14OriginalBranchInputIntegral uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations slot tau time input rootPhase := by
  unfold section14OriginalBranchInputIntegral
  split
  · rename_i absent
    letI : IsEmpty {atom : M.data.incidence.Atom // atom ∈ (childAtoms) slot} := ⟨fun atom => by
      have member := atom.property
      simp only [section14OriginalChildDescendants, absent, Finset.notMem_empty] at member⟩
    letI : ∀ _ : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) slot}, IsProbabilityMeasure (angularVolume) :=
      fun atom => isEmptyElim atom
    have pointwise (values : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) slot} → Parameters) :
        M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations slot tau time input rootPhase values = input rootPhase := by
      unfold section14OriginalBranchSource
      split
      · rfl
      · rename_i child occupied
        rw [absent] at occupied
        cases occupied
    simp_rw [pointwise]
    simp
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
    have pointwise (values : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) slot} → Parameters) :
        M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero
          schedule presentations slot tau time input rootPhase values =
        C.section14ZeroTreeInputSource cu cc ch ca cr childOrder childPorts tau time (fun _ => input) rootPhase
          (M.section14ActualBranchParameterEquiv (R) (rootPorts) (originalOrder) slot child occupied d values) := by
      unfold section14OriginalBranchSource
      split
      · rename_i absent
        rw [occupied] at absent
        cases absent
      · rename_i actualChild found
        have same : actualChild = child := Option.some.inj (found.symm.trans occupied)
        subst actualChild
        rfl
    calc
      _ = ∫ values, C.section14ZeroTreeInputSource cu cc ch ca cr childOrder childPorts tau time (fun _ => input) rootPhase
          (M.section14ActualBranchParameterEquiv (R) (rootPorts) (originalOrder) slot child occupied d values)
          ∂Measure.pi (fun _ : {atom : M.data.incidence.Atom // atom ∈ (childAtoms) slot} => angularVolume) :=
        integral_congr_ae (Filter.Eventually.of_forall pointwise)
      _ = ∫ parameters, C.section14ZeroTreeInputSource cu cc ch ca cr childOrder childPorts tau time (fun _ => input) rootPhase
          parameters ∂Measure.pi (fun _ : Fin C.data.incidence.atomCount => angularVolume) :=
        M.section14ActualBranchParameterEquiv_integral (R) (rootPorts) (originalOrder) slot child occupied d
          (C.section14ZeroTreeInputSource cu cc ch ca cr childOrder childPorts tau time (fun _ => input) rootPhase)
      _ = _ := (C.section14ZeroTreeInputIntegral_eq_source cu cc ch ca cr childOrder childPorts
        tau time (fun _ => input) rootPhase).symm

end
end Boltzmann.Molecule.LabeledMolecule
