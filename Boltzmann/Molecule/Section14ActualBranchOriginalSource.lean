module

public import Boltzmann.Molecule.Section14ActualBranchSourceReaders
public import Boltzmann.Molecule.Section14DescendantOriginalSource

/-! # Proposition 14.4: actual branch source equals the original branch contribution -/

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

/-- The actual independent branch source equals the original branch
flux and input product with its whole original descendant clock condition.
Both the empty case and the occupied actual child source law are proved. -/
theorem section14OriginalBranchSource_eq_original
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
    (slot : Fin 2) (tau : PositiveLayerWidth) (time : ℝ) (upper : time ≤ (tau.val : ℝ))
    (input : PhasePoint d → ℝ) (base : Lines) (parameters : Fin M.data.incidence.atomCount → Parameters) :
    let phase := base (M.data.incidence.lineOfEdge (M.data.incidence.portEdge
      (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond)))
    let clocks : Definition73RealAtomTimes M.data.incidence :=
      section14SignedAngularAtomTimes (M := (B).data.incidence) schedule (fun index => (parameters index).1)
    M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot tau time input phase (fun atom => parameters ((originalOrder).indexOf atom.val)) =
      (M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        slot 0 ((originalOrder).indexOf (R)).val base parameters).toReal *
      (if ∀ child, (childAt) slot = some child →
          clocks ∈ ActualRootClockDomain.rootClockDomain M.data.incidence child 0 time then
        M.section14OriginalBranchInputProduct uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          slot 0 base parameters input else 0) := by
  let phase := base (M.data.incidence.lineOfEdge (M.data.incidence.portEdge
    (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond)))
  let clocks : Definition73RealAtomTimes M.data.incidence :=
    section14SignedAngularAtomTimes (M := (B).data.incidence) schedule (fun index => (parameters index).1)
  dsimp only
  cases occupied : (childAt) slot with
  | none =>
      have readers := M.section14OriginalBranch_empty_readers uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations slot occupied tau time input base parameters
      have flux := congrArg Prod.fst readers
      have product := congrArg (fun value => value.2.1) readers
      have source := congrArg (fun value => value.2.2) readers
      dsimp only at flux product source
      rw [source, flux, product]
      simp only [reduceCtorEq, false_implies, implies_true, ite_true, ENNReal.toReal_one, one_mul]
  | some child =>
      let edge := M.data.incidence.portEdge (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond)
      let via := (M.section14OriginalChildAtSlot_some_iff (R) (rootPorts) slot child).mp occupied
      have readers := M.section14OriginalBranch_occupied_readers uniqueRoot connected hasAtom allDescendants rhoZero
        schedule presentations slot child occupied tau time input base parameters
      have flux := congrArg Prod.fst readers
      have product := congrArg (fun value => value.2.1) readers
      have source := congrArg (fun value => value.2.2) readers
      dsimp only at flux product source
      apply source.trans
      apply (Section14DescendantNativeCoordinates.child_source_on_original_parameters M uniqueRoot connected hasAtom
        allDescendants rhoZero schedule presentations (R) child edge via singleLayer tau time upper input base parameters).trans
      apply congrArg₂ (· * ·) (congrArg ENNReal.toReal flux.symm)
      by_cases member : clocks ∈ ActualRootClockDomain.rootClockDomain M.data.incidence child 0 time
      · have all : ∀ other : M.data.incidence.Atom, some child = some other →
            clocks ∈ ActualRootClockDomain.rootClockDomain M.data.incidence other 0 time := by
          intro other equal
          exact Option.some.inj equal ▸ member
        rw [ite_eq_left member, ite_eq_left all]
        exact product.symm
      · have missing : ¬ (∀ other : M.data.incidence.Atom, some child = some other →
            clocks ∈ ActualRootClockDomain.rootClockDomain M.data.incidence other 0 time) :=
          fun all => member (all child rfl)
        rw [ite_eq_right member, ite_eq_right missing]

end
end Boltzmann.Molecule.LabeledMolecule
