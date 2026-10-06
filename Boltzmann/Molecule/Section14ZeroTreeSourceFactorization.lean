module

public import Boltzmann.Molecule.Section14ActualBranchOriginalSource
public import Boltzmann.Molecule.Section14NativeBinaryClockDomain
public import Boltzmann.Molecule.Section14OriginalRootSurfaceSource

/-! # Proposition 14.4: whole original source at its actual binary split -/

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

/-- The literal whole original signed source factors into its root flux
and its two actual independent branch sources. The full original time
condition is split here, rather than supplied as a source equality. -/
theorem section14ZeroTreeInputSource_root_branches
    (singleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
    (tau : PositiveLayerWidth) (time : ℝ) (input : PhasePoint d → ℝ)
    (rootPhase : PhasePoint d) (parameters : Fin M.data.incidence.atomCount → Parameters) :
    let index := (originalOrder).indexOf (R)
    let owners := actualBottomOwnerPair schedule presentations index
    let draw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt index))
      (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
      0 rootPhase (parameters index)
    let updated := Function.update (Function.update (fun _ => rootPhase) owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
    let clocks : Definition73RealAtomTimes M.data.incidence :=
      section14SignedAngularAtomTimes (M := (B).data.incidence) schedule (fun index => (parameters index).1)
    let phase := fun slot : Fin 2 => updated (M.data.incidence.lineOfEdge (M.data.incidence.portEdge
      (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond)))
    M.section14ZeroTreeInputSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        tau time (fun _ => input) rootPhase parameters =
      draw.2.2.toReal * (if 0 < clocks (R) ∧ clocks (R) < (tau.val : ℝ) ∧ clocks (R) < time then
        M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          0 tau (clocks (R)) input (phase 0) (fun atom => parameters ((originalOrder).indexOf atom.val)) *
        M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
          1 tau (clocks (R)) input (phase 1) (fun atom => parameters ((originalOrder).indexOf atom.val)) else 0) := by
  let index := (originalOrder).indexOf (R)
  let owners := actualBottomOwnerPair schedule presentations index
  let draw := section14AngularSurfaceDraw ((B).data.incidence.atomKind (schedule.atomAt index))
    (M.section14OriginalTreeAnchorSlot uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations index)
    0 rootPhase (parameters index)
  let updated := Function.update (Function.update (fun _ => rootPhase) owners.1 draw.2.1.2.1) owners.2 draw.2.1.2.2
  let clocks : Definition73RealAtomTimes M.data.incidence :=
    section14SignedAngularAtomTimes (M := (B).data.incidence) schedule (fun index => (parameters index).1)
  let phase := fun slot : Fin 2 => updated (M.data.incidence.lineOfEdge (M.data.incidence.portEdge
    (if slot = 0 then (rootPorts).bottomFirst else (rootPorts).bottomSecond)))
  let actual := M.section14OriginalTreeSurfaceRealization uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations 0 M.data.incidence.atomCount le_rfl (fun _ => rootPhase) parameters
  let fullDomain := clocks ∈ definition73RealAssociatedTimeDomain (B).data.layers tau ∧ ∀ atom, clocks atom < time
  let rootDomain := 0 < clocks (R) ∧ clocks (R) < (tau.val : ℝ) ∧ clocks (R) < time
  let branchDomain := fun slot : Fin 2 => ∀ child, (childAt) slot = some child →
    clocks ∈ ActualRootClockDomain.rootClockDomain M.data.incidence child 0 (clocks (R))
  let branchFlux := fun slot : Fin 2 => (M.section14OriginalBranchPrefixFlux uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations slot 0 index.val updated parameters).toReal
  let branchInput := fun slot : Fin 2 => M.section14OriginalBranchInputProduct uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations slot 0 updated parameters input
  let branchSource := fun slot : Fin 2 => M.section14OriginalBranchSource uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations slot tau (clocks (R)) input (phase slot) (fun atom => parameters ((originalOrder).indexOf atom.val))
  have domain : fullDomain ↔ rootDomain ∧ (branchDomain 0 ∧ branchDomain 1) := by
    have splitDomain := M.section14_native_binary_clock_domain uniqueRoot connected hasAtom allDescendants schedule presentations
      tau singleLayer time (fun index => (parameters index).1)
    apply splitDomain.trans
    apply and_congr Iff.rfl
    change (∀ slot : Fin 2, branchDomain slot) ↔ branchDomain 0 ∧ branchDomain 1
    exact Fin.forall_fin_two
  have weighted : actual.2.toReal * (∏ endpoint, input (actual.1.2.1 endpoint)) =
      draw.2.2.toReal * (branchFlux 0 * branchInput 0) * (branchFlux 1 * branchInput 1) :=
    M.section14OriginalTreeSurfaceRealization_root_source uniqueRoot connected hasAtom allDescendants rhoZero
      schedule presentations 0 (fun _ => rootPhase) parameters input
  change actual.2.toReal * (if fullDomain then ∏ endpoint, input (actual.1.2.1 endpoint) else 0) =
    draw.2.2.toReal * (if rootDomain then branchSource 0 * branchSource 1 else 0)
  by_cases rootMember : rootDomain
  · have branches (slot : Fin 2) : branchSource slot =
        branchFlux slot * (if branchDomain slot then branchInput slot else 0) :=
      M.section14OriginalBranchSource_eq_original uniqueRoot connected hasAtom allDescendants rhoZero schedule presentations
        singleLayer slot tau (clocks (R)) rootMember.2.1.le input updated parameters
    rw [ite_eq_left rootMember, branches 0, branches 1]
    by_cases firstMember : branchDomain 0
    · by_cases secondMember : branchDomain 1
      · rw [ite_eq_left (domain.mpr ⟨rootMember, firstMember, secondMember⟩), ite_eq_left firstMember, ite_eq_left secondMember]
        exact weighted.trans (mul_assoc _ _ _)
      · have missing : ¬ fullDomain := fun member => secondMember (domain.mp member).2.2
        simp only [ite_eq_right missing, ite_eq_left firstMember, ite_eq_right secondMember, mul_zero]
    · have missing : ¬ fullDomain := fun member => firstMember (domain.mp member).2.1
      simp only [ite_eq_right missing, ite_eq_right firstMember, mul_zero, zero_mul]
  · have missing : ¬ fullDomain := fun member => rootMember (domain.mp member).1
    simp only [ite_eq_right missing, ite_eq_right rootMember, mul_zero]

end
end Boltzmann.Molecule.LabeledMolecule
