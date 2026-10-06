module

public import Boltzmann.Molecule.Section14ZeroTreeInputSource
public import Boltzmann.Molecule.Section14DescendantSurfaceRootBackground
public import Boltzmann.Molecule.Section14DescendantNativeTimeDomain

/-! # Proposition 14.4: actual child source in original parameters and clock domain -/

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

/-- The actual independent child source, at the phase on its entering
original line and with the original inherited parameters, is its literal
restricted-background flux/input product with exactly the original
whole descendant clock condition. No child source law is assumed. -/
theorem child_source_on_original_parameters {d : ℕ}
    (originalSingleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
    (tau : PositiveLayerWidth) (time : ℝ) (upper : time ≤ (tau.val : ℝ))
    (input : PhasePoint d → ℝ) (base : M.data.incidence.Line → PhasePoint d)
    (parameters : Fin M.data.incidence.atomCount → ℝ × (HardSphere.CollisionNormal d × Velocity d)) :
    let nativeParameters := fun index => parameters ((embedding) index)
    let actual := (childSurface) 0 (molecule M.data M.wellFormed child).incidence.atomCount le_rfl
      (fun line => base ((decode) line)) nativeParameters
    let clocks : Definition73RealAtomTimes M.data.incidence := section14SignedAngularAtomTimes (M := (B).data.incidence) schedule (fun index => (parameters index).1)
    (C).section14ZeroTreeInputSource (cu) (cc) (ch) (ca)
      (childRho M uniqueRoot connected hasAtom allDescendants rhoZero parent child edge via)
      (childOrder) (childPorts) tau time (fun _ => input) (base (M.data.incidence.lineOfEdge edge)) nativeParameters =
      actual.2.toReal * (if clocks ∈ ActualRootClockDomain.rootClockDomain M.data.incidence child 0 time then
        ∏ endpoint, input (actual.1.2.1 endpoint) else 0) := by
  let nativeParameters := fun index => parameters ((embedding) index)
  let actual := (childSurface) 0 (molecule M.data M.wellFormed child).incidence.atomCount le_rfl
    (fun line => base ((decode) line)) nativeParameters
  let rooted := (childSurface) 0 (molecule M.data M.wellFormed child).incidence.atomCount le_rfl
    (fun _ => base (M.data.incidence.lineOfEdge edge)) nativeParameters
  let nativeClocks := section14SignedAngularAtomTimes (M := (CB).data.incidence) (childOrder)
    (fun index => (nativeParameters index).1)
  let clocks : Definition73RealAtomTimes M.data.incidence := section14SignedAngularAtomTimes (M := (B).data.incidence) schedule (fun index => (parameters index).1)
  have backgrounds := child_surface_root_background M uniqueRoot connected hasAtom allDescendants rhoZero
    schedule presentations parent child edge via 0 base nativeParameters
  have bottom : rooted.1.2.1 = actual.1.2.1 := (congrArg Prod.fst backgrounds).symm
  have flux : rooted.2 = actual.2 := (congrArg Prod.snd backgrounds).symm
  have domain := child_signed_real_time_domain M uniqueRoot connected hasAtom schedule parent child edge via
    originalSingleLayer tau time upper (fun index => (parameters index).1)
  change rooted.2.toReal * (if nativeClocks ∈ definition73RealAssociatedTimeDomain (CB).data.layers tau ∧
      ∀ atom, nativeClocks atom < time then ∏ endpoint, input (rooted.1.2.1 endpoint) else 0) =
    actual.2.toReal * (if clocks ∈ ActualRootClockDomain.rootClockDomain M.data.incidence child 0 time then
      ∏ endpoint, input (actual.1.2.1 endpoint) else 0)
  apply congrArg₂ (· * ·) (congrArg ENNReal.toReal flux)
  by_cases nativeMember : nativeClocks ∈ definition73RealAssociatedTimeDomain (CB).data.layers tau ∧
      ∀ atom, nativeClocks atom < time
  · have originalMember : clocks ∈ ActualRootClockDomain.rootClockDomain M.data.incidence child 0 time := domain.mp nativeMember
    rw [ite_eq_left nativeMember, ite_eq_left originalMember]
    exact congrArg (fun values => ∏ endpoint, input (values endpoint)) bottom
  · have originalMissing : clocks ∉ ActualRootClockDomain.rootClockDomain M.data.incidence child 0 time :=
      fun member => nativeMember (domain.mpr member)
    rw [ite_eq_right nativeMember, ite_eq_right originalMissing]

end
end Boltzmann.Molecule.Section14DescendantNativeCoordinates
