module

public import Boltzmann.Molecule.Section14DescendantSignedClocks
public import Boltzmann.Molecule.Section14DescendantLayers

/-! # Proposition 14.4: actual independent child native integral time domain -/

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

local notation "originalOrder" => Equiv.symm (M.section14RootBoundaryScheduleEquiv uniqueRoot connected hasAtom) schedule
local notation "embedding" => childIndex M uniqueRoot connected hasAtom child schedule
local notation "childOrder" => childSchedule M uniqueRoot connected hasAtom parent child edge via schedule

/-- The actual child's own first-layer D with a common time cutoff is
its entire descendant root-clock domain. Original layer transport and
actual root-boundary parent transport supply both parts of this identity. -/
theorem child_native_time_domain
    (originalSingleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
    (tau : PositiveLayerWidth) (b : ℝ) (upper : b ≤ (tau.val : ℝ))
    (times : Definition73RealAtomTimes (CB).data.incidence) :
    (times ∈ definition73RealAssociatedTimeDomain (CB).data.layers tau ∧ ∀ atom, times atom < b) ↔
      times ∈ ActualRootClockDomain.rootClockDomain (molecule M.data M.wellFormed child).incidence
        (root M.data M.wellFormed child) 0 b := by
  have layers (atom : (CB).data.incidence.Atom) : ((CB).data.layers.atomLayer atom).val = 1 :=
    singleLayer M.data M.wellFormed child originalSingleLayer atom
  have parents (first second : (CB).data.incidence.Atom) :
      (CB).data.incidence.Parent first second ↔ (molecule M.data M.wellFormed child).incidence.Parent first second :=
    (C).section14RootBoundary_parent_iff (cu) (cc) (ch) first second
  simp only [definition73RealAssociatedTimeDomain, ActualRootClockDomain.rootClockDomain,
    Set.mem_ofPred_eq, layers, Nat.cast_one, sub_self, zero_mul, one_mul,
    Section14DescendantSubmolecule.allDescendants, Finset.mem_univ, forall_const]
  constructor
  · rintro ⟨⟨windows, ordered⟩, cutoff⟩
    exact ⟨fun atom => ⟨(windows atom).1, cutoff atom⟩,
      fun first second related => ordered first second ((parents first second).mpr related)⟩
  · rintro ⟨windows, ordered⟩
    exact ⟨⟨fun atom => ⟨(windows atom).1, (windows atom).2.trans_le upper⟩,
      fun first second related => ordered first second ((parents first second).mp related)⟩,
      fun atom => (windows atom).2⟩

/-- At a root time bounded by the original layer width, the native actual
child integral's full D and upper cutoff are exactly the original
whole descendant clock condition evaluated on the original signed clocks. -/
theorem child_signed_real_time_domain
    (originalSingleLayer : ∀ atom : M.data.incidence.Atom, (M.data.layers.atomLayer atom).val = 1)
    (tau : PositiveLayerWidth) (b : ℝ) (upper : b ≤ (tau.val : ℝ))
    (times : Fin M.data.incidence.atomCount → ℝ) :
    (section14SignedAngularAtomTimes (M := (CB).data.incidence) (childOrder) (fun index => times ((embedding) index)) ∈
      definition73RealAssociatedTimeDomain (CB).data.layers tau ∧
      ∀ atom, section14SignedAngularAtomTimes (M := (CB).data.incidence) (childOrder) (fun index => times ((embedding) index)) atom < b) ↔
    section14SignedAngularAtomTimes (M := (B).data.incidence) schedule times ∈
      ActualRootClockDomain.rootClockDomain M.data.incidence child 0 b :=
  (child_native_time_domain (M := M) (parent := parent) (child := child) (edge := edge) (via := via)
    originalSingleLayer tau b upper _).trans
    (child_signed_root_clock_domain M uniqueRoot connected hasAtom schedule parent child edge via times 0 b)

end
end Boltzmann.Molecule.Section14DescendantNativeCoordinates
