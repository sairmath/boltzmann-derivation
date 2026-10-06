module

public import Boltzmann.Molecule.Definition814ActualMaskedBranchRemainder

/-!
# Actual masks and local profiles for two consecutive cuts

The second cut is made in the actual FREE output of the first cut. Its
genuine ordered branch presentation and atom decoder determine a finite
mask on the ORIGINAL atom/Bool carrier. The union with the first actual
mask is exactly successive coordinate masking on the free child; the
fixed sibling retains precisely its first-cut profile. Both Bool slots
keep their original order, and every radial profile occurs once.

This is the finite profile-consistency step for Proposition 8.18,
printed p.74. It does not assert that the two consumed masks are disjoint,
that an already masked constant-one profile has unit native mass, or
that a union of masks determines a composed source measure. No source
identity, child-limit interchange, or recursive operator law follows
from this pointwise algebra alone.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedMaskedProfiles

open Classical ActualMaskedBranchRemainder MaskedVectorRemainder
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.OriginalChainBranchResidual
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors
open scoped ENNReal

noncomputable section

private theorem actual_mask_kind {N : RawIncidence}
    (hpath : N.LinePathWellFormed)
    (presentations : N.Definition73AtomBranchPresentationFamily)
    (selection : Finset N.Atom) (coordinate : N.Atom × Bool)
    (member : coordinate ∈ actualConsumedMask hpath presentations selection) :
    N.atomKind coordinate.1 = .O :=
  (consumedBranches_spec hpath presentations selection
    ((mem_actualConsumedMask hpath presentations selection coordinate).mp member)).1

private theorem mem_lifted_mask_iff {M N : RawIncidence}
    (name : N.Atom → M.Atom) (injective : Function.Injective name)
    (mask : Finset (N.Atom × Bool)) (atom : N.Atom) (branch : Bool) :
    (name atom, branch) ∈ mask.image (fun coordinate => (name coordinate.1, coordinate.2)) ↔
      (atom, branch) ∈ mask := by
  constructor
  · intro member
    obtain ⟨coordinate, member, same⟩ := Finset.mem_image.mp member
    have first := injective (congrArg Prod.fst same)
    have second := congrArg Prod.snd same
    have coordinateEq : coordinate = (atom, branch) := Prod.ext first second
    simpa only [coordinateEq] using member
  · intro member
    exact Finset.mem_image.mpr ⟨(atom, branch), member, rfl⟩

private theorem union_mask_kind {M N : RawIncidence}
    (name : N.Atom → M.Atom)
    (kind : ∀ atom, N.atomKind atom = M.atomKind (name atom))
    (parentMask : Finset (M.Atom × Bool)) (childMask : Finset (N.Atom × Bool))
    (parentKind : ∀ c ∈ parentMask, M.atomKind c.1 = .O)
    (childKind : ∀ c ∈ childMask, N.atomKind c.1 = .O) :
    ∀ coordinate ∈ parentMask ∪ childMask.image
        (fun coordinate => (name coordinate.1, coordinate.2)),
      M.atomKind coordinate.1 = .O := by
  intro coordinate member
  rcases Finset.mem_union.mp member with parent | child
  · exact parentKind coordinate parent
  · obtain ⟨c, childMember, rfl⟩ := Finset.mem_image.mp child
    exact (kind c.1).symm.trans (childKind c childMember)

private theorem masked_profile_pullback_union {M N : RawIncidence} {d : ℕ}
    (name : N.Atom → M.Atom) (injective : Function.Injective name)
    (kind : ∀ atom, N.atomKind atom = M.atomKind (name atom))
    (parentMask : Finset (M.Atom × Bool)) (childMask : Finset (N.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : M.Atom → ℝ → ℝ≥0∞)
    (atom : N.Atom) (residual : Definition73LocalPhaseTimeOutput d) :
    maskedResidualProfiles
        (parentMask ∪ childMask.image (fun coordinate => (name coordinate.1, coordinate.2)))
        vectorProfiles radialProfiles (name atom) residual =
      maskedResidualProfiles (M := N) childMask
        (fun child branch point =>
          maskedVectorCoordinateProfile parentMask vectorProfiles (name child) branch point)
        (fun child => radialProfiles (name child)) atom residual := by
  have coordinate (branch : Bool) (point : PhasePoint d) :
      maskedVectorCoordinateProfile
          (parentMask ∪ childMask.image (fun coordinate => (name coordinate.1, coordinate.2)))
          vectorProfiles (name atom) branch point =
        maskedVectorCoordinateProfile (M := N) childMask
          (fun child side value =>
            maskedVectorCoordinateProfile parentMask vectorProfiles (name child) side value)
          atom branch point := by
    have member := mem_lifted_mask_iff name injective childMask atom branch
    simp only [maskedVectorCoordinateProfile, kind atom, Finset.mem_union, member]
    split_ifs <;> simp_all
  unfold maskedResidualProfiles
  rw [coordinate false residual.1.1, coordinate true residual.1.2]

private theorem masked_profile_off_lift {M N : RawIncidence} {d : ℕ}
    (name : N.Atom → M.Atom) (atom : M.Atom)
    (outside : ∀ child, name child ≠ atom)
    (parentMask : Finset (M.Atom × Bool)) (childMask : Finset (N.Atom × Bool))
    (vectorProfiles : M.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : M.Atom → ℝ → ℝ≥0∞)
    (residual : Definition73LocalPhaseTimeOutput d) :
    maskedResidualProfiles
        (parentMask ∪ childMask.image (fun coordinate => (name coordinate.1, coordinate.2)))
        vectorProfiles radialProfiles atom residual =
      maskedResidualProfiles parentMask vectorProfiles radialProfiles atom residual := by
  have notMember (branch : Bool) :
      (atom, branch) ∉ childMask.image (fun coordinate => (name coordinate.1, coordinate.2)) := by
    intro member
    obtain ⟨coordinate, _, same⟩ := Finset.mem_image.mp member
    exact outside coordinate.1 (congrArg Prod.fst same)
  simp only [maskedResidualProfiles, maskedVectorCoordinateProfile,
    Finset.mem_union, notMember, or_false]

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "Free" => MoleculeData.incidence
  (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence
  (generalCutOutputData data wellFormed selection false)

/-- Two ACTUAL masks on the same original ordered branch carrier have
exact successive-profile coherence. The original atom-sum equivalence
proves that the second free-child mask cannot change the fixed sibling.
There is no supplied branch alignment or mask-consistency premise. -/
theorem actual_nested_masked_profiles
    {d : ℕ} (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Free).Atom)
    (vectorProfiles : (M).Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : (M).Atom → ℝ → ℝ≥0∞) :
    let freeName := fun atom : (Free).Atom =>
      (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedName := fun atom : (Fixed).Atom =>
      (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let original := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true original
    let parentMask := actualConsumedMask wellFormed.linePathWellFormed presentations selection
    let childMask := actualConsumedMask
      (generalCutOutputData_wellFormed data wellFormed selection true).linePathWellFormed
      free childSelection
    let combined := parentMask ∪ childMask.image
      (fun coordinate => (freeName coordinate.1, coordinate.2))
    (∀ coordinate ∈ combined, (M).atomKind coordinate.1 = .O) ∧
      (∀ atom : (Free).Atom, ∀ residual : Definition73LocalPhaseTimeOutput d,
        maskedResidualProfiles combined vectorProfiles radialProfiles (freeName atom) residual =
          @maskedResidualProfiles Free d childMask
            (fun child branch point => maskedVectorCoordinateProfile parentMask vectorProfiles
              (freeName child) branch point)
            (fun child => radialProfiles (freeName child)) atom residual) ∧
      (∀ atom : (Fixed).Atom, ∀ residual : Definition73LocalPhaseTimeOutput d,
        maskedResidualProfiles combined vectorProfiles radialProfiles (fixedName atom) residual =
          maskedResidualProfiles parentMask vectorProfiles radialProfiles (fixedName atom) residual) := by
  let freeName := fun atom : (Free).Atom =>
    (generalCutOutputAtomEquiv data wellFormed selection true atom).val
  let fixedName := fun atom : (Fixed).Atom =>
    (generalCutOutputAtomEquiv data wellFormed selection false atom).val
  let original := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
  let free := generalCutOutputBranchPresentationFamily data wellFormed selection true original
  let parentMask := actualConsumedMask wellFormed.linePathWellFormed presentations selection
  let childMask := actualConsumedMask
    (generalCutOutputData_wellFormed data wellFormed selection true).linePathWellFormed
    free childSelection
  have kind (atom : (Free).Atom) : (Free).atomKind atom = (M).atomKind (freeName atom) :=
    generalCutOutput_atomKind data wellFormed selection true atom
  have injective : Function.Injective freeName := by
    intro first second same
    apply (generalCutOutputAtomEquiv data wellFormed selection true).injective
    exact Subtype.ext same
  have separate (child : (Free).Atom) (sibling : (Fixed).Atom) :
      freeName child ≠ fixedName sibling := by
    intro same
    have decoded :
        generalCutOutputAtomSumEquiv data wellFormed selection (Sum.inl child) =
          generalCutOutputAtomSumEquiv data wellFormed selection (Sum.inr sibling) := same
    have impossible := (generalCutOutputAtomSumEquiv data wellFormed selection).injective decoded
    cases impossible
  refine ⟨?_, ?_, ?_⟩
  · exact union_mask_kind freeName kind parentMask childMask
      (actual_mask_kind wellFormed.linePathWellFormed presentations selection)
      (@actual_mask_kind Free
        (generalCutOutputData_wellFormed data wellFormed selection true).linePathWellFormed
        free childSelection)
  · intro atom residual
    exact masked_profile_pullback_union freeName injective kind parentMask childMask
      vectorProfiles radialProfiles atom residual
  · intro atom residual
    exact masked_profile_off_lift freeName (fixedName atom) (fun child => separate child atom)
      parentMask childMask vectorProfiles radialProfiles residual

end

end Boltzmann.Molecule.ActualNestedMaskedProfiles
