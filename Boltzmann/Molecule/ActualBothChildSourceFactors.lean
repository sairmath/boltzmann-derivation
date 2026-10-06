module

public import Boltzmann.Molecule.ActualTreeConsumedMasks
public import Boltzmann.Molecule.OriginalUnionStarSource
public import Boltzmann.Molecule.ActualBothChildConsumedUnion

/-!
# Literal source factors after cutting either actual child

The three factors use the actual original-to-parent-to-chosen-child states
and presentations. Their product equals the original union-masked remainder
on the original union source's OWN simultaneous copy equations. Every
radial factor and incoming flux is retained once with the SAME joint Q.
For the fixed child only scalar multiplication is reordered; no dependent
kernel integration order, source equality, or profile limit is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualBothChildSourceFactors

open Classical MeasureTheory ActualMaskedBranchRemainder MaskedVectorRemainder
open ActualTreeConsumedMasks ActualBothChildConsumedUnion OriginalUnionStarSource
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.OriginalChainBranchResidual
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors
open scoped ENNReal

noncomputable section

private theorem chosen_profiles (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) {d : ℕ}
    (parent : Finset (data.incidence.Atom × Bool))
    (mask : Finset ((generalCutOutputData data wf selection side).incidence.Atom × Bool))
    (vectors : data.incidence.Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : data.incidence.Atom → ℝ → ℝ≥0∞) :
    let total := parent ∪ childMaskLift data wf selection side mask
    (∀ atom point, maskedResidualProfiles total vectors radial
        (generalCutOutputAtomEquiv data wf selection side atom).val point =
      maskedResidualProfiles (M := (generalCutOutputData data wf selection side).incidence) mask
        (fun a b v => maskedVectorCoordinateProfile parent vectors
          (generalCutOutputAtomEquiv data wf selection side a).val b v)
        (fun a => radial (generalCutOutputAtomEquiv data wf selection side a).val) atom point) ∧
    (∀ atom point, maskedResidualProfiles total vectors radial
        (generalCutOutputAtomEquiv data wf selection (!side) atom).val point =
      maskedResidualProfiles parent vectors radial
        (generalCutOutputAtomEquiv data wf selection (!side) atom).val point) := by
  cases side with
  | false =>
      have both := masked_profiles_both_children data wf selection parent ∅ mask vectors radial
      constructor
      · simpa [childMaskLift] using both.2
      · intro atom point
        dsimp only [Bool.not] at atom ⊢
        have aligned := both.1 atom point
        simp only [childMaskLift, Finset.image_empty, Finset.union_empty] at aligned
        refine aligned.trans ?_
        simp only [maskedResidualProfiles, maskedVectorCoordinateProfile,
          Finset.notMem_empty, and_false, ite_false]
        rfl
  | true =>
      have both := masked_profiles_both_children data wf selection parent mask ∅ vectors radial
      constructor
      · simpa [childMaskLift] using both.1
      · intro atom point
        dsimp only [Bool.not] at atom ⊢
        have aligned := both.2 atom point
        simp only [childMaskLift, Finset.image_empty, Finset.union_empty] at aligned
        refine aligned.trans ?_
        simp only [maskedResidualProfiles, maskedVectorCoordinateProfile,
          Finset.notMem_empty, and_false, ite_false]
        rfl

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom) (side : Bool)

local notation "M" => data.incidence
local notation "ChildData" => generalCutOutputData data wf selection side
local notation "ChildWF" => generalCutOutputData_wellFormed data wf selection side
local notation "Child" => MoleculeData.incidence ChildData

/-- The two ordered factors of the chosen child, then its untouched
sibling's factor. This is a literal profile/flux product, not a measure. -/
def bothChildOutputProduct {d : ℕ}
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Child).Atom) (epsilon : ℝ)
    (vectors : (M).Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : (M).Atom → ℝ → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  let name := fun atom : (Child).Atom => (generalCutOutputAtomEquiv data wf selection side atom).val
  let whole := generalCutOriginalBranchPresentationFamily
    wf.linePathWellFormed wf.parentAcyclic selection presentations
  let child := generalCutOutputBranchPresentationFamily data wf selection side whole
  let parentMask := actualConsumedMask wf.linePathWellFormed presentations selection
  let childMask := actualConsumedMask (ChildWF).linePathWellFormed child childSelection
  let firstState := generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state
  let childState := generalCutOriginalState (ChildWF).linePathWellFormed (ChildWF).parentAcyclic
    childSelection (generalCutOutputState data wf selection side firstState)
  let childWhole := generalCutOriginalBranchPresentationFamily
    (ChildWF).linePathWellFormed (ChildWF).parentAcyclic childSelection child
  let childProfiles := maskedResidualProfiles childMask
    (fun atom branch point => maskedVectorCoordinateProfile parentMask vectors (name atom) branch point)
    (fun atom => radial (name atom))
  (definition73AllEdgeProfileFluxProduct
      (generalCutOutputBranchPresentationFamily ChildData ChildWF childSelection true childWhole)
      epsilon (fun atom => childProfiles
        (generalCutOutputAtomEquiv ChildData ChildWF childSelection true atom).val)
      (generalCutOutputState ChildData ChildWF childSelection true childState) *
    definition73AllEdgeProfileFluxProduct
      (generalCutOutputBranchPresentationFamily ChildData ChildWF childSelection false childWhole)
      epsilon (fun atom => childProfiles
        (generalCutOutputAtomEquiv ChildData ChildWF childSelection false atom).val)
      (generalCutOutputState ChildData ChildWF childSelection false childState)) *
    definition73AllEdgeProfileFluxProduct
      (generalCutOutputBranchPresentationFamily data wf selection (!side) whole)
      epsilon (fun atom => maskedResidualProfiles parentMask vectors radial
        (generalCutOutputAtomEquiv data wf selection (!side) atom).val)
      (generalCutOutputState data wf selection (!side) firstState)

/-- Actual union equations suffice for both child choices. The second
diagonal is derived through the exact ordered residual reader. -/
theorem actual_both_child_masked_remainder_split {d : ℕ}
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Child).Atom) (epsilon : ℝ)
    (vectors : (M).Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radial : (M).Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    let whole := generalCutOriginalBranchPresentationFamily
      wf.linePathWellFormed wf.parentAcyclic selection presentations
    let child := generalCutOutputBranchPresentationFamily data wf selection side whole
    let combined := actualConsumedMask wf.linePathWellFormed presentations selection ∪
      childMaskLift data wf selection side
        (actualConsumedMask (ChildWF).linePathWellFormed child childSelection)
    (∀ coordinate ∈ combined, branchPrintedResidual presentations epsilon state coordinate = 0) →
    Q state * bothChildOutputProduct data wf selection side presentations childSelection
      epsilon vectors radial state =
      maskedRemainderDensity presentations epsilon combined vectors radial Q state := by
  dsimp only
  intro consumedZero
  let name := fun atom : (Child).Atom => (generalCutOutputAtomEquiv data wf selection side atom).val
  let whole := generalCutOriginalBranchPresentationFamily
    wf.linePathWellFormed wf.parentAcyclic selection presentations
  let child := generalCutOutputBranchPresentationFamily data wf selection side whole
  let parentMask := actualConsumedMask wf.linePathWellFormed presentations selection
  let childMask := actualConsumedMask (ChildWF).linePathWellFormed child childSelection
  let combined := parentMask ∪ childMaskLift data wf selection side childMask
  let firstState := generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state
  let chosenState := generalCutOutputState data wf selection side firstState
  let inherited := fun atom branch point =>
    maskedVectorCoordinateProfile parentMask vectors (name atom) branch point
  let childProfiles := maskedResidualProfiles childMask inherited (fun atom => radial (name atom))
  have parentZero : ∀ coordinate ∈ parentMask,
      branchPrintedResidual presentations epsilon state coordinate = 0 := by
    intro coordinate member
    exact consumedZero coordinate (Finset.mem_union_left _ member)
  have parentDiagonal := (actualConsumedEquations_iff_originalAffectedBondDiagonal
    wf.linePathWellFormed presentations selection epsilon state).mp parentZero
  have residual (atom : (Child).Atom) :
      definition73AllEdgeLiteralPrintedResidual child epsilon chosenState atom =
        definition73AllEdgeLiteralPrintedResidual presentations epsilon state (name atom) := by
    exact (generalCutOutput_literalPrintedResidual data wf selection side whole epsilon firstState atom).trans
      (generalCutOriginal_literalPrintedResidual wf.linePathWellFormed wf.parentAcyclic
        selection presentations epsilon state parentDiagonal (name atom))
  have childZero : ∀ coordinate ∈ childMask,
      branchPrintedResidual child epsilon chosenState coordinate = 0 := by
    intro coordinate member
    have lifted := consumedZero (name coordinate.1, coordinate.2)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨coordinate, member, rfl⟩))
    simpa only [branchPrintedResidual, residual] using lifted
  have coherence := chosen_profiles data wf selection side parentMask childMask vectors radial
  have chosenProfile : (fun atom : (Child).Atom =>
      maskedResidualProfiles combined vectors radial (name atom)) = childProfiles := by
    funext atom point
    exact coherence.1 atom point
  have siblingProfile :
      (fun atom => maskedResidualProfiles combined vectors radial
        (generalCutOutputAtomEquiv data wf selection (!side) atom).val) =
      (fun atom => maskedResidualProfiles parentMask vectors radial
        (generalCutOutputAtomEquiv data wf selection (!side) atom).val) := by
    funext atom point
    exact coherence.2 atom point
  have parentSplit := generalCutOutputs_maskedRemainderDensity_sameQ data wf selection
    presentations epsilon combined vectors radial Q state parentDiagonal
  dsimp only at parentSplit
  have orderedParent : Q state *
      (definition73AllEdgeProfileFluxProduct child epsilon
        (fun atom => maskedResidualProfiles combined vectors radial (name atom)) chosenState *
       definition73AllEdgeProfileFluxProduct
        (generalCutOutputBranchPresentationFamily data wf selection (!side) whole) epsilon
        (fun atom => maskedResidualProfiles combined vectors radial
          (generalCutOutputAtomEquiv data wf selection (!side) atom).val)
        (generalCutOutputState data wf selection (!side) firstState)) =
      maskedRemainderDensity presentations epsilon combined vectors radial Q state := by
    cases side with
    | false =>
        exact (congrArg (fun value : ℝ≥0∞ => Q state * value) (mul_comm _ _)).trans parentSplit
    | true => exact parentSplit
  rw [chosenProfile, siblingProfile] at orderedParent
  have childSplit := actualMaskedRemainder_output_split ChildData ChildWF childSelection child
    epsilon inherited (fun atom => radial (name atom)) (fun _ => 1) chosenState childZero
  dsimp only at childSplit
  simp only [maskedRemainderDensity, one_mul] at childSplit
  unfold bothChildOutputProduct
  dsimp only
  rw [childSplit]
  exact orderedParent

/-- The independently constructed original union source supplies every
copy equation simultaneously for ALL original fixed inputs and signed
clocks, so no factorization, source-support or alignment premise remains. -/
theorem ae_originalUnionSource_both_child_output_factors (d : ℕ)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Child).Atom) :
    let name := fun atom : (Child).Atom => (generalCutOutputAtomEquiv data wf selection side atom).val
    let originalChildSelection := childSelection.image name
    ∀ᵐ block ∂blockMeasure wf.linePathWellFormed selection originalChildSelection wf.parentAcyclic d,
    ∀ (fixed : Definition73FixedPhaseConfiguration d M) (epsilon : ℝ) (times : (M).Atom → ℝ)
      (vectors : (M).Atom → Bool → PhasePoint d → ℝ≥0∞) (radial : (M).Atom → ℝ → ℝ≥0∞)
      (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞),
    let state := (allEdgeReader wf.linePathWellFormed selection originalChildSelection d fixed block, times)
    let whole := generalCutOriginalBranchPresentationFamily
      wf.linePathWellFormed wf.parentAcyclic selection presentations
    let child := generalCutOutputBranchPresentationFamily data wf selection side whole
    let combined := actualConsumedMask wf.linePathWellFormed presentations selection ∪
      childMaskLift data wf selection side
        (actualConsumedMask (ChildWF).linePathWellFormed child childSelection)
    Q state * bothChildOutputProduct data wf selection side presentations childSelection
      epsilon vectors radial state =
      maskedRemainderDensity presentations epsilon combined vectors radial Q state := by
  dsimp only
  let name := fun atom : (Child).Atom => (generalCutOutputAtomEquiv data wf selection side atom).val
  filter_upwards [ae_blockMeasure_consumedEquations wf.linePathWellFormed
    selection (childSelection.image name) wf.parentAcyclic d presentations] with block copied
  intro fixed epsilon times vectors radial Q
  apply actual_both_child_masked_remainder_split data wf selection side presentations
    childSelection epsilon vectors radial Q
    (allEdgeReader wf.linePathWellFormed selection (childSelection.image name) d fixed block, times)
  intro coordinate member
  have unionEq := actual_both_child_consumedMask_union data wf selection side presentations childSelection
  dsimp only at unionEq
  unfold childMaskLift at member
  rw [unionEq] at member
  rcases Finset.mem_union.mp member with parentMember | childMember
  · exact (copied fixed epsilon times).1 coordinate parentMember
  · exact (copied fixed epsilon times).2 coordinate childMember

end

end Boltzmann.Molecule.ActualBothChildSourceFactors
