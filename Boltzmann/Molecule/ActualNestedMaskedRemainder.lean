module

public import Boltzmann.Molecule.ActualNestedMaskedProfiles

/-!
# Literal three-output factors on the original union-copy equations

For two actual consecutive free-side cuts, original union-mask equations
imply both required bond diagonals. The second diagonal is derived using
the literal ordered residual readback, not supplied independently.
The three actual output products then recover the original union-masked
remainder with SAME Q, each radial factor and each incoming flux once.

This is the finite factor step in the p.74 iteration. The explicit
union-copy equations must still be supplied by its own coherent source;
no source measure is inferred from these equations or their support.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedMaskedRemainder

open Classical ActualMaskedBranchRemainder MaskedVectorRemainder
open ActualNestedMaskedProfiles
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.OriginalChainBranchResidual
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "FreeData" => generalCutOutputData data wellFormed selection true
local notation "FreeWF" => generalCutOutputData_wellFormed data wellFormed selection true
local notation "Free" => MoleculeData.incidence FreeData

/-- The original union equations, not an assumed second-source law, give
the exact three-output remainder identity for the actual nested cuts. -/
theorem actual_nested_masked_remainder_split {d : ℕ}
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Free).Atom) (epsilon : ℝ)
    (vectorProfiles : (M).Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : (M).Atom → ℝ → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    let freeName := fun atom : (Free).Atom =>
      (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let whole := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true whole
    let parentMask := actualConsumedMask wellFormed.linePathWellFormed presentations selection
    let childMask := actualConsumedMask (FreeWF).linePathWellFormed free childSelection
    let combined := parentMask ∪ childMask.image
      (fun coordinate => (freeName coordinate.1, coordinate.2))
    let firstState := generalCutOriginalState
      wellFormed.linePathWellFormed wellFormed.parentAcyclic selection state
    let freeState := generalCutOutputState data wellFormed selection true firstState
    let childWhole := generalCutOriginalBranchPresentationFamily
      (FreeWF).linePathWellFormed (FreeWF).parentAcyclic childSelection free
    let childState := generalCutOriginalState
      (FreeWF).linePathWellFormed (FreeWF).parentAcyclic childSelection freeState
    let inheritedVector := fun atom branch point =>
      maskedVectorCoordinateProfile parentMask vectorProfiles (freeName atom) branch point
    let childProfiles := maskedResidualProfiles childMask inheritedVector
      (fun atom => radialProfiles (freeName atom))
    (∀ coordinate ∈ combined,
      branchPrintedResidual presentations epsilon state coordinate = 0) →
    Q state *
      ((definition73AllEdgeProfileFluxProduct
          (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection true childWhole)
          epsilon (fun atom => childProfiles
            (generalCutOutputAtomEquiv FreeData FreeWF childSelection true atom).val)
          (generalCutOutputState FreeData FreeWF childSelection true childState) *
        definition73AllEdgeProfileFluxProduct
          (generalCutOutputBranchPresentationFamily FreeData FreeWF childSelection false childWhole)
          epsilon (fun atom => childProfiles
            (generalCutOutputAtomEquiv FreeData FreeWF childSelection false atom).val)
          (generalCutOutputState FreeData FreeWF childSelection false childState)) *
        definition73AllEdgeProfileFluxProduct
          (generalCutOutputBranchPresentationFamily data wellFormed selection false whole)
          epsilon (fun atom => maskedResidualProfiles parentMask vectorProfiles radialProfiles
            (generalCutOutputAtomEquiv data wellFormed selection false atom).val)
          (generalCutOutputState data wellFormed selection false firstState)) =
      maskedRemainderDensity presentations epsilon combined vectorProfiles radialProfiles Q state := by
  dsimp only
  intro consumedZero
  let freeName := fun atom : (Free).Atom =>
    (generalCutOutputAtomEquiv data wellFormed selection true atom).val
  let whole := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection presentations
  let free := generalCutOutputBranchPresentationFamily data wellFormed selection true whole
  let parentMask := actualConsumedMask wellFormed.linePathWellFormed presentations selection
  let childMask := actualConsumedMask (FreeWF).linePathWellFormed free childSelection
  let combined := parentMask ∪ childMask.image
    (fun coordinate => (freeName coordinate.1, coordinate.2))
  let firstState := generalCutOriginalState
    wellFormed.linePathWellFormed wellFormed.parentAcyclic selection state
  let freeState := generalCutOutputState data wellFormed selection true firstState
  let inheritedVector := fun atom branch point =>
    maskedVectorCoordinateProfile parentMask vectorProfiles (freeName atom) branch point
  let childProfiles := maskedResidualProfiles childMask inheritedVector
    (fun atom => radialProfiles (freeName atom))
  have parentZero : ∀ coordinate ∈ parentMask,
      branchPrintedResidual presentations epsilon state coordinate = 0 := by
    intro coordinate member
    exact consumedZero coordinate (Finset.mem_union_left _ member)
  have parentDiagonal := (actualConsumedEquations_iff_originalAffectedBondDiagonal
    wellFormed.linePathWellFormed presentations selection epsilon state).mp parentZero
  have residual (atom : (Free).Atom) :
      definition73AllEdgeLiteralPrintedResidual free epsilon freeState atom =
        definition73AllEdgeLiteralPrintedResidual presentations epsilon state (freeName atom) := by
    exact (generalCutOutput_literalPrintedResidual data wellFormed selection true whole
      epsilon firstState atom).trans
        (generalCutOriginal_literalPrintedResidual wellFormed.linePathWellFormed
          wellFormed.parentAcyclic selection presentations epsilon state parentDiagonal (freeName atom))
  have childZero : ∀ coordinate ∈ childMask,
      branchPrintedResidual free epsilon freeState coordinate = 0 := by
    intro coordinate member
    have lifted := consumedZero (freeName coordinate.1, coordinate.2)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨coordinate, member, rfl⟩))
    simpa only [branchPrintedResidual, residual] using lifted
  have coherence := actual_nested_masked_profiles data wellFormed selection
    presentations childSelection vectorProfiles radialProfiles
  have freeProfile :
      (fun atom : (Free).Atom => maskedResidualProfiles combined vectorProfiles radialProfiles
        (freeName atom)) = childProfiles := by
    funext atom value
    exact coherence.2.1 atom value
  have fixedProfile :
      (fun atom => maskedResidualProfiles combined vectorProfiles radialProfiles
        (generalCutOutputAtomEquiv data wellFormed selection false atom).val) =
      (fun atom => maskedResidualProfiles parentMask vectorProfiles radialProfiles
        (generalCutOutputAtomEquiv data wellFormed selection false atom).val) := by
    funext atom value
    exact coherence.2.2 atom value
  have parentSplit := generalCutOutputs_maskedRemainderDensity_sameQ data wellFormed selection
    presentations epsilon combined vectorProfiles radialProfiles Q state parentDiagonal
  dsimp only at parentSplit
  rw [freeProfile, fixedProfile] at parentSplit
  have childSplit := actualMaskedRemainder_output_split FreeData FreeWF childSelection free
    epsilon inheritedVector (fun atom => radialProfiles (freeName atom))
    (fun _ => 1) freeState childZero
  dsimp only at childSplit
  simp only [maskedRemainderDensity, one_mul] at childSplit
  rw [childSplit]
  exact parentSplit

end

end Boltzmann.Molecule.ActualNestedMaskedRemainder
