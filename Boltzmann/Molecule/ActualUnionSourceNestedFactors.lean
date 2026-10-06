module

public import Boltzmann.Molecule.ActualNestedConsumedMask
public import Boltzmann.Molecule.ActualNestedMaskedRemainder
public import Boltzmann.Molecule.OriginalUnionStarSource

/-!
# The original union source supplies the actual three-output factors

The source is native untouched-star volume times the duplicate-free
original union-class chain product. The actual free-child selection is
decoded to original atoms; exact maximal-class geometry identifies its
consumed-mask union. The source's own simultaneous copy equations then
feed the proved literal three-output remainder identity. No copy,
mask-alignment, branch-alignment or factorization premise is retained.

Every original fixed parameter, signed clock, radial factor and joint Q
remains unchanged. This is an AE factor identity on its OWN finite vector
source, not an identification of that source with the unstrengthened
first-cut source, a radial/contact limit, or full Proposition 8.18.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnionSourceNestedFactors

open Classical MeasureTheory
open ActualMaskedBranchRemainder MaskedVectorRemainder
open ActualNestedConsumedMask ActualNestedMaskedRemainder OriginalUnionStarSource
open RawIncidence.OvSegment.GeneralCutOriginalFactors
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

/-- The actual union source provides the complete nested factor identity
on one full-measure set, simultaneously for all fixed inputs and clocks. -/
theorem ae_originalUnionSource_nested_output_factors (d : ℕ)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (childSelection : Finset (Free).Atom) :
    let freeName := fun atom : (Free).Atom =>
      (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let originalChildSelection := childSelection.image freeName
    ∀ᵐ block ∂blockMeasure wellFormed.linePathWellFormed selection originalChildSelection
        wellFormed.parentAcyclic d,
    ∀ (fixed : Definition73FixedPhaseConfiguration d M) (epsilon : ℝ)
      (times : (M).Atom → ℝ)
      (vectorProfiles : (M).Atom → Bool → PhasePoint d → ℝ≥0∞)
      (radialProfiles : (M).Atom → ℝ → ℝ≥0∞)
      (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞),
    let state := (allEdgeReader wellFormed.linePathWellFormed selection originalChildSelection
      d fixed block, times)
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
  let freeName := fun atom : (Free).Atom =>
    (generalCutOutputAtomEquiv data wellFormed selection true atom).val
  filter_upwards [ae_blockMeasure_consumedEquations wellFormed.linePathWellFormed
    selection (childSelection.image freeName) wellFormed.parentAcyclic d presentations]
    with block copied
  intro fixed epsilon times vectorProfiles radialProfiles Q
  apply actual_nested_masked_remainder_split data wellFormed selection presentations
    childSelection epsilon vectorProfiles radialProfiles Q
    (allEdgeReader wellFormed.linePathWellFormed selection (childSelection.image freeName)
      d fixed block, times)
  intro coordinate member
  have unionEq := actual_nested_consumedMask_union data wellFormed selection presentations
    childSelection
  dsimp only at unionEq
  rw [unionEq] at member
  rcases Finset.mem_union.mp member with parentMember | childMember
  · exact (copied fixed epsilon times).1 coordinate parentMember
  · exact (copied fixed epsilon times).2 coordinate childMember

end

end Boltzmann.Molecule.ActualUnionSourceNestedFactors
