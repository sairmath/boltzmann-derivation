module

public import Boltzmann.Molecule.ActualTopCWeightedSupport
public import Boltzmann.Molecule.ActualTopCFreeBottom

/-!
# Complete actual top-C cut readers on the genuine weighted source

The exact restoration pushforward proved in C2288 supplies original bond
support. C2287 uses precisely that support to recover the complete free
raw state; the existing anchored-cut theorem then recovers the copied fixed
tuple at this SAME free state. These are the actual inputs needed by the
retained-TOP native source consumer, not assumed reader identifications.
All AE statements remain under the one-flux weighted source. No assertion
is transferred to the unweighted product or arbitrary fixed fibers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTopCWeightedReadback

open Classical MeasureTheory
open RawIncidence.OvSegment GeneralCutPhaseReader
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutAnchoredIntegral GeneralCutOriginalFactors
open ActualNormalCSourceReadback ActualNormalCBottomAngular ActualNormalCFreeRawAngular
open ActualTopCWeightedSupport ActualTopCFreeBottom
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "M" => source.incidence
local notation "S" => (Finset.univ.erase site)
local notation "Free" => MoleculeData.incidence (generalCutOutputData source wf S true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData source wf S false)

/-- Complete free raw-state recovery under the actual weighted source,
including all retained clocks and isolated empty-line coordinates. -/
theorem ae_weightedSource_actualFreeReader
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      ActualNormalCFreeReadback.actualFreeReader source wf site
        (restoration source wf site full kind shape schedule first presentations epsilon pair) =
          pair.2 := by
  filter_upwards [ae_weightedSource_originalAffectedBondDiagonal source wf site full kind shape
    schedule first presentations hd he] with pair diagonal
  exact actualFreeReader_restore_of_diagonal source wf site full kind shape schedule first
    presentations epsilon pair.2 pair.1 diagonal

/-- The proved complete free reader supplies the genuine copied fixed
tuple, with the original clock tuple and the same restored original state. -/
theorem ae_weightedSource_copiedFixedTuple
    (full : source.IsFull) (kind : (M).atomKind site = .C)
    (shape : (Fixed).PieceIsThree Finset.univ Finset.univ) {d : ℕ}
    (schedule : (M).Definition73AtomLinearization)
    (first : (schedule.indexOf site).val = 0)
    (presentations : (M).Definition73AtomBranchPresentationFamily)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᵐ pair ∂weightedSource source wf site full kind shape (d := d) schedule presentations epsilon,
      generalCutOutputFixedParameters source wf S d false
        (generalCutAnchoredParameters source wf S d
          (ReviewerP814MixedTwoNativeInsertion.full_original_fixed source full d)
          (definition73RestrictStarPhase d (Free) pair.2.1, pair.2.2)) =
        definition73RestrictFixedPhase d (Fixed)
          (generalCutOutputState source wf S false
            (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S
              (restoration source wf site full kind shape schedule first presentations epsilon pair))).1 := by
  filter_upwards [ae_weightedSource_actualFreeReader source wf site full kind shape
    schedule first presentations hd he] with pair freeRead
  exact ReviewerP814MixedTwoAnchorReadback.anchored_fixed_tuple_eq_actual_reader_of_free_readback
    source wf full S
    (restoration source wf site full kind shape schedule first presentations epsilon pair)
    pair.2 freeRead.symm

end

end Boltzmann.Molecule.ActualTopCWeightedReadback
