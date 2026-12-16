module

public import Boltzmann.Molecule.ActualVectorSourceProfileFactors
public import Boltzmann.Molecule.ActualVectorClockGluing
public import Boltzmann.Molecule.Definition814ActualMaskedBranchRemainder

/-!
# Actual masked-profile integral on the vector-copy and signed-clock source

Locked paper: Proposition 8.14, equations (8.5)--(8.6), printed pp. 72--73.
The consumed mask is the existing ORIGINAL O-branch mask of the actual cut.
Its remaining profiles and every printed flux are integrated on the SAME
original vector-copy measure times the original signed-clock volume.

The actual source supplies its own affected-bond diagonal. The anchored
free and fixed output factors therefore multiply to the original factor
AE, with the SAME supplied original fixed tuple. The free vector/clock
block is outermost; the inner vector measure is its actual dependent
fixed-copy fiber. The one joint Q is pulled back by the actual output
coordinate equivalence, and is never replaced by a product of tests.

Only measurability of the ordinary profiles and Q is required. Empty
carriers, infinite lower integrals, arbitrary signed clocks and real
epsilon are retained. This is not a full radial/contact source identity,
a singular-profile limit, or the unrestricted physical operator law.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMaskedVectorClockIntegral

open Classical MeasureTheory
open RawIncidence.OvSegment.OriginalVectorChart
open RawIncidence.OvSegment.OriginalVectorMeasure
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open ActualCutStarVectorSplit ActualStarVectorMeasureGluing
open ActualMaskedBranchRemainder MaskedVectorRemainder
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputCarriers
open MoleculeData.GeneralCutOutputFactors MoleculeData.GeneralCutOutputVolume
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "Free" => MoleculeData.incidence
  (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence
  (generalCutOutputData data wellFormed selection false)
local notation "B" => OriginalVectorPhaseBlocks hp selection d
local notation "BF" => VectorPhaseBlocksOnSide data wellFormed selection d true
local notation "BX" => VectorPhaseBlocksOnSide data wellFormed selection d false
local notation "T" => Definition73RealAtomTimes M
local notation "TF" => Definition73RealAtomTimes Free
local notation "TX" => Definition73RealAtomTimes Fixed

/-- Exact finite-profile source-facing composition after the actual
consumed O-vector constraints. Both output factors use the SAME anchored
fixed parameters; there is no supplied diagonal or factor identity. -/
theorem lintegral_masked_originalVectorClock_actualOutputs
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (vectorProfiles : (M).Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : (M).Atom → ℝ → ℝ≥0∞)
    (measurableVector : ∀ atom branch, Measurable (vectorProfiles atom branch))
    (measurableRadial : ∀ atom, Measurable (radialProfiles atom))
    (Q : Definition73RealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q) :
    let profiles := maskedResidualProfiles
      (actualConsumedMask hp presentations selection) vectorProfiles radialProfiles
    let original := generalCutOriginalBranchPresentationFamily hp ha selection presentations
    let free := generalCutOutputBranchPresentationFamily data wellFormed selection true original
    let fixed := generalCutOutputBranchPresentationFamily data wellFormed selection false original
    let freeProfiles := fun atom =>
      profiles (generalCutOutputAtomEquiv data wellFormed selection true atom).val
    let fixedProfiles := fun atom =>
      profiles (generalCutOutputAtomEquiv data wellFormed selection false atom).val
    let parameters := generalCutAnchoredParameters data wellFormed selection d originalFixed
    let chart := generalCutOutputRealAssociatedMeasurableEquiv data wellFormed selection d
    let freeInput := fun outer : BF × TF =>
      (vectorStarReader data wellFormed selection d true outer.1, outer.2)
    let fixedInput := fun inner : BX × TX =>
      (vectorStarReader data wellFormed selection d false inner.1, inner.2)
    (∫⁻ point : B × T,
      Q (originalVectorStarReader hp selection d point.1, point.2) *
        definition73AllEdgeProfileFluxProduct presentations epsilon profiles
          (originalVectorAllEdgeReader hp selection d originalFixed point.1, point.2)
      ∂(originalVectorBlockMeasure hp ha selection d).prod (volume : Measure T)) =
      ∫⁻ outer : BF × TF, ∫⁻ inner : BX × TX,
        Q (chart.symm (freeInput outer, fixedInput inner)) *
          (definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
              (generalCutOutputParameterizedState data wellFormed selection d true
                (parameters (freeInput outer)) (freeInput outer)) *
            definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
              (generalCutOutputParameterizedState data wellFormed selection d false
                (parameters (freeInput outer)) (fixedInput inner)))
        ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
          (volume : Measure TX)
        ∂(freeVectorBlockMeasure data wellFormed selection d).prod
          (volume : Measure TF) := by
  intro profiles original free fixed freeProfiles fixedProfiles parameters chart freeInput fixedInput
  let density : Definition73RealAssociatedVariables d Free ×
      Definition73RealAssociatedVariables d Fixed → ℝ≥0∞ := fun pair =>
    Q (chart.symm pair) *
      (definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
          (generalCutOutputParameterizedState data wellFormed selection d true
            (parameters pair.1) pair.1) *
        definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
          (generalCutOutputParameterizedState data wellFormed selection d false
            (parameters pair.1) pair.2))
  let W : (BF × TF) × (BX × TX) → ℝ≥0∞ := fun pair =>
    density (freeInput pair.1, fixedInput pair.2)
  have measurableProfiles : ∀ atom, Measurable (profiles atom) :=
    measurable_maskedResidualProfiles
      (actualConsumedMask hp presentations selection) vectorProfiles radialProfiles
      measurableVector measurableRadial
  have hparameters : Measurable parameters :=
    measurable_generalCutAnchoredParameters data wellFormed selection d originalFixed
  have hfreeState : Measurable (fun pair : Definition73RealAssociatedVariables d Free ×
      Definition73RealAssociatedVariables d Fixed =>
      generalCutOutputParameterizedState data wellFormed selection d true
        (parameters pair.1) pair.1) :=
    (measurable_generalCutOutputParameterizedState data wellFormed selection d true).comp
      (f := fun pair : Definition73RealAssociatedVariables d Free ×
        Definition73RealAssociatedVariables d Fixed => (parameters pair.1, pair.1))
      ((hparameters.comp measurable_fst).prodMk measurable_fst)
  have hfixedState : Measurable (fun pair : Definition73RealAssociatedVariables d Free ×
      Definition73RealAssociatedVariables d Fixed =>
      generalCutOutputParameterizedState data wellFormed selection d false
        (parameters pair.1) pair.2) :=
    (measurable_generalCutOutputParameterizedState data wellFormed selection d false).comp
      (f := fun pair : Definition73RealAssociatedVariables d Free ×
        Definition73RealAssociatedVariables d Fixed => (parameters pair.1, pair.2))
      ((hparameters.comp measurable_fst).prodMk measurable_snd)
  have hdensity : Measurable density :=
    (hQ.comp chart.symm.measurable).mul
      (((measurable_definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
        (fun atom => measurableProfiles _)).comp hfreeState).mul
          ((measurable_definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
            (fun atom => measurableProfiles _)).comp hfixedState))
  have hfreeInput : Measurable freeInput :=
    ((vectorStarPhaseEquiv data wellFormed selection d true).measurable.comp
      measurable_fst).prodMk measurable_snd
  have hfixedInput : Measurable fixedInput :=
    ((vectorStarPhaseEquiv data wellFormed selection d false).measurable.comp
      measurable_fst).prodMk measurable_snd
  have hW : Measurable W :=
    hdensity.comp ((hfreeInput.comp measurable_fst).prodMk
      (hfixedInput.comp measurable_snd))
  have chartRead (block : B) (times : T) :
      (freeInput ((actualVectorBlockSplit data wellFormed selection d block).1,
          (generalCutOutputTimeMeasurableEquiv data wellFormed selection times).1),
        fixedInput ((actualVectorBlockSplit data wellFormed selection d block).2,
          (generalCutOutputTimeMeasurableEquiv data wellFormed selection times).2)) =
      chart (originalVectorStarReader hp selection d block, times) := by
    change
      ((vectorStarReader data wellFormed selection d true
          (actualVectorBlockSplit data wellFormed selection d block).1,
          (generalCutOutputTimeMeasurableEquiv data wellFormed selection times).1),
        (vectorStarReader data wellFormed selection d false
          (actualVectorBlockSplit data wellFormed selection d block).2,
          (generalCutOutputTimeMeasurableEquiv data wellFormed selection times).2)) =
      (((generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
          (originalVectorStarReader hp selection d block)).1,
          (generalCutOutputTimeMeasurableEquiv data wellFormed selection times).1),
        ((generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
          (originalVectorStarReader hp selection d block)).2,
          (generalCutOutputTimeMeasurableEquiv data wellFormed selection times).2))
    rw [actualVectorBlockSplit_eq_restrict]
    exact congrArg (fun pair : Definition73StarPhaseConfiguration d Free ×
        Definition73StarPhaseConfiguration d Fixed =>
      ((pair.1, (generalCutOutputTimeMeasurableEquiv data wellFormed selection times).1),
        (pair.2, (generalCutOutputTimeMeasurableEquiv data wellFormed selection times).2)))
      (vectorStarReader_restrict_pair data wellFormed selection d block)
  have gluing := ActualVectorClockGluing.lintegral_originalVectorClock_actualSplit
    data wellFormed selection d (Q := W) hW
  refine Eq.trans ?_ gluing
  apply lintegral_congr_ae
  have factors := ActualVectorSourceProfileFactors.ae_originalOutputProfile
    data wellFormed selection d originalFixed presentations epsilon profiles
  filter_upwards [(Measure.quasiMeasurePreserving_fst
    (μ := originalVectorBlockMeasure hp ha selection d)
    (ν := (volume : Measure T))).ae factors] with point factor
  change Q (originalVectorStarReader hp selection d point.1, point.2) *
      definition73AllEdgeProfileFluxProduct presentations epsilon profiles
        (originalVectorAllEdgeReader hp selection d originalFixed point.1, point.2) =
    density (freeInput ((actualVectorBlockSplit data wellFormed selection d point.1).1,
        (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).1),
      fixedInput ((actualVectorBlockSplit data wellFormed selection d point.1).2,
        (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).2))
  rw [chartRead]
  dsimp only [density]
  rw [chart.symm_apply_apply, factor point.2]

end

end Boltzmann.Molecule.ActualMaskedVectorClockIntegral
