module

public import Boltzmann.Molecule.ActualMaskedVectorClockIntegral
public import Boltzmann.Molecule.ActualVectorClockSignedGluing

/-!
# Signed masked-profile integration on the actual vector/clock source


Proposition 8.14, equations (8.5)--(8.6), printed pp. 72--73. The original
vector-copy measure supplies its own affected-bond diagonal. Its actual
output factor identity and exact star/clock chart therefore transport
the SAME measurable real Q and actual masked profiles to free-outer,
dependent-fixed-inner integration, at the SAME supplied original fixed
tuple. Neither an all-C hypothesis nor a target factor/L1 law is assumed.

Original-source L1 gives almost-everywhere inner L1 of the FULL weighted
integrand, and L1 of the outer weighted signed integral. The free factor
is moved outside the inner integral by multiplication, never division;
no unweighted inner L1 is claimed where the free factor can vanish.
Every original radial profile and printed flux remains once, including
empty carriers. This theorem does not integrate an independent fixed
volume or assert a radial limit or unrestricted physical operator law.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMaskedVectorClockSignedIntegral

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

/-- Signed actual masked-profile gluing with original-source L1 only.
The inner L1 conclusion retains the free multiplier; the fixed-copy
measure and both output anchors depend on the SAME outer free block. -/
theorem integrable_and_integral_masked_originalVectorClock_actualOutputs
    (originalFixed : Definition73FixedPhaseConfiguration d M)
    (presentations : (M).Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (vectorProfiles : (M).Atom → Bool → PhasePoint d → ℝ≥0∞)
    (radialProfiles : (M).Atom → ℝ → ℝ≥0∞)
    (measurableVector : ∀ atom branch, Measurable (vectorProfiles atom branch))
    (measurableRadial : ∀ atom, Measurable (radialProfiles atom))
    (Q : Definition73RealAssociatedVariables d M → ℝ) (hQ : Measurable Q)
    (sourceL1 : Integrable (fun point : B × T =>
      Q (originalVectorStarReader hp selection d point.1, point.2) *
        (definition73AllEdgeProfileFluxProduct presentations epsilon
          (maskedResidualProfiles (actualConsumedMask hp presentations selection)
            vectorProfiles radialProfiles)
          (originalVectorAllEdgeReader hp selection d originalFixed point.1, point.2)).toReal)
      ((originalVectorBlockMeasure hp ha selection d).prod (volume : Measure T))) :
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
    let left := fun outer : BF × TF =>
      (definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
        (generalCutOutputParameterizedState data wellFormed selection d true
          (parameters (freeInput outer)) (freeInput outer))).toReal
    let right := fun pair : (BF × TF) × (BX × TX) =>
      (definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
        (generalCutOutputParameterizedState data wellFormed selection d false
          (parameters (freeInput pair.1)) (fixedInput pair.2))).toReal
    (∀ᵐ outer : BF × TF ∂(freeVectorBlockMeasure data wellFormed selection d).prod
        (volume : Measure TF),
      Integrable (fun inner : BX × TX =>
        left outer * (Q (chart.symm (freeInput outer, fixedInput inner)) * right (outer, inner)))
        ((fixedVectorBlockFiber data wellFormed selection d outer.1).prod
          (volume : Measure TX))) ∧
    Integrable (fun outer : BF × TF => left outer *
      ∫ inner : BX × TX, Q (chart.symm (freeInput outer, fixedInput inner)) * right (outer, inner)
        ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
          (volume : Measure TX))
      ((freeVectorBlockMeasure data wellFormed selection d).prod (volume : Measure TF)) ∧
    (∫ point : B × T,
      Q (originalVectorStarReader hp selection d point.1, point.2) *
        (definition73AllEdgeProfileFluxProduct presentations epsilon profiles
          (originalVectorAllEdgeReader hp selection d originalFixed point.1, point.2)).toReal
      ∂(originalVectorBlockMeasure hp ha selection d).prod (volume : Measure T)) =
      ∫ outer : BF × TF, left outer *
        ∫ inner : BX × TX, Q (chart.symm (freeInput outer, fixedInput inner)) * right (outer, inner)
          ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
            (volume : Measure TX)
          ∂(freeVectorBlockMeasure data wellFormed selection d).prod
            (volume : Measure TF) := by
  intro profiles original free fixed freeProfiles fixedProfiles parameters chart freeInput fixedInput
    left right
  let density : Definition73RealAssociatedVariables d Free ×
      Definition73RealAssociatedVariables d Fixed → ℝ := fun pair =>
    (definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
      (generalCutOutputParameterizedState data wellFormed selection d true
        (parameters pair.1) pair.1)).toReal *
      (Q (chart.symm pair) *
        (definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
          (generalCutOutputParameterizedState data wellFormed selection d false
            (parameters pair.1) pair.2)).toReal)
  let W : (BF × TF) × (BX × TX) → ℝ := fun pair =>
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
    (((measurable_definition73AllEdgeProfileFluxProduct free epsilon freeProfiles
      (fun atom => measurableProfiles _)).comp hfreeState).ennreal_toReal).mul
      ((hQ.comp chart.symm.measurable).mul
        (((measurable_definition73AllEdgeProfileFluxProduct fixed epsilon fixedProfiles
          (fun atom => measurableProfiles _)).comp hfixedState).ennreal_toReal))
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
  have sourceEq :
      (fun point : B × T => W
        (((actualVectorBlockSplit data wellFormed selection d point.1).1,
            (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).1),
          ((actualVectorBlockSplit data wellFormed selection d point.1).2,
            (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).2))) =ᵐ[
        (originalVectorBlockMeasure hp ha selection d).prod (volume : Measure T)]
      (fun point : B × T => Q (originalVectorStarReader hp selection d point.1, point.2) *
        (definition73AllEdgeProfileFluxProduct presentations epsilon profiles
          (originalVectorAllEdgeReader hp selection d originalFixed point.1, point.2)).toReal) := by
    have factors := ActualVectorSourceProfileFactors.ae_originalOutputProfile
      data wellFormed selection d originalFixed presentations epsilon profiles
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := originalVectorBlockMeasure hp ha selection d)
      (ν := (volume : Measure T))).ae factors] with point factor
    change density
      (freeInput ((actualVectorBlockSplit data wellFormed selection d point.1).1,
          (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).1),
        fixedInput ((actualVectorBlockSplit data wellFormed selection d point.1).2,
          (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).2)) = _
    rw [chartRead]
    dsimp only [density]
    rw [chart.symm_apply_apply]
    have factorReal := congrArg ENNReal.toReal (factor point.2)
    rw [ENNReal.toReal_mul] at factorReal
    rw [← factorReal]
    ring
  have gluing := ActualVectorClockSignedGluing.integral_originalVectorClock_actualSplit
    data wellFormed selection d W hW (sourceL1.congr sourceEq.symm)
  have innerEq (outer : BF × TF) :
      (∫ inner : BX × TX, W (outer, inner)
        ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
          (volume : Measure TX)) =
      left outer * ∫ inner : BX × TX,
        Q (chart.symm (freeInput outer, fixedInput inner)) * right (outer, inner)
        ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
          (volume : Measure TX) :=
    integral_const_mul (left outer)
      (fun inner => Q (chart.symm (freeInput outer, fixedInput inner)) * right (outer, inner))
  refine ⟨gluing.1, gluing.2.1.congr (Filter.Eventually.of_forall innerEq), ?_⟩
  exact (integral_congr_ae sourceEq.symm).trans
    (gluing.2.2.trans (integral_congr_ae (Filter.Eventually.of_forall innerEq)))

end

end Boltzmann.Molecule.ActualMaskedVectorClockSignedIntegral
