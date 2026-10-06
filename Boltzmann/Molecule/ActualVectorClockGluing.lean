module

public import Boltzmann.Molecule.Definition814ActualStarVectorMeasureGluing
public import Boltzmann.Molecule.Definition812GeneralCutOutputVolume

/-!
# Exact original vector-copy and signed-clock gluing

Locked paper: Proposition 8.14, equations (8.3)--(8.6), printed pp. 72--73.
The existing original vector-copy measure is extended by the original
signed-clock volume. The actual atom partition splits those clocks with
scalar one. Tonelli then puts the free vector/clock block outside and the
fixed vector/clock block inside, keeping the SAME dependent fixed-copy
fiber. The jointly measurable nonnegative weight need not factorize.

No new source or kernel is defined. Empty atom/star carriers and infinite
integrals are included. This is a vector-copy/time identity, not a full
radial/contact source identification or a singular-profile limit. The
source-facing profile factors are a separate application.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualVectorClockGluing

open Classical MeasureTheory
open RawIncidence.OvSegment.OriginalVectorChart
open RawIncidence.OvSegment.OriginalVectorMeasure
open ActualCutStarVectorSplit ActualCutClassProduct
open ActualStarVectorMeasureGluing
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputVolume
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "B" => OriginalVectorPhaseBlocks hp selection d
local notation "BF" => VectorPhaseBlocksOnSide data wellFormed selection d true
local notation "BX" => VectorPhaseBlocksOnSide data wellFormed selection d false
local notation "UX" => UntouchedOnSide data wellFormed selection false → PhasePoint d
local notation "T" => Definition73RealAtomTimes data.incidence
local notation "TF" => Definition73RealAtomTimes
  (MoleculeData.incidence (generalCutOutputData data wellFormed selection true))
local notation "TX" => Definition73RealAtomTimes
  (MoleculeData.incidence (generalCutOutputData data wellFormed selection false))

/-- Original vector blocks and original signed clocks have the exact
free-outer/fixed-inner formula. The inner vector law depends on the SAME
outer free block, not on an independent copy or on its clock coordinates. -/
theorem lintegral_originalVectorClock_actualSplit
    {Q : (BF × TF) × (BX × TX) → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ point : B × T,
      Q (((actualVectorBlockSplit data wellFormed selection d point.1).1,
            (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).1),
          ((actualVectorBlockSplit data wellFormed selection d point.1).2,
            (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).2))
      ∂(originalVectorBlockMeasure hp ha selection d).prod (volume : Measure T)) =
      ∫⁻ outer : BF × TF, ∫⁻ inner : BX × TX, Q (outer, inner)
        ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
          (volume : Measure TX)
        ∂(freeVectorBlockMeasure data wellFormed selection d).prod
          (volume : Measure TF) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod
      (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure UX) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure T) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure TF) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure TX) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  let clock := generalCutOutputTimeMeasurableEquiv data wellFormed selection
  let split := actualVectorBlockSplit data wellFormed selection d
  let W : (BF × BX) × (TF × TX) → ℝ≥0∞ := fun point =>
    Q ((point.1.1, point.2.1), (point.1.2, point.2.2))
  have hW : Measurable W :=
    hQ.comp (((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd)))
  let H : BF × BX → ℝ≥0∞ := fun pair =>
    ∫⁻ freeTimes : TF, ∫⁻ fixedTimes : TX, W (pair, (freeTimes, fixedTimes))
  have hH : Measurable H := by
    have joint : Measurable (fun point : ((BF × BX) × TF) × TX =>
        W (point.1.1, (point.1.2, point.2))) :=
      hW.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact joint.lintegral_prod_right'.lintegral_prod_right'
  let fiberIntegral : BF × TF → ℝ≥0∞ := fun outer =>
    ∫⁻ inner : BX × TX, Q (outer, inner)
      ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
        (volume : Measure TX)
  have fiberIntegral_eq (outer : BF × TF) :
      fiberIntegral outer =
        ∫⁻ untouched : UX, ∫⁻ fixedTimes : TX,
          Q (outer, ((untouched,
            fixedCopiesFromFree data wellFormed selection d outer.1.2), fixedTimes)) := by
    have joint : Measurable (fun inner : BX × TX => Q (outer, inner)) :=
      hQ.comp measurable_prodMk_left
    exact (lintegral_prod _ joint.aemeasurable).trans
      (lintegral_fixedVectorBlockFiber data wellFormed selection d outer.1
        joint.lintegral_prod_right')
  have hFiberIntegral : Measurable fiberIntegral := by
    have copies := measurable_fixedCopiesFromFree data wellFormed selection d
    have joint : Measurable (fun point : ((BF × TF) × UX) × TX =>
        Q (point.1.1, ((point.1.2,
          fixedCopiesFromFree data wellFormed selection d point.1.1.1.2), point.2))) := by
      fun_prop
    have same : fiberIntegral = fun outer : BF × TF =>
        ∫⁻ untouched : UX, ∫⁻ fixedTimes : TX,
          Q (outer, ((untouched,
            fixedCopiesFromFree data wellFormed selection d outer.1.2), fixedTimes)) :=
      funext fiberIntegral_eq
    rw [same]
    exact joint.lintegral_prod_right'.lintegral_prod_right'
  have sourceMeasurable : Measurable (fun point : B × T =>
      W (split point.1, clock point.2)) :=
    hW.comp (((measurable_actualVectorBlockSplit data wellFormed selection d).comp
      measurable_fst).prodMk (clock.measurable.comp measurable_snd))
  change (∫⁻ point : B × T, W (split point.1, clock point.2)
      ∂(originalVectorBlockMeasure hp ha selection d).prod (volume : Measure T)) =
    ∫⁻ outer, fiberIntegral outer
      ∂(freeVectorBlockMeasure data wellFormed selection d).prod (volume : Measure TF)
  calc
    _ = ∫⁻ block : B, ∫⁻ times : T, W (split block, clock times)
        ∂(volume : Measure T) ∂originalVectorBlockMeasure hp ha selection d :=
      lintegral_prod _ sourceMeasurable.aemeasurable
    _ = ∫⁻ block : B, H (split block)
        ∂originalVectorBlockMeasure hp ha selection d := by
      apply lintegral_congr
      intro block
      exact ((measurePreserving_generalCutOutputTimeMeasurableEquiv
        data wellFormed selection).lintegral_comp_emb clock.measurableEmbedding
          (fun times : TF × TX => W (split block, times))).trans
        (lintegral_prod _
          (hW.comp (measurable_const.prodMk measurable_id)).aemeasurable)
    _ = ∫⁻ free : BF, ∫⁻ fixed : BX, H (free, fixed)
        ∂fixedVectorBlockFiber data wellFormed selection d free
        ∂freeVectorBlockMeasure data wellFormed selection d :=
      lintegral_originalVectorBlock_actualSplit data wellFormed selection d hH
    _ = ∫⁻ free : BF, ∫⁻ freeTimes : TF, ∫⁻ fixed : BX, ∫⁻ fixedTimes : TX,
        Q ((free, freeTimes), (fixed, fixedTimes))
        ∂(volume : Measure TX)
        ∂fixedVectorBlockFiber data wellFormed selection d free
        ∂(volume : Measure TF) ∂freeVectorBlockMeasure data wellFormed selection d := by
      apply lintegral_congr
      intro free
      letI := sigmaFinite_fixedVectorBlockFiber data wellFormed selection d free
      have joint : Measurable (fun point : (BX × TF) × TX =>
          Q ((free, point.1.2), (point.1.1, point.2))) := by
        fun_prop
      exact lintegral_lintegral_swap joint.lintegral_prod_right'.aemeasurable
    _ = ∫⁻ free : BF, ∫⁻ freeTimes : TF, fiberIntegral (free, freeTimes)
        ∂(volume : Measure TF) ∂freeVectorBlockMeasure data wellFormed selection d := by
      apply lintegral_congr
      intro free
      apply lintegral_congr
      intro freeTimes
      have joint : Measurable (fun inner : BX × TX => Q ((free, freeTimes), inner)) :=
        hQ.comp measurable_prodMk_left
      exact (lintegral_prod _ joint.aemeasurable).symm
    _ = _ := (lintegral_prod _ hFiberIntegral.aemeasurable).symm

end

end Boltzmann.Molecule.ActualVectorClockGluing
