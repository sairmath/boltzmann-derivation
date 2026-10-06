module

public import Boltzmann.Molecule.ActualVectorClockGluing
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Signed actual vector-copy and clock gluing


Proposition 8.14, printed pp. 72--73: the existing actual vector-copy and
signed-clock Tonelli identity also transports a measurable real joint
test with original-source L1. The fixed vector fiber remains dependent
on the SAME free block. Its untouched volume is not normalized away.

The proof realizes that fiber by its proved deterministic class-copy
map and native untouched volume. Equality of the two actual joint
pushforwards follows from the existing ENN identity. Original L1 then
gives genuine product L1, almost-everywhere fiber L1, and signed Fubini.
No target L1 or measure identity is assumed. An original fixed tuple can
remain a parameter of the test; no assertion is made at every fixed
tuple when only a joint fixed-parameter L1 premise is available.

Empty carriers and signed clocks are retained. This is not a radial
limit, a mixed-fixed conditional law, or the full Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualVectorClockSignedGluing

open Classical MeasureTheory
open RawIncidence.OvSegment.OriginalVectorChart
open RawIncidence.OvSegment.OriginalVectorMeasure
open ActualCutStarVectorSplit ActualCutClassProduct
open ActualStarVectorMeasureGluing ActualVectorClockGluing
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

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance untouchedVolume_sigmaFinite : SigmaFinite (volume : Measure UX) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance freeTimeVolume_sigmaFinite : SigmaFinite (volume : Measure TF) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance fixedTimeVolume_sigmaFinite : SigmaFinite (volume : Measure TX) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private def clockSplit (point : B × T) : (BF × TF) × (BX × TX) :=
  (((actualVectorBlockSplit data wellFormed selection d point.1).1,
      (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).1),
    ((actualVectorBlockSplit data wellFormed selection d point.1).2,
      (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).2))

private theorem measurable_clockSplit :
    Measurable (clockSplit data wellFormed selection d) := by
  have hBlock : Measurable (fun point : B × T =>
      actualVectorBlockSplit data wellFormed selection d point.1) :=
    (measurable_actualVectorBlockSplit data wellFormed selection d).comp measurable_fst
  have hClock : Measurable (fun point : B × T =>
      generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2) :=
    (generalCutOutputTimeMeasurableEquiv data wellFormed selection).measurable.comp measurable_snd
  exact (hBlock.fst.prodMk hClock.fst).prodMk (hBlock.snd.prodMk hClock.snd)

private def fixedClockRealization (point : (BF × TF) × (UX × TX)) : BX × TX :=
  ((point.2.1, fixedCopiesFromFree data wellFormed selection d point.1.1.2), point.2.2)

private theorem measurable_fixedClockRealization :
    Measurable (fixedClockRealization data wellFormed selection d) := by
  exact ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_fixedCopiesFromFree data wellFormed selection d).comp
      (measurable_snd.comp (measurable_fst.comp measurable_fst)))).prodMk
        (measurable_snd.comp measurable_snd)

private theorem fixedFiberClock_eq_map (outer : BF × TF) :
    (fixedVectorBlockFiber data wellFormed selection d outer.1).prod
        (volume : Measure TX) =
      ((volume : Measure UX).prod (volume : Measure TX)).map
        (fun point => fixedClockRealization data wellFormed selection d (outer, point)) := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have hReader : Measurable (fun point : UX × TX =>
      fixedClockRealization data wellFormed selection d (outer, point)) :=
    (measurable_fixedClockRealization data wellFormed selection d).comp measurable_prodMk_left
  rw [lintegral_map hQ hReader]
  calc
    _ = ∫⁻ fixed : BX, ∫⁻ times : TX, Q (fixed, times)
        ∂(volume : Measure TX)
        ∂fixedVectorBlockFiber data wellFormed selection d outer.1 :=
      lintegral_prod _ hQ.aemeasurable
    _ = ∫⁻ untouched : UX, ∫⁻ times : TX,
        Q ((untouched, fixedCopiesFromFree data wellFormed selection d outer.1.2), times) :=
      lintegral_fixedVectorBlockFiber data wellFormed selection d outer.1
        hQ.lintegral_prod_right'
    _ = _ := (lintegral_prod _ (hQ.comp hReader).aemeasurable).symm

private theorem map_clockSplit_eq_realization :
    ((originalVectorBlockMeasure hp ha selection d).prod (volume : Measure T)).map
        (clockSplit data wellFormed selection d) =
      (((freeVectorBlockMeasure data wellFormed selection d).prod (volume : Measure TF)).prod
        ((volume : Measure UX).prod (volume : Measure TX))).map
          (fun point => (point.1, fixedClockRealization data wellFormed selection d point)) := by
  apply Measure.ext_of_lintegral _
  intro Q hQ
  have hReader : Measurable (fun point : (BF × TF) × (UX × TX) =>
      (point.1, fixedClockRealization data wellFormed selection d point)) :=
    measurable_fst.prodMk (measurable_fixedClockRealization data wellFormed selection d)
  rw [lintegral_map hQ (measurable_clockSplit data wellFormed selection d),
    lintegral_map hQ hReader]
  calc
    _ = ∫⁻ outer : BF × TF, ∫⁻ inner : BX × TX, Q (outer, inner)
        ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
          (volume : Measure TX)
        ∂(freeVectorBlockMeasure data wellFormed selection d).prod
          (volume : Measure TF) :=
      lintegral_originalVectorClock_actualSplit data wellFormed selection d hQ
    _ = ∫⁻ outer : BF × TF, ∫⁻ inner : UX × TX,
        Q (outer, fixedClockRealization data wellFormed selection d (outer, inner))
        ∂(volume : Measure UX).prod (volume : Measure TX)
        ∂(freeVectorBlockMeasure data wellFormed selection d).prod
          (volume : Measure TF) := by
      apply lintegral_congr
      intro outer
      rw [fixedFiberClock_eq_map]
      exact lintegral_map (hQ.comp measurable_prodMk_left)
        ((measurable_fixedClockRealization data wellFormed selection d).comp
          measurable_prodMk_left)
    _ = _ := (lintegral_prod _ (hQ.comp hReader).aemeasurable).symm

/-- Original-source L1 suffices for signed free-outer / dependent-fixed-inner
gluing, including the actual AE inner L1 and outer-integral L1 statements.
The jointly measurable test need not factorize. -/
theorem integral_originalVectorClock_actualSplit
    (W : (BF × TF) × (BX × TX) → ℝ) (hW : Measurable W)
    (hOriginal : Integrable (fun point : B × T =>
      W (((actualVectorBlockSplit data wellFormed selection d point.1).1,
            (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).1),
          ((actualVectorBlockSplit data wellFormed selection d point.1).2,
            (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).2)))
      ((originalVectorBlockMeasure hp ha selection d).prod (volume : Measure T))) :
    (∀ᵐ outer : BF × TF ∂(freeVectorBlockMeasure data wellFormed selection d).prod
        (volume : Measure TF), Integrable (fun inner : BX × TX => W (outer, inner))
          ((fixedVectorBlockFiber data wellFormed selection d outer.1).prod
            (volume : Measure TX))) ∧
    Integrable (fun outer : BF × TF => ∫ inner : BX × TX, W (outer, inner)
        ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
          (volume : Measure TX))
      ((freeVectorBlockMeasure data wellFormed selection d).prod (volume : Measure TF)) ∧
    (∫ point : B × T,
      W (((actualVectorBlockSplit data wellFormed selection d point.1).1,
            (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).1),
          ((actualVectorBlockSplit data wellFormed selection d point.1).2,
            (generalCutOutputTimeMeasurableEquiv data wellFormed selection point.2).2))
      ∂(originalVectorBlockMeasure hp ha selection d).prod (volume : Measure T)) =
      ∫ outer : BF × TF, ∫ inner : BX × TX, W (outer, inner)
        ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
          (volume : Measure TX)
        ∂(freeVectorBlockMeasure data wellFormed selection d).prod
          (volume : Measure TF) := by
  letI := sigmaFinite_freeVectorBlockMeasure data wellFormed selection d
  let source := (originalVectorBlockMeasure hp ha selection d).prod (volume : Measure T)
  let outerMeasure := (freeVectorBlockMeasure data wellFormed selection d).prod
    (volume : Measure TF)
  let innerMeasure := (volume : Measure UX).prod (volume : Measure TX)
  let reader : (BF × TF) × (UX × TX) → (BF × TF) × (BX × TX) :=
    fun point => (point.1, fixedClockRealization data wellFormed selection d point)
  have hReader : Measurable reader :=
    measurable_fst.prodMk (measurable_fixedClockRealization data wellFormed selection d)
  have hSplit := measurable_clockSplit data wellFormed selection d
  have mapped : Integrable W (source.map (clockSplit data wellFormed selection d)) :=
    (integrable_map_measure hW.aestronglyMeasurable hSplit.aemeasurable).mpr hOriginal
  rw [map_clockSplit_eq_realization] at mapped
  have hNative : Integrable (W ∘ reader) (outerMeasure.prod innerMeasure) :=
    (integrable_map_measure hW.aestronglyMeasurable hReader.aemeasurable).mp mapped
  have fiberIntegral (outer : BF × TF) :
      (∫ inner : BX × TX, W (outer, inner)
        ∂(fixedVectorBlockFiber data wellFormed selection d outer.1).prod
          (volume : Measure TX)) =
      ∫ inner : UX × TX, W (reader (outer, inner)) ∂innerMeasure := by
    rw [fixedFiberClock_eq_map]
    exact integral_map
      ((measurable_fixedClockRealization data wellFormed selection d).comp
        measurable_prodMk_left).aemeasurable
      (hW.comp measurable_prodMk_left).aestronglyMeasurable
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hNative.prod_right_ae] with outer hOuter
    rw [fixedFiberClock_eq_map]
    exact (integrable_map_measure
      (hW.comp measurable_prodMk_left).aestronglyMeasurable
      ((measurable_fixedClockRealization data wellFormed selection d).comp
        measurable_prodMk_left).aemeasurable).mpr hOuter
  · exact hNative.integral_prod_left.congr
      (Filter.Eventually.of_forall fun outer => (fiberIntegral outer).symm)
  · calc
      _ = ∫ pair, W pair ∂source.map (clockSplit data wellFormed selection d) :=
        (integral_map hSplit.aemeasurable hW.aestronglyMeasurable).symm
      _ = ∫ pair, W pair ∂(outerMeasure.prod innerMeasure).map reader := by
        rw [map_clockSplit_eq_realization]
      _ = ∫ point, W (reader point) ∂outerMeasure.prod innerMeasure :=
        integral_map hReader.aemeasurable hW.aestronglyMeasurable
      _ = ∫ outer, ∫ inner, W (reader (outer, inner))
          ∂innerMeasure ∂outerMeasure := integral_prod _ hNative
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with outer
        exact (fiberIntegral outer).symm

end

end Boltzmann.Molecule.ActualVectorClockSignedGluing
