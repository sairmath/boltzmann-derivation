module

public import Boltzmann.Molecule.Definition814ActualCutClassProduct
public import Boltzmann.Molecule.Definition814UntouchedStarVolumeSplit

/-!
# Actual star-vector measure gluing with unchanged untouched volume

The free block carries native volume on its actual untouched original
stars and the genuine product of selected original-bond chains. At each
free assignment, the fixed block carries native volume on its OWN actual
untouched original stars and the genuine product of translated-copy
fibers. In particular this whole fixed fiber is NOT normalized to a
probability measure: only its classwise vector-copy part has unit mass.

The existing original vector block measure has exactly the resulting
free-outer / fixed-inner integral for the SAME arbitrary measurable joint
test. This follows from the independent class-product normalization,
the literal native-volume untouched split and Tonelli. No independence
of the test, finite-integral premise or measure compatibility hypothesis
is introduced. The exact existing output star readers and the original
fixed-end parameter reader are retained in source-facing corollaries.

All statements remain vector-only. No contact/radial/flux/time source
measure, singular-density replacement, printed lowest-C external-bottom
identification or complete Proposition 8.14 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualStarVectorMeasureGluing

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorChart OriginalVectorMeasure
open ActualCutStarVectorSplit ActualClassConditionalMeasure
open ActualCutClassProduct UntouchedStarVolumeSplit
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (selection : Finset data.incidence.Atom) (d : ℕ)

local notation "M" => data.incidence
local notation "hp" => wellFormed.linePathWellFormed
local notation "ha" => wellFormed.parentAcyclic
local notation "U" => OriginalUntouchedStar hp selection → PhasePoint d
local notation "UF" => UntouchedOnSide data wellFormed selection true → PhasePoint d
local notation "UX" => UntouchedOnSide data wellFormed selection false → PhasePoint d
local notation "CF" => FreeClassPhases data wellFormed selection d
local notation "CX" => FixedClassPhases data wellFormed selection d
local notation "BF" => VectorPhaseBlocksOnSide data wellFormed selection d true
local notation "BX" => VectorPhaseBlocksOnSide data wellFormed selection d false

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance untouchedSideVolume_sigmaFinite (side : Bool) :
    SigmaFinite (volume : Measure
      (UntouchedOnSide data wellFormed selection side → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Independently defined actual free block: unchanged native untouched
volume times the genuine actual free-chain product. -/
def freeVectorBlockMeasure : Measure BF :=
  (volume : Measure UF).prod (freeClassChainProduct data wellFormed selection d)

theorem sigmaFinite_freeVectorBlockMeasure :
    SigmaFinite (freeVectorBlockMeasure data wellFormed selection d) := by
  letI := sigmaFinite_freeClassChainProduct data wellFormed selection d
  unfold freeVectorBlockMeasure
  infer_instance

/-- Independently defined actual fixed fiber. Its untouched native volume
is retained, not replaced by unit mass or by an induced source marginal. -/
def fixedVectorBlockFiber (free : BF) : Measure BX :=
  (volume : Measure UX).prod (fixedClassCopyFiber data wellFormed selection d free.2)

theorem sigmaFinite_fixedVectorBlockFiber (free : BF) :
    SigmaFinite (fixedVectorBlockFiber data wellFormed selection d free) := by
  rw [fixedVectorBlockFiber, fixedClassCopyFiber_eq_dirac]
  infer_instance

/-- Exact product-coordinate split into the two actual output blocks. -/
def actualVectorBlockSplit (original : OriginalVectorPhaseBlocks hp selection d) : BF × BX :=
  (((untouchedPhaseSplit data wellFormed selection d original.1).1,
      (actualClassSplit data wellFormed selection d original.2).1),
    ((untouchedPhaseSplit data wellFormed selection d original.1).2,
      (actualClassSplit data wellFormed selection d original.2).2))

/-- This split is literally the existing restriction map on original
edge identities, not a second compatible-by-assumption convention. -/
theorem actualVectorBlockSplit_eq_restrict
    (original : OriginalVectorPhaseBlocks hp selection d) :
    actualVectorBlockSplit data wellFormed selection d original =
      (restrictOriginalVectorBlocks data wellFormed selection d true original,
        restrictOriginalVectorBlocks data wellFormed selection d false original) := by
  unfold actualVectorBlockSplit
  rw [untouchedPhaseSplit_apply]
  rfl

theorem measurable_actualVectorBlockSplit :
    Measurable (actualVectorBlockSplit data wellFormed selection d) := by
  have hu : Measurable (fun original : OriginalVectorPhaseBlocks hp selection d =>
      untouchedPhaseSplit data wellFormed selection d original.1) :=
    (untouchedPhaseSplit data wellFormed selection d).measurable.comp measurable_fst
  have hc : Measurable (fun original : OriginalVectorPhaseBlocks hp selection d =>
      actualClassSplit data wellFormed selection d original.2) :=
    (measurable_actualClassSplit data wellFormed selection d).comp measurable_snd
  exact (hu.fst.prodMk hc.fst).prodMk (hu.snd.prodMk hc.snd)

private theorem lintegral_classProduct_copy
    {Q : CF × CX → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ original, Q (actualClassSplit data wellFormed selection d original)
        ∂affectedOriginalVectorChainProduct hp ha selection d =
      ∫⁻ free, Q (free, fixedCopiesFromFree data wellFormed selection d free)
        ∂freeClassChainProduct data wellFormed selection d := by
  rw [lintegral_originalClassProduct_actualSplit data wellFormed selection d hQ]
  change (∫⁻ free, ∫⁻ fixed, Q (free, fixed)
    ∂fixedClassCopyFiber data wellFormed selection d free
    ∂freeClassChainProduct data wellFormed selection d) = _
  simp_rw [fixedClassCopyFiber_eq_dirac, lintegral_dirac]

/-- Direct evaluation of the actual fixed block keeps its native-volume
integration. Only the independently proved copy factor evaluates. -/
theorem lintegral_fixedVectorBlockFiber (free : BF)
    {Q : BX → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ fixed, Q fixed ∂fixedVectorBlockFiber data wellFormed selection d free =
      ∫⁻ untouched : UX,
        Q (untouched, fixedCopiesFromFree data wellFormed selection d free.2) := by
  rw [fixedVectorBlockFiber, fixedClassCopyFiber_eq_dirac, Measure.prod_dirac]
  exact lintegral_map hQ measurable_prodMk_right

private theorem lintegral_independentBlocks_copy
    {Q : BF × BX → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ free, ∫⁻ fixed, Q (free, fixed)
      ∂fixedVectorBlockFiber data wellFormed selection d free
      ∂freeVectorBlockMeasure data wellFormed selection d) =
      ∫⁻ untouchedFree : UF, ∫⁻ free : CF, ∫⁻ untouchedFixed : UX,
        Q ((untouchedFree, free),
          (untouchedFixed, fixedCopiesFromFree data wellFormed selection d free))
        ∂(volume : Measure UX)
        ∂freeClassChainProduct data wellFormed selection d
        ∂(volume : Measure UF) := by
  letI := sigmaFinite_freeClassChainProduct data wellFormed selection d
  have normalized : ∀ free : BF,
      (∫⁻ fixed, Q (free, fixed)
        ∂fixedVectorBlockFiber data wellFormed selection d free) =
      ∫⁻ untouched : UX,
        Q (free, (untouched, fixedCopiesFromFree data wellFormed selection d free.2)) := by
    intro free
    exact lintegral_fixedVectorBlockFiber data wellFormed selection d free
      (hQ.comp measurable_prodMk_left)
  simp_rw [normalized]
  have hm : Measurable (fun pair : BF × UX =>
      Q (pair.1, (pair.2,
        fixedCopiesFromFree data wellFormed selection d pair.1.2))) :=
    hQ.comp (measurable_fst.prodMk (measurable_snd.prodMk
      ((measurable_fixedCopiesFromFree data wellFormed selection d).comp
        (measurable_snd.comp measurable_fst))))
  rw [freeVectorBlockMeasure]
  exact lintegral_prod _ hm.lintegral_prod_right'.aemeasurable

/-- SAME jointly measurable test, actual free stars outer and actual fixed
stars inner. Both independent block measures retain all native untouched
volumes, even for empty carriers or zero-dimensional phase space. -/
theorem lintegral_originalVectorBlock_actualSplit
    {Q : BF × BX → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ original, Q (actualVectorBlockSplit data wellFormed selection d original)
        ∂originalVectorBlockMeasure hp ha selection d =
      ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
        ∂fixedVectorBlockFiber data wellFormed selection d free
        ∂freeVectorBlockMeasure data wellFormed selection d := by
  letI := sigmaFinite_freeClassChainProduct data wellFormed selection d
  letI : SigmaFinite (affectedOriginalVectorChainProduct hp ha selection d) := by
    unfold affectedOriginalVectorChainProduct
    infer_instance
  let H : (UF × UX) × CF → ℝ≥0∞ := fun pair =>
    Q ((pair.1.1, pair.2),
      (pair.1.2, fixedCopiesFromFree data wellFormed selection d pair.2))
  have hH : Measurable H :=
    hQ.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fixedCopiesFromFree data wellFormed selection d).comp measurable_snd)))
  calc
    _ = ∫⁻ untouched : U, ∫⁻ free : CF,
        H (untouchedPhaseSplit data wellFormed selection d untouched, free)
        ∂freeClassChainProduct data wellFormed selection d
        ∂(volume : Measure U) := by
      rw [originalVectorBlockMeasure]
      refine (lintegral_prod
        (fun original : OriginalVectorPhaseBlocks hp selection d =>
          Q (actualVectorBlockSplit data wellFormed selection d original))
        (hQ.comp (measurable_actualVectorBlockSplit data wellFormed selection d)).aemeasurable).trans ?_
      apply lintegral_congr
      intro untouched
      exact lintegral_classProduct_copy data wellFormed selection d
        (Q := fun pair : CF × CX => Q
          (((untouchedPhaseSplit data wellFormed selection d untouched).1, pair.1),
            ((untouchedPhaseSplit data wellFormed selection d untouched).2, pair.2)))
        (hQ.comp ((measurable_const.prodMk measurable_fst).prodMk
          (measurable_const.prodMk measurable_snd)))
    _ = ∫⁻ untouchedFree : UF, ∫⁻ untouchedFixed : UX, ∫⁻ free : CF,
        H ((untouchedFree, untouchedFixed), free)
        ∂freeClassChainProduct data wellFormed selection d
        ∂(volume : Measure UX) ∂(volume : Measure UF) :=
      lintegral_untouchedPhaseSplit data wellFormed selection d hH.lintegral_prod_right'
    _ = ∫⁻ untouchedFree : UF, ∫⁻ free : CF, ∫⁻ untouchedFixed : UX,
        H ((untouchedFree, untouchedFixed), free)
        ∂(volume : Measure UX)
        ∂freeClassChainProduct data wellFormed selection d ∂(volume : Measure UF) := by
      apply lintegral_congr
      intro untouchedFree
      exact lintegral_lintegral_swap
        (hH.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
    _ = _ := (lintegral_independentBlocks_copy data wellFormed selection d hQ).symm

/-- Exact measurable reassembly through the SAME original edge carriers.
This is used only to express source observables without changing them. -/
def actualVectorBlockJoin (pair : BF × BX) : OriginalVectorPhaseBlocks hp selection d :=
  ((untouchedPhaseSplit data wellFormed selection d).symm (pair.1.1, pair.2.1),
    fun edgeClass => (actualBondSplit data wellFormed selection d edgeClass).symm
      (pair.1.2 edgeClass, pair.2.2 edgeClass))

theorem measurable_actualVectorBlockJoin :
    Measurable (actualVectorBlockJoin data wellFormed selection d) := by
  apply Measurable.prodMk
  · exact (untouchedPhaseSplit data wellFormed selection d).symm.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  · apply measurable_pi_iff.mpr
    intro edgeClass
    exact (actualBondSplit data wellFormed selection d edgeClass).symm.measurable.comp
      (((measurable_pi_apply edgeClass).comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_pi_apply edgeClass).comp (measurable_snd.comp measurable_snd)))

theorem actualVectorBlockJoin_split (original : OriginalVectorPhaseBlocks hp selection d) :
    actualVectorBlockJoin data wellFormed selection d
        (actualVectorBlockSplit data wellFormed selection d original) = original := by
  apply Prod.ext
  · exact (untouchedPhaseSplit data wellFormed selection d).symm_apply_apply original.1
  · funext edgeClass
    change (actualBondSplit data wellFormed selection d edgeClass).symm
      ((actualClassSplit data wellFormed selection d original.2).1 edgeClass,
        (actualClassSplit data wellFormed selection d original.2).2 edgeClass) = original.2 edgeClass
    rw [actualClassSplit_class, MeasurableEquiv.symm_apply_apply]

/-- The same original all-edge observable and SAME supplied original fixed
phases survive the ordered disintegration; no original fixed end becomes
a new integrated parameter or is replaced by a new cut endpoint. -/
theorem lintegral_originalVectorOnly_actualBlocks
    (fixed : Definition73FixedPhaseConfiguration d M)
    {Q : Definition73AllEdgePhaseConfiguration d M → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ original, Q original ∂originalVectorOnlyMeasure hp ha selection d fixed =
      ∫⁻ free, ∫⁻ other, Q (originalVectorAllEdgeReader hp selection d fixed
        (actualVectorBlockJoin data wellFormed selection d (free, other)))
        ∂fixedVectorBlockFiber data wellFormed selection d free
        ∂freeVectorBlockMeasure data wellFormed selection d := by
  rw [originalVectorOnlyMeasure,
    lintegral_map hQ (measurable_originalVectorAllEdgeReader hp selection d fixed)]
  have joint := lintegral_originalVectorBlock_actualSplit data wellFormed selection d
    (hQ.comp ((measurable_originalVectorAllEdgeReader hp selection d fixed).comp
      (measurable_actualVectorBlockJoin data wellFormed selection d)))
  simpa only [Function.comp_apply, actualVectorBlockJoin_split] using joint

/-- Actual free/fixed STAR coordinates use the already established exact
output phase chart. Q remains joint and no source-dependent marginal is
introduced to obtain this ordered vector-only integration formula. -/
theorem lintegral_originalVectorBlock_actualOutputStars
    {Q : Definition73StarPhaseConfiguration d
        (generalCutOutputData data wellFormed selection true).incidence ×
      Definition73StarPhaseConfiguration d
        (generalCutOutputData data wellFormed selection false).incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ original, Q (generalCutOutputPhaseMeasurableEquiv data wellFormed selection d
        (originalVectorStarReader hp selection d original))
        ∂originalVectorBlockMeasure hp ha selection d =
      ∫⁻ free, ∫⁻ fixed, Q
        (vectorStarReader data wellFormed selection d true free,
          vectorStarReader data wellFormed selection d false fixed)
        ∂fixedVectorBlockFiber data wellFormed selection d free
        ∂freeVectorBlockMeasure data wellFormed selection d := by
  have hReaders : Measurable (fun pair : BF × BX =>
      (vectorStarReader data wellFormed selection d true pair.1,
        vectorStarReader data wellFormed selection d false pair.2)) :=
    ((vectorStarPhaseEquiv data wellFormed selection d true).measurable.comp measurable_fst).prodMk
      ((vectorStarPhaseEquiv data wellFormed selection d false).measurable.comp measurable_snd)
  have joint := lintegral_originalVectorBlock_actualSplit data wellFormed selection d
    (hQ.comp hReaders)
  simpa only [Function.comp_apply, actualVectorBlockSplit_eq_restrict,
    vectorStarReader_restrict_pair] using joint

end
end Boltzmann.Molecule.ActualStarVectorMeasureGluing
