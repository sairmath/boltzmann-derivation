module

public import Boltzmann.Molecule.ActualNestedRootOutputReadback

/-!
# The original union source in the actual ordered three-output root coordinates

The independent original selected chains are first normalized to their
proved one-root laws. Exact actual second-side root allocation and native
untouched partitions then place the FF block outside FX. The first-fixed
fiber is evaluated at the RECONSTRUCTED WHOLE parent-free tuple.

No right-hand source is defined from the left by pushforward: both root
blocks have native volume, and the innermost original-copy/native measure
is the independently constructed first-fixed fiber. This is a complete
ordered root-coordinate vector-source identity for one nested pair of
actual cuts, not yet equality with the full second-fixed bond-space kernel
or a statement about arbitrary operation sequences and physical Q_M.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedRootSource

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts
open ActualNestedUnionClassAllocation ActualUnionFirstSourceSplit
open ActualSecondUnionChainProduct ActualNestedUntouchedVolume
open ActualNestedRootOutputReadback
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputVolume
open ActualUnionFirstOutputReadback
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)
  (child : Finset (MoleculeData.incidence (generalCutOutputData data wf first true)).Atom)
  (d : ℕ)

local notation "UF" => FreeUntouched data wf first child → PhasePoint d
local notation "UX" => FixedUntouched data wf first child → PhasePoint d
local notation "UFF" => SecondFree data wf first child → PhasePoint d
local notation "UFX" => SecondFixed data wf first child → PhasePoint d
local notation "RF" => FreeRootClass data wf first child → PhasePoint d
local notation "RX" => FixedRootClass data wf first child → PhasePoint d
local notation "R" => OriginalClass data wf first child → PhasePoint d
local notation "BF" => FreeBlock data wf first child d
local notation "BX" => FixedBlock data wf first child d
local notation "FF" => FFBlock data wf first child d
local notation "FX" => FXBlock data wf first child d

/- Name the standard product instances explicitly, as in the existing
selected-time product charts. These are definitionally native volumes. -/
private instance ffMeasureSpace : MeasureSpace FF :=
  Measure.prod.measureSpace (α := UFF) (β := RF)

private instance fxMeasureSpace : MeasureSpace FX :=
  Measure.prod.measureSpace (α := UFX) (β := RX)

private instance rootCoordinatesMeasureSpace : MeasureSpace (UF × R) :=
  Measure.prod.measureSpace (α := UF) (β := R)

private instance untouchedPairMeasureSpace : MeasureSpace (UFF × UFX) :=
  Measure.prod.measureSpace (α := UFF) (β := UFX)

private instance rootPairMeasureSpace : MeasureSpace (RF × RX) :=
  Measure.prod.measureSpace (α := RF) (β := RX)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedPhaseVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private def nativeShuffle : (FF × FX) ≃ᵐ ((UFF × UFX) × (RF × RX)) :=
  (MeasurableEquiv.prodAssoc : (UFF × RF) × (UFX × RX) ≃ᵐ UFF × RF × (UFX × RX)).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl UFF)
      (MeasurableEquiv.prodAssoc.symm : RF × UFX × RX ≃ᵐ (RF × UFX) × RX)).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl UFF)
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl RX))).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl UFF)
      (MeasurableEquiv.prodAssoc : (UFX × RF) × RX ≃ᵐ UFX × RF × RX)).trans
      MeasurableEquiv.prodAssoc.symm)))

private theorem measurePreserving_nativeShuffle :
    MeasurePreserving (nativeShuffle data wf first child d)
      (volume : Measure (FF × FX)) (volume : Measure ((UFF × UFX) × (RF × RX))) := by
  have h1 := volume_preserving_prodAssoc (α₁ := UFF) (β₁ := RF) (γ₁ := UFX × RX)
  have h2 := (MeasurePreserving.id (volume : Measure UFF)).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (volume_preserving_prodAssoc (α₁ := RF) (β₁ := UFX) (γ₁ := RX)))
  have h3 := (MeasurePreserving.id (volume : Measure UFF)).prod
    ((Measure.measurePreserving_swap (μ := (volume : Measure RF))
      (ν := (volume : Measure UFX))).prod (MeasurePreserving.id (volume : Measure RX)))
  have h4 := (MeasurePreserving.id (volume : Measure UFF)).prod
    (volume_preserving_prodAssoc (α₁ := UFX) (β₁ := RF) (γ₁ := RX))
  have h5 := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (volume_preserving_prodAssoc (α₁ := UFF) (β₁ := UFX) (γ₁ := RF × RX))
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-- Exact native coordinates, with all untouched variables and one root
per original class, before reading the singular selected-chain source. -/
def nativeRootCoordinates : (FF × FX) ≃ᵐ (UF × R) :=
  (nativeShuffle data wf first child d).trans
    (MeasurableEquiv.prodCongr (childUntouchedSplit data wf first child d).symm
      (rootSplit data wf first child d).symm)

theorem measurePreserving_nativeRootCoordinates :
    MeasurePreserving (nativeRootCoordinates data wf first child d)
      (volume : Measure (FF × FX)) (volume : Measure (UF × R)) := by
  exact ((MeasurePreserving.symm (childUntouchedSplit data wf first child d)
      (measurePreserving_childUntouchedSplit data wf first child d)).prod
    (MeasurePreserving.symm (rootSplit data wf first child d)
      (measurePreserving_rootSplit data wf first child d))).comp
    (measurePreserving_nativeShuffle data wf first child d)

private def enhancedRootReader (pair : UF × R) : BF :=
  (pair.1, parentFreeFromRoots data wf first child d pair.2)

private theorem measurePreserving_enhancedRootReader :
    MeasurePreserving (enhancedRootReader data wf first child d)
      (volume : Measure (UF × R)) (freeBlockMeasure data wf first child d) := by
  have hroots : Measurable (parentFreeFromRoots data wf first child d) :=
    measurable_parentFreeFromRoots data wf first child d
  refine ⟨measurable_fst.prodMk (hroots.comp measurable_snd), ?_⟩
  rw [freeBlockMeasure, freeChainProduct_eq_root_map]
  have productMap := Measure.map_prod_map (volume : Measure UF) (volume : Measure R)
    (f := id) (g := parentFreeFromRoots data wf first child d) measurable_id hroots
  change Measure.map (Prod.map id (parentFreeFromRoots data wf first child d))
    ((volume : Measure UF).prod (volume : Measure R)) =
      (volume : Measure UF).prod
        (Measure.map (parentFreeFromRoots data wf first child d) (volume : Measure R))
  simpa only [Measure.map_id] using productMap.symm

/-- The enhanced parent-free source is genuinely the independent FF/FX
native-root integral with its literal reconstructed parent-free reader.
This equality is proved from the original selected-chain definitions. -/
theorem measurePreserving_parentFreeBlock :
    MeasurePreserving (fun pair : FF × FX => parentFreeBlock data wf first child d pair.1 pair.2)
      (volume : Measure (FF × FX)) (freeBlockMeasure data wf first child d) :=
  (measurePreserving_enhancedRootReader data wf first child d).comp
    (measurePreserving_nativeRootCoordinates data wf first child d)

theorem lintegral_enhancedFree_actualRootBlocks {Q : BF → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ free, Q free ∂freeBlockMeasure data wf first child d =
      ∫⁻ ff : FF, ∫⁻ fx : FX, Q (parentFreeBlock data wf first child d ff fx) := by
  have hm := (measurePreserving_parentFreeBlock data wf first child d).measurable
  exact ((measurePreserving_parentFreeBlock data wf first child d).lintegral_comp hQ).symm.trans
    (lintegral_prod _ (hQ.comp hm).aemeasurable)

private theorem fixedFiber_integral_native (free : BF) {Q : BX → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ fixed, Q fixed ∂fixedBlockFiber data wf first child d free =
      ∫⁻ untouched : UX, Q (untouched, fixedCopies data wf first child d free.2) := by
  rw [fixedBlockFiber, fixedCopyProduct_eq_dirac, Measure.prod_dirac]
  exact lintegral_map hQ measurable_prodMk_right

/-- Measurability of the actual entire fixed inner integral, including
its native untouched volume. No probability/Markov assertion is used. -/
theorem measurable_fixedFiber_lintegral {Q : BF × BX → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun free : BF =>
      ∫⁻ fixed, Q (free, fixed) ∂fixedBlockFiber data wf first child d free) := by
  have hm : Measurable (fun pair : BF × UX =>
      Q (pair.1, (pair.2, fixedCopies data wf first child d pair.1.2))) :=
    hQ.comp (measurable_fst.prodMk (measurable_snd.prodMk
      ((measurable_fixedCopies data wf first child d).comp (measurable_snd.comp measurable_fst))))
  have same (free : BF) := fixedFiber_integral_native data wf first child d free
    (Q := fun fixed => Q (free, fixed))
    (hQ.comp measurable_prodMk_left)
  simp_rw [same]
  exact hm.lintegral_prod_right'

/-- ORIGINAL whole union source, the SAME jointly measurable test, and
the correct FF outer / FX middle / first-fixed inner order. The final
fiber reads the reconstructed WHOLE parent-free tuple, never just FF. -/
theorem lintegral_originalUnion_actualNestedRootBlocks {Q : BF × BX → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ original, Q (blockSplit data wf first child d original)
      ∂OriginalUnionStarSource.blockMeasure wf.linePathWellFormed first
        (originalChildSelection data wf first child) wf.parentAcyclic d =
      ∫⁻ ff : FF, ∫⁻ fx : FX, ∫⁻ fixed,
        Q (parentFreeBlock data wf first child d ff fx, fixed)
        ∂fixedBlockFiber data wf first child d (parentFreeBlock data wf first child d ff fx) :=
  (lintegral_originalUnionBlock_firstSplit data wf first child d hQ).trans
    (lintegral_enhancedFree_actualRootBlocks data wf first child d
      (measurable_fixedFiber_lintegral data wf first child d hQ))

local notation "Parent" => generalCutOutputData data wf first true
local notation "ParentWF" => generalCutOutputData_wellFormed data wf first true
local notation "Out" side => MoleculeData.incidence (generalCutOutputData Parent ParentWF child side)
local notation "FirstX" => MoleculeData.incidence (generalCutOutputData data wf first false)
local notation "Blocks" => OriginalUnionStarSource.UnionPhaseBlocks wf.linePathWellFormed first
  (originalChildSelection data wf first child) d

/-- The literal existing first chart followed by its actual free-child
chart. This reader is defined before and independently of any measure law. -/
def nestedStarReader (original : Blocks) :
    Definition73StarPhaseConfiguration d (Out true) ×
      Definition73StarPhaseConfiguration d (Out false) ×
      Definition73StarPhaseConfiguration d FirstX :=
  let parent := generalCutOutputPhaseMeasurableEquiv data wf first d
    (OriginalUnionStarSource.starReader wf.linePathWellFormed first
      (originalChildSelection data wf first child) d original)
  let nested := generalCutOutputPhaseMeasurableEquiv Parent ParentWF child d parent.1
  (nested.1, nested.2, parent.2)

theorem measurable_nestedStarReader : Measurable (nestedStarReader data wf first child d) := by
  have parent : Measurable (fun original : Blocks =>
      generalCutOutputPhaseMeasurableEquiv data wf first d
        (OriginalUnionStarSource.starReader wf.linePathWellFormed first
          (originalChildSelection data wf first child) d original)) :=
    (generalCutOutputPhaseMeasurableEquiv data wf first d).measurable.comp
      (OriginalUnionStarSource.starPhaseEquiv wf.linePathWellFormed first
        (originalChildSelection data wf first child) d).measurable
  have nested := (generalCutOutputPhaseMeasurableEquiv Parent ParentWF child d).measurable.comp
    parent.fst
  exact nested.fst.prodMk (nested.snd.prodMk parent.snd)

theorem nestedStarReader_reassemble (ff : FF) (fx : FX) (fixed : BX) :
    nestedStarReader data wf first child d
      (blockJoin data wf first child d (parentFreeBlock data wf first child d ff fx, fixed)) =
      (ffStarReader data wf first child d ff, fxStarReader data wf first child d ff fx,
        fixedStarReader data wf first child d fixed) :=
  actualNestedOutputStar_triplet data wf first child d ff fx fixed

/-- The complete original union vector source paired with the SAME
arbitrary joint test on literal actual FF/FX/X star spaces. Native root
coordinates carry the outer/middle integration; the independently defined
first-fixed fiber retains its dependence on the whole reconstructed free
tuple. Neither a product test nor source/diagonal alignment is assumed. -/
theorem lintegral_originalUnion_actualNestedOutputStars
    {Q : Definition73StarPhaseConfiguration d (Out true) ×
      Definition73StarPhaseConfiguration d (Out false) ×
      Definition73StarPhaseConfiguration d FirstX → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ original, Q (nestedStarReader data wf first child d original)
      ∂OriginalUnionStarSource.blockMeasure wf.linePathWellFormed first
        (originalChildSelection data wf first child) wf.parentAcyclic d =
      ∫⁻ ff : FF, ∫⁻ fx : FX, ∫⁻ fixed,
        Q (ffStarReader data wf first child d ff, fxStarReader data wf first child d ff fx,
          fixedStarReader data wf first child d fixed)
        ∂fixedBlockFiber data wf first child d (parentFreeBlock data wf first child d ff fx) := by
  have source := lintegral_originalUnion_actualNestedRootBlocks data wf first child d
    (hQ.comp ((measurable_nestedStarReader data wf first child d).comp
      (measurable_blockJoin data wf first child d)))
  simpa only [Function.comp_apply, blockJoin_split, nestedStarReader_reassemble] using source

end

end Boltzmann.Molecule.ActualNestedRootSource
