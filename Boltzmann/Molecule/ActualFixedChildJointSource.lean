module

public import Boltzmann.Molecule.ActualFixedChildKernelRootTransport

/-!
# Actual fixed-child joint native source and original-profile L1 transport

The parent keeps its genuine freeBlockMeasure. Only new child roots and
untouched coordinates receive native volume. The complete SAME-test lower
law proves the map to the existing original union source. Tensoring with
ALL original fixed phases and signed clocks then transports source L1 and
signed integrals. No aggregate inverse, extra embedding or assumed source
law is required; the explicit Integrable premise is the existing original
profile consumer's output, not a replacement for that proof.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildJointSource

open Classical MeasureTheory
open MoleculeData.GeneralCutComponents
open ActualBothChildClassAllocation ActualBothChildClassFamily
open ActualTwoSidedUnionClassSource ActualTwoSidedUnionBlockSource
open ActualFixedChildUntouchedSplit ActualFixedChildOldCopySplit
open ActualNewChildFamilyCut ActualFixedChildKernels ActualFixedChildKernelRootTransport
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (childSelection : Finset (MoleculeData.incidence
    (generalCutOutputData data wf selection false)).Atom) (d : ℕ)

local notation "second" => originalChildSelection data wf selection false childSelection
local notation "BF" => FreeBlock data wf selection second d
local notation "RF" => FreeRoots data wf selection childSelection d
local notation "UX" => SecondFixed data wf selection childSelection → PhasePoint d
local notation "Blocks" => OriginalUnionStarSource.UnionPhaseBlocks
  wf.linePathWellFormed selection second d
local notation "Fixed" => Definition73FixedPhaseConfiguration d data.incidence
local notation "Times" => Definition73RealAtomTimes data.incidence

/-- Native child coordinates with the SAME genuine parent-free assignment. -/
abbrev NativeBlock := BF × (RF × UX)
local notation "NB" => NativeBlock data wf selection childSelection d

private instance freeRootMeasureSpace : MeasureSpace RF :=
  Measure.prod.measureSpace
    (α := SecondFree data wf selection childSelection → PhasePoint d)
    (β := ChildClassFamily data wf selection false childSelection → PhasePoint d)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance parentMeasure_sigmaFinite :
    SigmaFinite (freeBlockMeasure data wf selection second d) := by
  letI := sigmaFinite_freeChains data wf selection second d
  unfold freeBlockMeasure
  infer_instance

/-- Independently native child roots; parent chains are not replaced by volume. -/
def nativeBlockMeasure : Measure NB :=
  (freeBlockMeasure data wf selection second d).prod
    ((volume : Measure RF).prod (volume : Measure UX))

private instance nativeBlockMeasure_sigmaFinite :
    SigmaFinite (nativeBlockMeasure data wf selection childSelection d) := by
  unfold nativeBlockMeasure
  infer_instance

/-- Literal original source recovery using inherited old-copy anchors. -/
def blockReader (input : NB) : Blocks :=
  let free := fullFreeReader data wf selection childSelection d input.1 input.2.1
  sourceJoin data wf selection childSelection d input.1
    (free, fixedReader data wf selection childSelection d input.1 free input.2.2)

theorem measurable_blockReader : Measurable (blockReader data wf selection childSelection d) := by
  have free : Measurable (fun input : NB =>
      fullFreeReader data wf selection childSelection d input.1 input.2.1) :=
    (measurable_fullFreeReader data wf selection childSelection d).comp
      (measurable_fst.prodMk measurable_snd.fst)
  have oldCopies : Measurable (fixedCopies data wf selection childSelection d) :=
    measurable_pi_iff.mpr fun c => measurable_pi_iff.mpr fun _ =>
      (measurable_pi_apply (freeAnchor data wf selection second c)).comp (measurable_pi_apply c)
  have fixed : Measurable (fun input : NB => fixedReader data wf selection childSelection d
      input.1 (fullFreeReader data wf selection childSelection d input.1 input.2.1) input.2.2) :=
    measurable_snd.snd.prodMk ((oldCopies.comp measurable_fst.snd).prodMk
      ((measurable_copiesFromFree data wf selection false childSelection d).comp free.snd.snd))
  exact (measurable_sourceJoin data wf selection childSelection d).comp
    (measurable_fst.prodMk (free.prodMk fixed))

/-- One arbitrary original joint test, with parent / child-free / child-fixed order. -/
theorem lintegral_blockReader {Q : Blocks → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ input, Q (blockReader data wf selection childSelection d input)
      ∂nativeBlockMeasure data wf selection childSelection d) =
      ∫⁻ original, Q original ∂OriginalUnionStarSource.blockMeasure
        wf.linePathWellFormed selection second wf.parentAcyclic d := by
  have hm := hQ.comp (measurable_blockReader data wf selection childSelection d)
  calc
    _ = ∫⁻ parent, ∫⁻ child,
        Q (blockReader data wf selection childSelection d (parent, child))
        ∂((volume : Measure RF).prod (volume : Measure UX))
        ∂freeBlockMeasure data wf selection second d :=
      lintegral_prod _ hm.aemeasurable
    _ = ∫⁻ parent, ∫⁻ roots : RF, ∫⁻ untouched : UX,
        Q (blockReader data wf selection childSelection d (parent, (roots, untouched)))
        ∂(volume : Measure UX) ∂(volume : Measure RF)
        ∂freeBlockMeasure data wf selection second d := by
      apply lintegral_congr
      intro parent
      exact lintegral_prod _ (hm.comp measurable_prodMk_left).aemeasurable
    _ = _ := by
      rw [lintegral_originalUnion_actualFixedChild data wf selection childSelection d Q hQ]
      apply lintegral_congr
      intro parent
      exact (lintegral_childKernels_native data wf selection childSelection d parent
        (fun pair => Q (sourceJoin data wf selection childSelection d parent pair))).symm

/-- The native measure maps to the existing whole original union measure. -/
theorem measurePreserving_blockReader :
    MeasurePreserving (blockReader data wf selection childSelection d)
      (nativeBlockMeasure data wf selection childSelection d)
      (OriginalUnionStarSource.blockMeasure
        wf.linePathWellFormed selection second wf.parentAcyclic d) := by
  refine ⟨measurable_blockReader data wf selection childSelection d, ?_⟩
  apply Measure.ext_of_lintegral
  intro Q hQ
  exact (lintegral_map hQ (measurable_blockReader data wf selection childSelection d)).trans
    (lintegral_blockReader data wf selection childSelection d hQ)

abbrev OriginalInput := (Blocks × Fixed) × Times
abbrev NativeInput := (NB × Fixed) × Times

/-- Independent original source, including every fixed parameter and real clock. -/
def originalInputMeasure : Measure (OriginalInput data wf selection childSelection d) :=
  ((OriginalUnionStarSource.blockMeasure
    wf.linePathWellFormed selection second wf.parentAcyclic d).prod
      (volume : Measure Fixed)).prod (volume : Measure Times)

def nativeInputMeasure : Measure (NativeInput data wf selection childSelection d) :=
  ((nativeBlockMeasure data wf selection childSelection d).prod
    (volume : Measure Fixed)).prod (volume : Measure Times)

/-- Replace only block coordinates: the original fixed tuple and clocks are unchanged. -/
def sourceReader (input : NativeInput data wf selection childSelection d) :
    OriginalInput data wf selection childSelection d :=
  ((blockReader data wf selection childSelection d input.1.1, input.1.2), input.2)

theorem measurePreserving_sourceReader :
    MeasurePreserving (sourceReader data wf selection childSelection d)
      (nativeInputMeasure data wf selection childSelection d)
      (originalInputMeasure data wf selection childSelection d) := by
  letI : SigmaFinite (volume : Measure Times) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  exact ((measurePreserving_blockReader data wf selection childSelection d).prod
    (MeasurePreserving.id (volume : Measure Fixed))).prod
      (MeasurePreserving.id (volume : Measure Times))

/-- The literal original all-edge state used by the existing profile consumer. -/
def stateReader (input : NativeInput data wf selection childSelection d) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence :=
  (OriginalUnionStarSource.allEdgeReader wf.linePathWellFormed selection second d input.1.2
    (blockReader data wf selection childSelection d input.1.1), input.2)

theorem stateReader_eq_original (input : NativeInput data wf selection childSelection d) :
    stateReader data wf selection childSelection d input =
      (OriginalUnionStarSource.allEdgeReader wf.linePathWellFormed selection second d
        (sourceReader data wf selection childSelection d input).1.2
        (sourceReader data wf selection childSelection d input).1.1,
        (sourceReader data wf selection childSelection d input).2) := rfl

/-- Reuse actual original-source L1; no aggregate inverse or embedding is needed. -/
theorem integrable_sourceReader_comp {Q : OriginalInput data wf selection childSelection d → ℝ}
    (hQ : Integrable Q (originalInputMeasure data wf selection childSelection d)) :
    Integrable (Q ∘ sourceReader data wf selection childSelection d)
      (nativeInputMeasure data wf selection childSelection d) :=
  (measurePreserving_sourceReader data wf selection childSelection d).integrable_comp_of_integrable hQ

/-- Signed source transport with exactly the original Integrable premise,
which the actual positive-scale joint profile theorem already produces. -/
theorem integral_sourceReader {Q : OriginalInput data wf selection childSelection d → ℝ}
    (hQ : Integrable Q (originalInputMeasure data wf selection childSelection d)) :
    (∫ input, Q (sourceReader data wf selection childSelection d input)
      ∂nativeInputMeasure data wf selection childSelection d) =
      ∫ input, Q input ∂originalInputMeasure data wf selection childSelection d := by
  have preserving := measurePreserving_sourceReader data wf selection childSelection d
  have hm : AEStronglyMeasurable Q ((nativeInputMeasure data wf selection childSelection d).map
      (sourceReader data wf selection childSelection d)) := by
    rw [preserving.map_eq]
    exact hQ.aestronglyMeasurable
  have transported := integral_map preserving.measurable.aemeasurable hm
  rw [preserving.map_eq] at transported
  exact transported.symm

end

end Boltzmann.Molecule.ActualFixedChildJointSource
