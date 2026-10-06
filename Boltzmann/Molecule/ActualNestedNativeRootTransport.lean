module

public import Boltzmann.Molecule.ActualNestedRootSource
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Native joint transport of the actual nested original union source

The existing SAME-test ordered lower-integral identity is converted to
an equality of measures for the literal original block reader. The source
is independently native FF/FX root volume and native first-fixed untouched
volume; the target remains the existing original union residual-chain
measure. The original first-fixed copies read the WHOLE reconstructed
parent-free assignment, including roots belonging to empty-FF classes.

The map is lifted with ALL original fixed phases and signed atom clocks.
Original-source integrability then implies native-source integrability,
and signed integrals agree by the actual measure map. No injectivity,
profile regularity, new source law or original integrability proof is
assumed beyond the explicit Integrable test premise of those consumers.

This is the joint signed/L1 transport of the proved ordered root law, not
a second-fixed bond-space kernel, physical indicator theorem or closure of
the general operation sequence. Empty coordinate groups and d = 0 remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedNativeRootTransport

open Classical MeasureTheory
open ActualNestedUnionClassAllocation ActualUnionFirstSourceSplit
open ActualNestedRootSource ActualNestedRootOutputReadback
open ActualNestedUntouchedVolume ActualSecondUnionChainProduct
open MoleculeData.GeneralCutComponents
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)
  (child : Finset (MoleculeData.incidence (generalCutOutputData data wf first true)).Atom)
  (d : ℕ)

local notation "second" => originalChildSelection data wf first child
local notation "Blocks" => OriginalUnionStarSource.UnionPhaseBlocks
  wf.linePathWellFormed first second d
local notation "FF" => FFBlock data wf first child d
local notation "FX" => FXBlock data wf first child d
local notation "UX" => FixedUntouched data wf first child → PhasePoint d
local notation "Fixed" => Definition73FixedPhaseConfiguration d data.incidence
local notation "Times" => Definition73RealAtomTimes data.incidence

/-- Native FF and FX root blocks, followed by the original fixed-side
untouched variables. Copied bonds do not add native root coordinates. -/
abbrev NativeBlock := (FF × FX) × UX

private instance ffMeasureSpace : MeasureSpace FF :=
  Measure.prod.measureSpace
    (α := SecondFree data wf first child → PhasePoint d)
    (β := FreeRootClass data wf first child → PhasePoint d)

private instance fxMeasureSpace : MeasureSpace FX :=
  Measure.prod.measureSpace
    (α := SecondFixed data wf first child → PhasePoint d)
    (β := FixedRootClass data wf first child → PhasePoint d)

private instance nativeBlockMeasureSpace :
    MeasureSpace (NativeBlock data wf first child d) :=
  Measure.prod.measureSpace (α := FF × FX) (β := UX)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedPhaseVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Actual reassembly into the original union blocks, with copies taken
from the complete parent-free tuple rather than only its FF part. -/
def blockReader (input : NativeBlock data wf first child d) : Blocks :=
  let free := parentFreeBlock data wf first child d input.1.1 input.1.2
  blockJoin data wf first child d
    (free, (input.2, fixedCopies data wf first child d free.2))

theorem measurable_blockReader : Measurable (blockReader data wf first child d) := by
  have free : Measurable (fun input : NativeBlock data wf first child d =>
      parentFreeBlock data wf first child d input.1.1 input.1.2) :=
    (measurable_parentFreeBlock data wf first child d).comp measurable_fst
  exact (measurable_blockJoin data wf first child d).comp
    (free.prodMk (measurable_snd.prodMk
      ((measurable_fixedCopies data wf first child d).comp free.snd)))

/-- The complete original union lower integral, evaluated on the SAME
joint test and the literal independently native reader. -/
theorem lintegral_blockReader {Q : Blocks → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ input : NativeBlock data wf first child d, Q (blockReader data wf first child d input) =
      ∫⁻ original, Q original ∂OriginalUnionStarSource.blockMeasure
        wf.linePathWellFormed first second wf.parentAcyclic d := by
  have measurableTest := hQ.comp (measurable_blockReader data wf first child d)
  have original := lintegral_originalUnion_actualNestedRootBlocks data wf first child d
    (hQ.comp (measurable_blockJoin data wf first child d))
  simp only [Function.comp_apply, blockJoin_split] at original
  calc
    _ = ∫⁻ pair : FF × FX, ∫⁻ untouched : UX,
        Q (blockReader data wf first child d (pair, untouched)) :=
      lintegral_prod _ measurableTest.aemeasurable
    _ = ∫⁻ ff : FF, ∫⁻ fx : FX, ∫⁻ untouched : UX,
        Q (blockReader data wf first child d ((ff, fx), untouched)) :=
      lintegral_prod _ measurableTest.lintegral_prod_right'.aemeasurable
    _ = _ := by
      rw [original]
      apply lintegral_congr
      intro ff
      apply lintegral_congr
      intro fx
      symm
      rw [fixedBlockFiber, fixedCopyProduct_eq_dirac, Measure.prod_dirac]
      exact lintegral_map
        (hQ.comp ((measurable_blockJoin data wf first child d).comp measurable_prodMk_left))
        measurable_prodMk_right

/-- Native root coordinates push to the already defined original chain
measure. The equality is proved from the entire SAME-test lower law. -/
theorem measurePreserving_blockReader :
    MeasurePreserving (blockReader data wf first child d)
      (volume : Measure (NativeBlock data wf first child d))
      (OriginalUnionStarSource.blockMeasure
        wf.linePathWellFormed first second wf.parentAcyclic d) := by
  refine ⟨measurable_blockReader data wf first child d, ?_⟩
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [lintegral_map hQ (measurable_blockReader data wf first child d)]
  exact lintegral_blockReader data wf first child d hQ

/-- Original source blocks with ALL original fixed phases and real clocks. -/
abbrev OriginalInput := (Blocks × Fixed) × Times

/-- Fully native roots, ALL original fixed phases, and signed clocks. -/
abbrev NativeInput := (NativeBlock data wf first child d × Fixed) × Times

/-- The original product source is defined independently of its native map. -/
def originalInputMeasure : Measure (OriginalInput data wf first child d) :=
  ((OriginalUnionStarSource.blockMeasure
    wf.linePathWellFormed first second wf.parentAcyclic d).prod
      (volume : Measure Fixed)).prod (volume : Measure Times)

/-- Replace only the original block coordinates; preserve the exact original
fixed tuple and every signed clock, without fixing either to constants. -/
def sourceReader (input : NativeInput data wf first child d) :
    OriginalInput data wf first child d :=
  ((blockReader data wf first child d input.1.1, input.1.2), input.2)

theorem measurePreserving_sourceReader :
    MeasurePreserving (sourceReader data wf first child d)
      (volume : Measure (NativeInput data wf first child d))
      (originalInputMeasure data wf first child d) := by
  letI : SigmaFinite (volume : Measure Times) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  exact ((measurePreserving_blockReader data wf first child d).prod
    (MeasurePreserving.id (volume : Measure Fixed))).prod
      (MeasurePreserving.id (volume : Measure Times))

/-- The actual original all-edge/time reader, retaining original fixed labels
and clocks. It is the same state map used by the original profile consumer. -/
def stateReader (input : NativeInput data wf first child d) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence :=
  (OriginalUnionStarSource.allEdgeReader wf.linePathWellFormed first second d input.1.2
    (blockReader data wf first child d input.1.1), input.2)

theorem stateReader_eq_original (input : NativeInput data wf first child d) :
    stateReader data wf first child d input =
      (OriginalUnionStarSource.allEdgeReader wf.linePathWellFormed first second d
        (sourceReader data wf first child d input).1.2
        (sourceReader data wf first child d input).1.1,
        (sourceReader data wf first child d input).2) := rfl

/-- Original-source L1 transports to the actual native joint source. This
does not assert that a particular profile already satisfies the premise. -/
theorem integrable_sourceReader_comp
    {Q : OriginalInput data wf first child d → ℝ}
    (hQ : Integrable Q (originalInputMeasure data wf first child d)) :
    Integrable (Q ∘ sourceReader data wf first child d)
      (volume : Measure (NativeInput data wf first child d)) :=
  (measurePreserving_sourceReader data wf first child d).integrable_comp_of_integrable hQ

/-- Signed joint integrals agree with the original source. Only the actual
original Integrable test premise is needed, not an injective reader. -/
theorem integral_sourceReader
    {Q : OriginalInput data wf first child d → ℝ}
    (hQ : Integrable Q (originalInputMeasure data wf first child d)) :
    ∫ input : NativeInput data wf first child d, Q (sourceReader data wf first child d input) =
      ∫ input : OriginalInput data wf first child d, Q input
        ∂originalInputMeasure data wf first child d := by
  have preserving := measurePreserving_sourceReader data wf first child d
  have measurableTest : AEStronglyMeasurable Q
      (Measure.map (sourceReader data wf first child d)
        (volume : Measure (NativeInput data wf first child d))) := by
    rw [preserving.map_eq]
    exact hQ.aestronglyMeasurable
  have transported := integral_map preserving.measurable.aemeasurable measurableTest
  rw [preserving.map_eq] at transported
  exact transported.symm

end

end Boltzmann.Molecule.ActualNestedNativeRootTransport
