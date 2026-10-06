module

public import Boltzmann.Molecule.ActualFullKernelSignedTransport
public import Boltzmann.Molecule.ActualNestedNativeRootTransport
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Full ordered FF/FX/first-fixed pairing on the original joint source

The first-fixed native reader keeps all untouched coordinates and the actual
copies of the WHOLE parent-free assignment. Its independently defined target
is the existing first-fixed fiber. Together with the actual full FF/FX root
normalizations this gives the literal ordered pairing: signed clocks, ALL
original fixed phases, FF, FX, then the first-fixed fiber.

An original-source Integrable test supplies native joint L1 through the
already proved source map. Fubini then proves signed equality and Tonelli
proves finite ordered absolute pairing. No separately fixed-bottom L1, Borel
profile, source identity, Markov property or new joint kernel measure is
assumed. Empty coordinate groups and d = 0 are retained. Particular profile
applications must discharge the explicit original Integrable test premise.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullKernelJointPairing

open Classical MeasureTheory
open ActualNestedFullKernelSource ActualUnionFirstSourceSplit
open ActualNestedNativeRootTransport ActualNestedRootOutputReadback
open ActualNestedUntouchedVolume ActualSecondUnionChainProduct
open MoleculeData.GeneralCutComponents
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)
  (child : Finset (MoleculeData.incidence (generalCutOutputData data wf first true)).Atom)
  (d : ℕ)

local notation "NFF" => FFBlock data wf first child d
local notation "NFX" => FXBlock data wf first child d
local notation "FF" => FullFreeBlock data wf first child d
local notation "FX" => FullFixedBlock data wf first child d
local notation "BF" => FreeBlock data wf first child d
local notation "BX" => FixedBlock data wf first child d
local notation "UX" => FixedUntouched data wf first child → PhasePoint d
local notation "Fixed" => Definition73FixedPhaseConfiguration d data.incidence
local notation "Times" => Definition73RealAtomTimes data.incidence
local notation "NB" => NativeBlock data wf first child d
local notation "NI" => NativeInput data wf first child d
local notation "OI" => OriginalInput data wf first child d

private instance freeRootMeasureSpace : MeasureSpace NFF :=
  Measure.prod.measureSpace
    (α := SecondFree data wf first child → PhasePoint d)
    (β := FreeRootClass data wf first child → PhasePoint d)

private instance fixedRootMeasureSpace : MeasureSpace NFX :=
  Measure.prod.measureSpace
    (α := SecondFixed data wf first child → PhasePoint d)
    (β := FixedRootClass data wf first child → PhasePoint d)

private instance nativeBlockMeasureSpace : MeasureSpace NB :=
  Measure.prod.measureSpace (α := NFF × NFX) (β := UX)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedPhaseVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance timeVolume_sigmaFinite : SigmaFinite (volume : Measure Times) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Actual first-fixed copies, depending on the entire parent-free tuple. -/
def firstFixedReader (parent : BF) (untouched : UX) : BX :=
  (untouched, fixedCopies data wf first child d parent.2)

theorem measurableEmbedding_firstFixedReader (parent : BF) :
    MeasurableEmbedding (firstFixedReader data wf first child d parent) :=
  measurableEmbedding_prod_mk_right (fixedCopies data wf first child d parent.2)

/-- The target fiber is the pre-existing independently specified native
untouched volume times the actual residual-copy product. -/
theorem measurePreserving_firstFixedReader (parent : BF) :
    MeasurePreserving (firstFixedReader data wf first child d parent)
      (volume : Measure UX) (fixedBlockFiber data wf first child d parent) := by
  refine ⟨(measurableEmbedding_firstFixedReader data wf first child d parent).measurable, ?_⟩
  rw [fixedBlockFiber, fixedCopyProduct_eq_dirac, Measure.prod_dirac]
  rfl

/-- Literal original union blocks, ALL original fixed phases, and clocks. -/
def fullSourceReader (free : FF) (middle : FX) (fixed : BX)
    (allFixed : Fixed) (clocks : Times) : OI :=
  ((blockJoin data wf first child d
    (fullParentBlock data wf first child d free middle, fixed), allFixed), clocks)

theorem fullSourceReader_roots (free : NFF) (middle : NFX) (untouched : UX)
    (allFixed : Fixed) (clocks : Times) :
    fullSourceReader data wf first child d
      (fullFreeReader data wf first child d free)
      (fullFixedReader data wf first child d (fullFreeReader data wf first child d free) middle)
      (firstFixedReader data wf first child d
        (fullParentBlock data wf first child d (fullFreeReader data wf first child d free)
          (fullFixedReader data wf first child d (fullFreeReader data wf first child d free) middle))
        untouched) allFixed clocks =
      sourceReader data wf first child d ((((free, middle), untouched), allFixed), clocks) := by
  simp only [fullSourceReader, firstFixedReader, sourceReader, blockReader, fullParentBlock_roots]

/-- The exact ordered signed pairing: clocks, original fixed parameters,
full FF source, full FX kernel, then the original first-fixed fiber. -/
def orderedIntegral (Q : OI → ℝ) : ℝ :=
  ∫ clocks : Times, ∫ allFixed : Fixed,
    ∫ free : FF, ∫ middle : FX, ∫ fixed : BX,
      Q (fullSourceReader data wf first child d free middle fixed allFixed clocks)
        ∂fixedBlockFiber data wf first child d (fullParentBlock data wf first child d free middle)
        ∂fullFixedKernel data wf first child d free ∂fullFreeMeasure data wf first child d

/-- Absolute lower pairing in precisely the same order and independent laws. -/
def orderedAbsoluteIntegral (Q : OI → ℝ) : ℝ≥0∞ :=
  ∫⁻ clocks : Times, ∫⁻ allFixed : Fixed,
    ∫⁻ free : FF, ∫⁻ middle : FX, ∫⁻ fixed : BX,
      ‖Q (fullSourceReader data wf first child d free middle fixed allFixed clocks)‖ₑ
        ∂fixedBlockFiber data wf first child d (fullParentBlock data wf first child d free middle)
        ∂fullFixedKernel data wf first child d free ∂fullFreeMeasure data wf first child d

private theorem integral_native_ordered (F : NI → ℝ) (hF : Integrable F volume) :
    (∫ input : NI, F input) =
      ∫ clocks : Times, ∫ allFixed : Fixed,
        ∫ free : NFF, ∫ middle : NFX, ∫ untouched : UX,
          F ((((free, middle), untouched), allFixed), clocks) := by
  calc
    _ = ∫ clocks : Times, ∫ blockFixed : NB × Fixed, F (blockFixed, clocks) :=
      integral_prod_symm _ hF
    _ = ∫ clocks : Times, ∫ allFixed : Fixed, ∫ block : NB,
        F ((block, allFixed), clocks) := by
      apply integral_congr_ae
      filter_upwards [hF.prod_left_ae] with clocks hClocks
      exact integral_prod_symm _ hClocks
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hF.prod_left_ae] with clocks hClocks
      apply integral_congr_ae
      filter_upwards [hClocks.prod_left_ae] with allFixed hBlock
      calc
        _ = ∫ pair : NFF × NFX, ∫ untouched : UX,
            F (((pair, untouched), allFixed), clocks) := integral_prod _ hBlock
        _ = _ := integral_prod _ hBlock.integral_prod_left

private theorem lintegral_native_enorm_ordered (F : NI → ℝ) (hF : Integrable F volume) :
    (∫⁻ input : NI, ‖F input‖ₑ) =
      ∫⁻ clocks : Times, ∫⁻ allFixed : Fixed,
        ∫⁻ free : NFF, ∫⁻ middle : NFX, ∫⁻ untouched : UX,
          ‖F ((((free, middle), untouched), allFixed), clocks)‖ₑ := by
  calc
    _ = ∫⁻ clocks : Times, ∫⁻ blockFixed : NB × Fixed, ‖F (blockFixed, clocks)‖ₑ :=
      lintegral_prod_symm _ hF.aestronglyMeasurable.enorm
    _ = ∫⁻ clocks : Times, ∫⁻ allFixed : Fixed, ∫⁻ block : NB,
        ‖F ((block, allFixed), clocks)‖ₑ := by
      apply lintegral_congr_ae
      filter_upwards [hF.prod_left_ae] with clocks hClocks
      exact lintegral_prod_symm _ hClocks.aestronglyMeasurable.enorm
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hF.prod_left_ae] with clocks hClocks
      apply lintegral_congr_ae
      filter_upwards [hClocks.prod_left_ae] with allFixed hBlock
      calc
        _ = ∫⁻ pair : NFF × NFX, ∫⁻ untouched : UX,
            ‖F (((pair, untouched), allFixed), clocks)‖ₑ :=
          lintegral_prod _ hBlock.aestronglyMeasurable.enorm
        _ = _ := lintegral_prod _
          hBlock.aestronglyMeasurable.enorm.lintegral_prod_right'

private theorem orderedIntegral_eq_nativeOrdered (Q : OI → ℝ) :
    orderedIntegral data wf first child d Q =
      ∫ clocks : Times, ∫ allFixed : Fixed,
        ∫ free : NFF, ∫ middle : NFX, ∫ untouched : UX,
          Q (sourceReader data wf first child d
            ((((free, middle), untouched), allFixed), clocks)) := by
  unfold orderedIntegral
  apply integral_congr_ae
  filter_upwards [] with clocks
  apply integral_congr_ae
  filter_upwards [] with allFixed
  calc
    _ = ∫ free : NFF, ∫ middle : NFX, ∫ fixed : BX,
        Q (fullSourceReader data wf first child d
          (fullFreeReader data wf first child d free)
          (fullFixedReader data wf first child d (fullFreeReader data wf first child d free) middle)
          fixed allFixed clocks)
          ∂fixedBlockFiber data wf first child d
            (fullParentBlock data wf first child d (fullFreeReader data wf first child d free)
              (fullFixedReader data wf first child d
                (fullFreeReader data wf first child d free) middle)) :=
      ActualFullKernelSignedTransport.integral_fullKernels_native data wf first child d
        (fun pair => ∫ fixed : BX,
          Q (fullSourceReader data wf first child d pair.1 pair.2 fixed allFixed clocks)
            ∂fixedBlockFiber data wf first child d
              (fullParentBlock data wf first child d pair.1 pair.2))
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with free
      apply integral_congr_ae
      filter_upwards [] with middle
      let parent := fullParentBlock data wf first child d (fullFreeReader data wf first child d free)
        (fullFixedReader data wf first child d (fullFreeReader data wf first child d free) middle)
      have transported := (measurePreserving_firstFixedReader data wf first child d parent).integral_comp
        (measurableEmbedding_firstFixedReader data wf first child d parent)
        (fun fixed => Q (fullSourceReader data wf first child d
          (fullFreeReader data wf first child d free)
          (fullFixedReader data wf first child d (fullFreeReader data wf first child d free) middle)
          fixed allFixed clocks))
      calc
        _ = ∫ untouched : UX, Q (fullSourceReader data wf first child d
            (fullFreeReader data wf first child d free)
            (fullFixedReader data wf first child d (fullFreeReader data wf first child d free) middle)
            (firstFixedReader data wf first child d parent untouched) allFixed clocks) :=
          transported.symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with untouched
          rw [fullSourceReader_roots]

private theorem orderedAbsoluteIntegral_eq_nativeOrdered (Q : OI → ℝ) :
    orderedAbsoluteIntegral data wf first child d Q =
      ∫⁻ clocks : Times, ∫⁻ allFixed : Fixed,
        ∫⁻ free : NFF, ∫⁻ middle : NFX, ∫⁻ untouched : UX,
          ‖Q (sourceReader data wf first child d
            ((((free, middle), untouched), allFixed), clocks))‖ₑ := by
  unfold orderedAbsoluteIntegral
  apply lintegral_congr
  intro clocks
  apply lintegral_congr
  intro allFixed
  calc
    _ = ∫⁻ free : NFF, ∫⁻ middle : NFX, ∫⁻ fixed : BX,
        ‖Q (fullSourceReader data wf first child d
          (fullFreeReader data wf first child d free)
          (fullFixedReader data wf first child d (fullFreeReader data wf first child d free) middle)
          fixed allFixed clocks)‖ₑ
          ∂fixedBlockFiber data wf first child d
            (fullParentBlock data wf first child d (fullFreeReader data wf first child d free)
              (fullFixedReader data wf first child d
                (fullFreeReader data wf first child d free) middle)) :=
      ActualFullKernelSignedTransport.lintegral_fullKernels_native data wf first child d
        (fun pair => ∫⁻ fixed : BX,
          ‖Q (fullSourceReader data wf first child d pair.1 pair.2 fixed allFixed clocks)‖ₑ
            ∂fixedBlockFiber data wf first child d
              (fullParentBlock data wf first child d pair.1 pair.2))
    _ = _ := by
      apply lintegral_congr
      intro free
      apply lintegral_congr
      intro middle
      let parent := fullParentBlock data wf first child d (fullFreeReader data wf first child d free)
        (fullFixedReader data wf first child d (fullFreeReader data wf first child d free) middle)
      have transported :=
        (measurePreserving_firstFixedReader data wf first child d parent).lintegral_comp_emb
          (measurableEmbedding_firstFixedReader data wf first child d parent)
          (fun fixed => ‖Q (fullSourceReader data wf first child d
            (fullFreeReader data wf first child d free)
            (fullFixedReader data wf first child d (fullFreeReader data wf first child d free) middle)
            fixed allFixed clocks)‖ₑ)
      calc
        _ = ∫⁻ untouched : UX, ‖Q (fullSourceReader data wf first child d
            (fullFreeReader data wf first child d free)
            (fullFixedReader data wf first child d (fullFreeReader data wf first child d free) middle)
            (firstFixedReader data wf first child d parent untouched) allFixed clocks)‖ₑ :=
          transported.symm
        _ = _ := by
          apply lintegral_congr
          intro untouched
          rw [fullSourceReader_roots]

/-- Original joint L1 proves equality between the literal full ordered
pairing and the existing native JOINT integral. -/
theorem orderedIntegral_eq_native {Q : OI → ℝ}
    (hQ : Integrable Q (originalInputMeasure data wf first child d)) :
    orderedIntegral data wf first child d Q =
      ∫ input : NI, Q (sourceReader data wf first child d input) := by
  have nativeL1 := integrable_sourceReader_comp data wf first child d hQ
  exact (orderedIntegral_eq_nativeOrdered data wf first child d Q).trans
    (integral_native_ordered data wf first child d
      (Q ∘ sourceReader data wf first child d) nativeL1).symm

/-- Finite absolute pairing, from actual original joint L1 rather than an
extra independently assumed kernel/profile regularity premise. -/
theorem orderedAbsoluteIntegral_lt_top {Q : OI → ℝ}
    (hQ : Integrable Q (originalInputMeasure data wf first child d)) :
    orderedAbsoluteIntegral data wf first child d Q < ∞ := by
  have nativeL1 := integrable_sourceReader_comp data wf first child d hQ
  have agreement := (orderedAbsoluteIntegral_eq_nativeOrdered data wf first child d Q).trans
    (lintegral_native_enorm_ordered data wf first child d
      (Q ∘ sourceReader data wf first child d) nativeL1).symm
  rw [agreement]
  exact nativeL1.hasFiniteIntegral

/-- One exact joint test supplies signed equality and finite ordered
absolute pairing; a profile consumer must prove its original L1 premise. -/
theorem orderedPairing_eq_native_and_finite {Q : OI → ℝ}
    (hQ : Integrable Q (originalInputMeasure data wf first child d)) :
    (orderedIntegral data wf first child d Q =
      ∫ input : NI, Q (sourceReader data wf first child d input)) ∧
      orderedAbsoluteIntegral data wf first child d Q < ∞ :=
  ⟨orderedIntegral_eq_native data wf first child d hQ,
    orderedAbsoluteIntegral_lt_top data wf first child d hQ⟩

end

end Boltzmann.Molecule.ActualFullKernelJointPairing
