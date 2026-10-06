module

public import Boltzmann.Molecule.ActualNestedFullBondKernel

/-!
# The same original source paired with independent full FF/FX kernels

Proposition 8.14, (8.5)--(8.6), printed pp.72--74.
The full selected-chain and fixed copy/retained-chain measures are defined
independently in the preceding module. Native untouched coordinates are
kept alongside them. Their proved root normalizations identify the complete
ordered pairing with the already proved original union source for the SAME
arbitrary joint measurable test. The innermost first-fixed fiber reads the
WHOLE reconstructed parent-free bond assignment, including empty-FF roots.

No source equality, diagonal support, Markov condition or normalization is
a caller premise. This is a vector-source identity, not yet the physical
operator application or domination for arbitrary legal operation sequences.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedFullKernelSource

open Classical MeasureTheory
open ActualNestedFullBondKernel ActualUnionFirstSourceSplit
open ActualSecondUnionChainProduct ActualNestedUntouchedVolume
open ActualNestedRootSource ActualNestedRootOutputReadback
open MoleculeData.GeneralCutComponents
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)
  (child : Finset (MoleculeData.incidence (generalCutOutputData data wf first true)).Atom)
  (d : ℕ)

local notation "UFF" => SecondFree data wf first child → PhasePoint d
local notation "UFX" => SecondFixed data wf first child → PhasePoint d
local notation "RF" => FreeRootClass data wf first child → PhasePoint d
local notation "RX" => FixedRootClass data wf first child → PhasePoint d
local notation "NFF" => FFBlock data wf first child d
local notation "NFX" => FXBlock data wf first child d
local notation "BF" => FreeBlock data wf first child d
local notation "BX" => FixedBlock data wf first child d

/-- Full actual FF selected bonds and untouched native FF coordinates. -/
abbrev FullFreeBlock := UFF × FullFFPhases data wf first child d

/-- Full actual FX bonds A minus B and untouched native FX coordinates. -/
abbrev FullFixedBlock := UFX × FullFXPhases data wf first child d

local notation "FF" => FullFreeBlock data wf first child d
local notation "FX" => FullFixedBlock data wf first child d

private instance freeRootMeasureSpace : MeasureSpace NFF :=
  Measure.prod.measureSpace (α := UFF) (β := RF)

private instance fixedRootMeasureSpace : MeasureSpace NFX :=
  Measure.prod.measureSpace (α := UFX) (β := RX)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedPhaseVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Independently constructed full FF chain family, with native untouched volume. -/
def fullFreeMeasure : Measure FF :=
  (volume : Measure UFF).prod (fullFFChain data wf first child d)

/-- Full FX copy/retained-chain kernel, preserving its entire FF argument. -/
def fullFixedKernel (free : FF) : Measure FX :=
  (volume : Measure UFX).prod (fullFXFiber data wf first child d free.2)

def fullFreeReader (roots : NFF) : FF :=
  (roots.1, constantFF data wf first child d roots.2)

theorem measurable_fullFreeReader : Measurable (fullFreeReader data wf first child d) :=
  measurable_fst.prodMk ((measurable_constantFF data wf first child d).comp measurable_snd)

def fullFixedReader (free : FF) (roots : NFX) : FX :=
  (roots.1, mixedFXAssignment data wf first child d free.2 roots.2)

theorem measurable_fullFixedReader :
    Measurable (fun pair : FF × NFX => fullFixedReader data wf first child d pair.1 pair.2) := by
  have arguments : Measurable (fun pair : FF × NFX => (pair.1.2, pair.2.2)) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have bonds : Measurable (fun pair : FF × NFX =>
      mixedFXAssignment data wf first child d pair.1.2 pair.2.2) := by
    simpa only [Function.comp_def] using
      (measurable_mixedFXAssignment data wf first child d).comp arguments
  have untouched : Measurable (fun pair : FF × NFX => pair.2.1) :=
    measurable_fst.comp measurable_snd
  unfold fullFixedReader
  exact untouched.prodMk bonds

theorem measurePreserving_fullFreeReader :
    MeasurePreserving (fullFreeReader data wf first child d)
      (volume : Measure NFF) (fullFreeMeasure data wf first child d) := by
  have chain : MeasurePreserving (constantFF data wf first child d)
      (volume : Measure RF) (fullFFChain data wf first child d) :=
    ⟨measurable_constantFF data wf first child d,
      (fullFFChain_eq_root_map data wf first child d).symm⟩
  exact (MeasurePreserving.id (volume : Measure UFF)).prod chain

theorem measurePreserving_fullFixedReader (free : FF) :
    MeasurePreserving (fullFixedReader data wf first child d free)
      (volume : Measure NFX) (fullFixedKernel data wf first child d free) := by
  have arguments : Measurable (fun roots : RX => (free.2, roots)) :=
    measurable_const.prodMk measurable_id
  have mixed : Measurable (mixedFXAssignment data wf first child d free.2) := by
    simpa only [Function.comp_def] using
      (measurable_mixedFXAssignment data wf first child d).comp arguments
  have chain : MeasurePreserving (mixedFXAssignment data wf first child d free.2)
      (volume : Measure RX) (fullFXFiber data wf first child d free.2) :=
    ⟨mixed, (fullFXFiber_eq_root_map data wf first child d free.2).symm⟩
  change MeasurePreserving (Prod.map id (mixedFXAssignment data wf first child d free.2))
    ((volume : Measure UFX).prod (volume : Measure RX))
    ((volume : Measure UFX).prod (fullFXFiber data wf first child d free.2))
  exact (MeasurePreserving.id (volume : Measure UFX)).prod chain

/-- All parent-free bond coordinates are retained, not replaced by an anchor
before the independent kernels have been integrated. -/
def fullParentBlock (free : FF) (fixed : FX) : BF :=
  ((childUntouchedSplit data wf first child d).symm (free.1, fixed.1),
    fullParentJoin data wf first child d free.2 fixed.2)

theorem measurable_fullParentBlock :
    Measurable (fun pair : FF × FX => fullParentBlock data wf first child d pair.1 pair.2) := by
  have untouchedArguments : Measurable (fun pair : FF × FX => (pair.1.1, pair.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have untouched : Measurable (fun pair : FF × FX =>
      (childUntouchedSplit data wf first child d).symm (pair.1.1, pair.2.1)) :=
    (childUntouchedSplit data wf first child d).symm.measurable.comp untouchedArguments
  have bondArguments : Measurable (fun pair : FF × FX => (pair.1.2, pair.2.2)) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  have bonds : Measurable (fun pair : FF × FX =>
      fullParentJoin data wf first child d pair.1.2 pair.2.2) := by
    simpa only [Function.comp_def] using
      (measurable_fullParentJoin data wf first child d).comp bondArguments
  unfold fullParentBlock
  exact untouched.prodMk bonds

theorem fullParentBlock_roots (free : NFF) (fixed : NFX) :
    fullParentBlock data wf first child d (fullFreeReader data wf first child d free)
      (fullFixedReader data wf first child d (fullFreeReader data wf first child d free) fixed) =
      parentFreeBlock data wf first child d free fixed := by
  unfold fullParentBlock fullFreeReader fullFixedReader parentFreeBlock
  simp only [fullParentJoin_roots]

/-- Measurability follows from the genuine native-root normalization of the
whole FX kernel, without an assumed probability or Markov property. -/
theorem measurable_fullFixedKernel_lintegral {Q : FF × FX → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun free : FF => ∫⁻ fixed, Q (free, fixed)
      ∂fullFixedKernel data wf first child d free) := by
  have same (free : FF) :
      ∫⁻ roots : NFX, Q (free, fullFixedReader data wf first child d free roots) =
        ∫⁻ fixed : FX, Q (free, fixed) ∂fullFixedKernel data wf first child d free :=
    (measurePreserving_fullFixedReader data wf first child d free).lintegral_comp
      (hQ.comp (measurable_prodMk_left : Measurable (fun fixed : FX => (free, fixed))))
  simp_rw [← same]
  exact (hQ.comp (measurable_fst.prodMk
    (measurable_fullFixedReader data wf first child d))).lintegral_prod_right'

/-- Ordered integration against the independent full-bond laws equals their
proved root parametrization for the SAME jointly measurable test. -/
theorem lintegral_fullKernels_native {Q : FF × FX → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ free, ∫⁻ fixed, Q (free, fixed)
      ∂fullFixedKernel data wf first child d free ∂fullFreeMeasure data wf first child d =
      ∫⁻ free : NFF, ∫⁻ fixed : NFX,
        Q (fullFreeReader data wf first child d free,
          fullFixedReader data wf first child d (fullFreeReader data wf first child d free) fixed) := by
  calc
    _ = ∫⁻ free : NFF, ∫⁻ fixed,
        Q (fullFreeReader data wf first child d free, fixed)
          ∂fullFixedKernel data wf first child d (fullFreeReader data wf first child d free) :=
      ((measurePreserving_fullFreeReader data wf first child d).lintegral_comp
        (measurable_fullFixedKernel_lintegral data wf first child d hQ)).symm
    _ = _ := by
      apply lintegral_congr
      intro free
      exact ((measurePreserving_fullFixedReader data wf first child d
        (fullFreeReader data wf first child d free)).lintegral_comp
          (hQ.comp measurable_prodMk_left)).symm

/-- Complete original union vector source, independent full selected-chain
FF outer / copy-and-retained-chain FX middle / original first-fixed inner.
The last fiber depends on the WHOLE reconstructed parent-free assignment. -/
theorem lintegral_originalUnion_actualFullKernels {Q : BF × BX → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ original, Q (blockSplit data wf first child d original)
      ∂OriginalUnionStarSource.blockMeasure wf.linePathWellFormed first
        (ActualNestedUnionClassAllocation.originalChildSelection data wf first child)
        wf.parentAcyclic d =
      ∫⁻ free : FF, ∫⁻ middle : FX, ∫⁻ fixed,
        Q (fullParentBlock data wf first child d free middle, fixed)
          ∂fixedBlockFiber data wf first child d (fullParentBlock data wf first child d free middle)
          ∂fullFixedKernel data wf first child d free ∂fullFreeMeasure data wf first child d := by
  have inner := (measurable_fixedFiber_lintegral data wf first child d hQ).comp
    (measurable_fullParentBlock data wf first child d)
  have normalized := lintegral_fullKernels_native data wf first child d inner
  have original := lintegral_originalUnion_actualNestedRootBlocks data wf first child d hQ
  apply original.trans
  simpa only [Function.comp_apply, fullParentBlock_roots] using normalized.symm

end

end Boltzmann.Molecule.ActualNestedFullKernelSource
