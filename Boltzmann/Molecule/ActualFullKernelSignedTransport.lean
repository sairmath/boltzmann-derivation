module

public import Boltzmann.Molecule.ActualNestedFullKernelSource
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Signed transport of the actual independent full FF/FX laws

The actual root readers are measurable embeddings. Their measurable inverses
read genuine second-free anchors and the retained roots of empty-FF classes.
The range is checked coordinatewise, without an aggregate Polish-space
instance or a regularity assumption on the test function.

The already proved independent measure normalizations therefore transport
arbitrary signed and lower ordered integrals and give exact Integrable
equivalences. The whole FX kernel need not be Markov. No joint full-kernel
measure or joint profile L1 is asserted here; the latter still comes from
the original/native profile theorem and the appropriate Fubini application.
Empty root groups, empty bond complements and d = 0 are retained.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullKernelSignedTransport

open Classical MeasureTheory
open ActualNestedFullBondKernel ActualNestedFullKernelSource
open ActualSecondUnionChainProduct ActualNestedRootOutputReadback
open ActualNestedUntouchedVolume ActualUnionFirstSourceSplit
open MoleculeData.GeneralCutComponents
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)
  (child : Finset (MoleculeData.incidence (generalCutOutputData data wf first true)).Atom)
  (d : ℕ)

local notation "CP" => FreeRootClass data wf first child
local notation "CZ" => FixedRootClass data wf first child
local notation "NFF" => FFBlock data wf first child d
local notation "NFX" => FXBlock data wf first child d
local notation "FF" => FullFreeBlock data wf first child d
local notation "FX" => FullFixedBlock data wf first child d

private instance freeRootMeasureSpace : MeasureSpace NFF :=
  Measure.prod.measureSpace
    (α := SecondFree data wf first child → PhasePoint d)
    (β := CP → PhasePoint d)

private instance fixedRootMeasureSpace : MeasureSpace NFX :=
  Measure.prod.measureSpace
    (α := SecondFixed data wf first child → PhasePoint d)
    (β := CZ → PhasePoint d)

private def freeRootRecover (free : FF) : NFF :=
  (free.1, fun edgeClass =>
    free.2 edgeClass (secondFreeAnchor data wf first child edgeClass))

private theorem measurable_freeRootRecover :
    Measurable (freeRootRecover data wf first child d) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun edgeClass => ?_)
  have selected : Measurable (fun free : FF => free.2 edgeClass) :=
    (measurable_pi_apply edgeClass).comp measurable_snd
  exact (measurable_pi_apply (secondFreeAnchor data wf first child edgeClass)).comp selected

private theorem freeRootRecover_reader (roots : NFF) :
    freeRootRecover data wf first child d (fullFreeReader data wf first child d roots) =
      roots := by
  apply Prod.ext
  · rfl
  · funext edgeClass
    rfl

private def fixedRootRecover (fixed : FX) : NFX :=
  (fixed.1, fun edgeClass =>
    fixed.2 (Subtype.val edgeClass) (emptyFXAnchor data wf first child edgeClass))

private theorem measurable_fixedRootRecover :
    Measurable (fixedRootRecover data wf first child d) := by
  refine measurable_fst.prodMk (measurable_pi_iff.mpr fun edgeClass => ?_)
  have selected : Measurable (fun fixed : FX => fixed.2 (Subtype.val edgeClass)) :=
    (measurable_pi_apply (Subtype.val edgeClass)).comp measurable_snd
  exact (measurable_pi_apply (emptyFXAnchor data wf first child edgeClass)).comp selected

private theorem fixedRootRecover_reader (free : FF) (roots : NFX) :
    fixedRootRecover data wf first child d
      (fullFixedReader data wf first child d free roots) = roots := by
  apply Prod.ext
  · rfl
  · funext edgeClass
    exact mixedFXAssignment_empty data wf first child d free.2 roots.2 edgeClass
      (emptyFXAnchor data wf first child edgeClass)

/-- Actual FF roots are recovered at actual second-free anchors. The range
is a finite coordinatewise diagonal condition, including the empty family. -/
theorem measurableEmbedding_fullFreeReader :
    MeasurableEmbedding (fullFreeReader data wf first child d) := by
  have reader := measurable_fullFreeReader data wf first child d
  have recover := measurable_freeRootRecover data wf first child d
  have rangeDescription : Set.range (fullFreeReader data wf first child d) =
      {free : FF | ∀ edgeClass, ∀ bond,
        (fullFreeReader data wf first child d
          (freeRootRecover data wf first child d free)).2 edgeClass bond =
            free.2 edgeClass bond} := by
    ext free
    constructor
    · rintro ⟨roots, rfl⟩
      intro edgeClass bond
      rw [freeRootRecover_reader]
    · intro equal
      refine ⟨freeRootRecover data wf first child d free, ?_⟩
      apply Prod.ext
      · rfl
      · funext edgeClass bond
        exact equal edgeClass bond
  refine MeasurableEmbedding.of_measurable_inverse reader ?_ recover
    (freeRootRecover_reader data wf first child d)
  rw [rangeDescription]
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun edgeClass => MeasurableSet.iInter fun bond => ?_
  have leftClass : Measurable (fun free : FF =>
      (fullFreeReader data wf first child d (freeRootRecover data wf first child d free)).2
        edgeClass) := (measurable_pi_apply edgeClass).comp (reader.comp recover).snd
  have rightClass : Measurable (fun free : FF => free.2 edgeClass) :=
    (measurable_pi_apply edgeClass).comp measurable_snd
  exact measurableSet_eq_fun ((measurable_pi_apply bond).comp leftClass)
    ((measurable_pi_apply bond).comp rightClass)

/-- For EVERY supplied full FF assignment, the remaining native roots are
recovered from actual empty-FF classes, without a probability assumption. -/
theorem measurableEmbedding_fullFixedReader (free : FF) :
    MeasurableEmbedding (fullFixedReader data wf first child d free) := by
  have reader : Measurable (fullFixedReader data wf first child d free) :=
    (measurable_fullFixedReader data wf first child d).comp
      (measurable_const.prodMk measurable_id)
  have recover := measurable_fixedRootRecover data wf first child d
  have rangeDescription : Set.range (fullFixedReader data wf first child d free) =
      {fixed : FX | ∀ edgeClass, ∀ bond,
        (fullFixedReader data wf first child d free
          (fixedRootRecover data wf first child d fixed)).2 edgeClass bond =
            fixed.2 edgeClass bond} := by
    ext fixed
    constructor
    · rintro ⟨roots, rfl⟩
      intro edgeClass bond
      rw [fixedRootRecover_reader]
    · intro equal
      refine ⟨fixedRootRecover data wf first child d fixed, ?_⟩
      apply Prod.ext
      · rfl
      · funext edgeClass bond
        exact equal edgeClass bond
  refine MeasurableEmbedding.of_measurable_inverse reader ?_ recover
    (fixedRootRecover_reader data wf first child d free)
  rw [rangeDescription]
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun edgeClass => MeasurableSet.iInter fun bond => ?_
  have leftClass : Measurable (fun fixed : FX =>
      (fullFixedReader data wf first child d free (fixedRootRecover data wf first child d fixed)).2
        edgeClass) := (measurable_pi_apply edgeClass).comp (reader.comp recover).snd
  have rightClass : Measurable (fun fixed : FX => fixed.2 edgeClass) :=
    (measurable_pi_apply edgeClass).comp measurable_snd
  exact measurableSet_eq_fun ((measurable_pi_apply bond).comp leftClass)
    ((measurable_pi_apply bond).comp rightClass)

/-- Native/full selected-chain L1 equivalence, with no separately assumed
AE measurability of the full-bond test. -/
theorem integrable_fullFreeReader_iff {Q : FF → ℝ} :
    Integrable (Q ∘ fullFreeReader data wf first child d) (volume : Measure NFF) ↔
      Integrable Q (fullFreeMeasure data wf first child d) :=
  (measurePreserving_fullFreeReader data wf first child d).integrable_comp_emb
    (measurableEmbedding_fullFreeReader data wf first child d)

/-- Native/full FX L1 equivalence at each entire supplied FF assignment. -/
theorem integrable_fullFixedReader_iff (free : FF) {Q : FX → ℝ} :
    Integrable (Q ∘ fullFixedReader data wf first child d free) (volume : Measure NFX) ↔
      Integrable Q (fullFixedKernel data wf first child d free) :=
  (measurePreserving_fullFixedReader data wf first child d free).integrable_comp_emb
    (measurableEmbedding_fullFixedReader data wf first child d free)

/-- Arbitrary signed tests, not only Borel or product tests, transport across
the independently normalized full FF law. -/
theorem integral_fullFreeReader (Q : FF → ℝ) :
    (∫ roots : NFF, Q (fullFreeReader data wf first child d roots)) =
      ∫ free, Q free ∂fullFreeMeasure data wf first child d :=
  (measurePreserving_fullFreeReader data wf first child d).integral_comp
    (measurableEmbedding_fullFreeReader data wf first child d) Q

/-- Arbitrary signed tests transport across each independent full FX fiber. -/
theorem integral_fullFixedReader (free : FF) (Q : FX → ℝ) :
    (∫ roots : NFX, Q (fullFixedReader data wf first child d free roots)) =
      ∫ fixed, Q fixed ∂fullFixedKernel data wf first child d free :=
  (measurePreserving_fullFixedReader data wf first child d free).integral_comp
    (measurableEmbedding_fullFixedReader data wf first child d free) Q

/-- Ordered FF then FX signed pairing for the SAME arbitrary joint test.
No integrability, Borel profile or Markov premise is added. -/
theorem integral_fullKernels_native (Q : FF × FX → ℝ) :
    (∫ free, ∫ fixed, Q (free, fixed)
      ∂fullFixedKernel data wf first child d free ∂fullFreeMeasure data wf first child d) =
      ∫ free : NFF, ∫ fixed : NFX,
        Q (fullFreeReader data wf first child d free,
          fullFixedReader data wf first child d (fullFreeReader data wf first child d free) fixed) := by
  calc
    _ = ∫ free : NFF, ∫ fixed,
        Q (fullFreeReader data wf first child d free, fixed)
          ∂fullFixedKernel data wf first child d (fullFreeReader data wf first child d free) :=
      (integral_fullFreeReader data wf first child d
        (fun free => ∫ fixed, Q (free, fixed)
          ∂fullFixedKernel data wf first child d free)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with free
      exact (integral_fullFixedReader data wf first child d
        (fullFreeReader data wf first child d free)
        (fun fixed => Q (fullFreeReader data wf first child d free, fixed))).symm

/-- The matching arbitrary lower pairing, usable on absolute values before
the existing positive-scale native profile L1 is applied. -/
theorem lintegral_fullKernels_native (Q : FF × FX → ℝ≥0∞) :
    (∫⁻ free, ∫⁻ fixed, Q (free, fixed)
      ∂fullFixedKernel data wf first child d free ∂fullFreeMeasure data wf first child d) =
      ∫⁻ free : NFF, ∫⁻ fixed : NFX,
        Q (fullFreeReader data wf first child d free,
          fullFixedReader data wf first child d (fullFreeReader data wf first child d free) fixed) := by
  calc
    _ = ∫⁻ free : NFF, ∫⁻ fixed,
        Q (fullFreeReader data wf first child d free, fixed)
          ∂fullFixedKernel data wf first child d (fullFreeReader data wf first child d free) :=
      ((measurePreserving_fullFreeReader data wf first child d).lintegral_comp_emb
        (measurableEmbedding_fullFreeReader data wf first child d)
        (fun free => ∫⁻ fixed, Q (free, fixed)
          ∂fullFixedKernel data wf first child d free)).symm
    _ = _ := by
      apply lintegral_congr
      intro free
      exact ((measurePreserving_fullFixedReader data wf first child d
        (fullFreeReader data wf first child d free)).lintegral_comp_emb
          (measurableEmbedding_fullFixedReader data wf first child d
            (fullFreeReader data wf first child d free))
          (fun fixed => Q (fullFreeReader data wf first child d free, fixed))).symm

end

end Boltzmann.Molecule.ActualFullKernelSignedTransport
