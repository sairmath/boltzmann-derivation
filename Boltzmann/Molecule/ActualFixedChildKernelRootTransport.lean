module

public import Boltzmann.Molecule.ActualFixedChildKernels
public import Boltzmann.Molecule.ActualNewChildFamilySigned

/-!
# Actual fixed-child kernels: signed and L1 native-root transport

Only new child-class roots and untouched coordinates carry native volume.
Old copies keep the SAME parent-free anchors. Measurable embeddings into
the independently defined free/fixed laws give arbitrary signed and lower
integral transport and genuine Integrable equivalences. The full fixed
fiber is not assumed Markov. Joint original-profile L1 is a later consumer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildKernelRootTransport

open Classical MeasureTheory
open MoleculeData.GeneralCutComponents
open ActualBothChildClassAllocation ActualBothChildClassFamily
open ActualTwoSidedUnionClassSource ActualTwoSidedUnionBlockSource
open ActualFixedChildUntouchedSplit ActualFixedChildOldCopySplit
open ActualNewChildFamilyCut ActualNewChildFamilySigned ActualFixedChildKernels
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (childSelection : Finset (generalCutOutputData data wf selection false).incidence.Atom)
  (d : ℕ)

local notation "second" => originalChildSelection data wf selection false childSelection
local notation "BF" => FreeBlock data wf selection second d
local notation "CF" => ChildFreeBlock data wf selection childSelection d
local notation "CX" => ChildFixedBlock data wf selection childSelection d
local notation "UF" => SecondFree data wf selection childSelection → PhasePoint d
local notation "UX" => SecondFixed data wf selection childSelection → PhasePoint d
local notation "Roots" => ChildClassFamily data wf selection false childSelection → PhasePoint d
local notation "NF" => FreeFamilyPhases data wf selection false childSelection d

abbrev FreeRoots := UF × Roots
local notation "RF" => FreeRoots data wf selection childSelection d

private instance freeRootMeasureSpace : MeasureSpace RF :=
  Measure.prod.measureSpace (α := UF) (β := Roots)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

/-- Genuine new roots only; the parent copies are never independently sampled. -/
def fullFreeReader (parent : BF) (roots : RF) : CF :=
  (roots.1, (freeCopies data wf selection childSelection d parent.2,
    freeFromRoots data wf selection false childSelection d roots.2))

theorem measurable_fullFreeReader : Measurable (fun input : BF × RF =>
    fullFreeReader data wf selection childSelection d input.1 input.2) := by
  have copies : Measurable (freeCopies data wf selection childSelection d) :=
    measurable_pi_iff.mpr fun c => measurable_pi_iff.mpr fun _ =>
      (measurable_pi_apply (freeAnchor data wf selection second c)).comp (measurable_pi_apply c)
  exact measurable_snd.fst.prodMk ((copies.comp measurable_fst.snd).prodMk
    ((measurable_freeFromRoots data wf selection false childSelection d).comp measurable_snd.snd))

theorem measurableEmbedding_fullFreeReader (parent : BF) :
    MeasurableEmbedding (fullFreeReader data wf selection childSelection d parent) :=
  MeasurableEmbedding.id.prodMap
    ((measurableEmbedding_freeFromRoots data wf selection false childSelection d).prodMk_left
      (freeCopies data wf selection childSelection d parent.2))

/-- The target is the independently defined native/old-copy/new-chain measure. -/
theorem measurePreserving_fullFreeReader (parent : BF) :
    MeasurePreserving (fullFreeReader data wf selection childSelection d parent)
      (volume : Measure RF) (childFreeMeasure data wf selection childSelection d parent) := by
  letI := sigmaFinite_freeFamilyMeasure data wf selection false childSelection d
  have inner : MeasurePreserving
      (fun roots : Roots => (freeCopies data wf selection childSelection d parent.2,
        freeFromRoots data wf selection false childSelection d roots))
      (volume : Measure Roots)
      ((freeCopyFiber data wf selection childSelection d parent.2).prod
        (freeFamilyMeasure data wf selection false childSelection d)) := by
    refine ⟨measurable_const.prodMk
      (measurable_freeFromRoots data wf selection false childSelection d), ?_⟩
    rw [freeCopyFiber_eq_dirac, Measure.dirac_prod, free_eq_root_map,
      Measure.map_map measurable_prodMk_left
        (measurable_freeFromRoots data wf selection false childSelection d)]
    rfl
  exact (MeasurePreserving.id (volume : Measure UF)).prod inner

/-- Native fixed untouched coordinates embed with the actual two copy factors. -/
theorem measurableEmbedding_fixedReader (parent : BF) (free : CF) :
    MeasurableEmbedding (fixedReader data wf selection childSelection d parent free) := by
  classical
  letI : Fintype (FreeRootClass data wf selection second) := Fintype.ofFinite _
  letI : Fintype (ChildClassFamily data wf selection false childSelection) := Fintype.ofFinite _
  letI : MeasurableSingletonClass (FixedCopyPhases data wf selection childSelection d) := by
    unfold FixedCopyPhases
    infer_instance
  letI : MeasurableSingletonClass (FixedFamilyPhases data wf selection false childSelection d) := by
    unfold FixedFamilyPhases
    infer_instance
  exact measurableEmbedding_prod_mk_right
    (fixedCopies data wf selection childSelection d parent.2,
      copiesFromFree data wf selection false childSelection d free.2.2)

theorem measurePreserving_fixedReader (parent : BF) (free : CF) :
    MeasurePreserving (fixedReader data wf selection childSelection d parent free)
      (volume : Measure UX) (childFixedFiber data wf selection childSelection d parent free) := by
  refine ⟨(measurableEmbedding_fixedReader data wf selection childSelection d parent free).measurable, ?_⟩
  rw [childFixedFiber, fixedCopyFiber_eq_dirac, fixedFamilyFiber_eq_dirac,
    Measure.dirac_prod_dirac, Measure.prod_dirac]
  rfl

theorem integrable_fullFreeReader_iff (parent : BF) {Q : CF → ℝ} :
    Integrable (Q ∘ fullFreeReader data wf selection childSelection d parent) (volume : Measure RF) ↔
      Integrable Q (childFreeMeasure data wf selection childSelection d parent) :=
  (measurePreserving_fullFreeReader data wf selection childSelection d parent).integrable_comp_emb
    (measurableEmbedding_fullFreeReader data wf selection childSelection d parent)

theorem integrable_fixedReader_iff (parent : BF) (free : CF) {Q : CX → ℝ} :
    Integrable (Q ∘ fixedReader data wf selection childSelection d parent free) (volume : Measure UX) ↔
      Integrable Q (childFixedFiber data wf selection childSelection d parent free) :=
  (measurePreserving_fixedReader data wf selection childSelection d parent free).integrable_comp_emb
    (measurableEmbedding_fixedReader data wf selection childSelection d parent free)

theorem integral_fullFreeReader (parent : BF) (Q : CF → ℝ) :
    (∫ roots : RF, Q (fullFreeReader data wf selection childSelection d parent roots)) =
      ∫ free, Q free ∂childFreeMeasure data wf selection childSelection d parent :=
  (measurePreserving_fullFreeReader data wf selection childSelection d parent).integral_comp
    (measurableEmbedding_fullFreeReader data wf selection childSelection d parent) Q

theorem integral_fixedReader (parent : BF) (free : CF) (Q : CX → ℝ) :
    (∫ untouched : UX, Q (fixedReader data wf selection childSelection d parent free untouched)) =
      ∫ fixed, Q fixed ∂childFixedFiber data wf selection childSelection d parent free :=
  (measurePreserving_fixedReader data wf selection childSelection d parent free).integral_comp
    (measurableEmbedding_fixedReader data wf selection childSelection d parent free) Q

/-- SAME arbitrary signed joint test, with no slice-L1 or measurability premise. -/
theorem integral_childKernels_native (parent : BF) (Q : CF × CX → ℝ) :
    (∫ free, ∫ fixed, Q (free, fixed)
      ∂childFixedFiber data wf selection childSelection d parent free
      ∂childFreeMeasure data wf selection childSelection d parent) =
      ∫ roots : RF, ∫ untouched : UX,
        Q (fullFreeReader data wf selection childSelection d parent roots,
          fixedReader data wf selection childSelection d parent
            (fullFreeReader data wf selection childSelection d parent roots) untouched) := by
  calc
    _ = ∫ roots : RF, ∫ fixed,
        Q (fullFreeReader data wf selection childSelection d parent roots, fixed)
          ∂childFixedFiber data wf selection childSelection d parent
            (fullFreeReader data wf selection childSelection d parent roots) :=
      (integral_fullFreeReader data wf selection childSelection d parent
        (fun free => ∫ fixed, Q (free, fixed)
          ∂childFixedFiber data wf selection childSelection d parent free)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with roots
      exact (integral_fixedReader data wf selection childSelection d parent
        (fullFreeReader data wf selection childSelection d parent roots)
        (fun fixed => Q (fullFreeReader data wf selection childSelection d parent roots, fixed))).symm

/-- Matching arbitrary lower transport, hence applicable directly to enorm.
This preserves the native untouched volume instead of claiming a Markov fiber. -/
theorem lintegral_childKernels_native (parent : BF) (Q : CF × CX → ℝ≥0∞) :
    (∫⁻ free, ∫⁻ fixed, Q (free, fixed)
      ∂childFixedFiber data wf selection childSelection d parent free
      ∂childFreeMeasure data wf selection childSelection d parent) =
      ∫⁻ roots : RF, ∫⁻ untouched : UX,
        Q (fullFreeReader data wf selection childSelection d parent roots,
          fixedReader data wf selection childSelection d parent
            (fullFreeReader data wf selection childSelection d parent roots) untouched) := by
  calc
    _ = ∫⁻ roots : RF, ∫⁻ fixed,
        Q (fullFreeReader data wf selection childSelection d parent roots, fixed)
          ∂childFixedFiber data wf selection childSelection d parent
            (fullFreeReader data wf selection childSelection d parent roots) :=
      ((measurePreserving_fullFreeReader data wf selection childSelection d parent).lintegral_comp_emb
        (measurableEmbedding_fullFreeReader data wf selection childSelection d parent)
        (fun free => ∫⁻ fixed, Q (free, fixed)
          ∂childFixedFiber data wf selection childSelection d parent free)).symm
    _ = _ := by
      apply lintegral_congr
      intro roots
      exact ((measurePreserving_fixedReader data wf selection childSelection d parent
        (fullFreeReader data wf selection childSelection d parent roots)).lintegral_comp_emb
          (measurableEmbedding_fixedReader data wf selection childSelection d parent
            (fullFreeReader data wf selection childSelection d parent roots))
          (fun fixed => Q (fullFreeReader data wf selection childSelection d parent roots, fixed))).symm

end

end Boltzmann.Molecule.ActualFixedChildKernelRootTransport
