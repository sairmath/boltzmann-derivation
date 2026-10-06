module

public import Boltzmann.Molecule.ActualNestedFullKernelSource

/-!
# Literal actual output stars of the independent full FF/FX kernels

The full-bond carriers retain individual original coordinates before any
diagonal normalization. An actual FF star therefore reads only its supplied
full FF block, and an actual FX star reads only its supplied full FX block.
The FX MEASURE still depends on FF; no independence of measures is asserted.
All empty class groups and untouched empty ends are retained by the existing
actual star equivalences. The membership proofs consume the already proved
actual second-side allocation rather than new geometry or compatibility data.

Every readback below holds pointwise for arbitrary full blocks. There is no
ambient-AE restriction, supplied diagonal premise, or zero-filled opposite
output. Original/new FIXED-END parameters are not in these integrated STAR
carriers; their existing all-edge anchor dependencies remain separate. The
first-fixed source fiber still reads the WHOLE reconstructed parent-free block.
No singleton-lowest-C printed-bottom anchor identification or physical Delta
operator composition is claimed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFullKernelOutputReadback

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts
open ActualCutStarVectorSplit ActualNestedUnionClassAllocation
open ActualUnionFirstSourceSplit ActualUnionFirstOutputReadback
open ActualSecondUnionAllocation ActualSecondUnionChainProduct ActualNestedUntouchedVolume
open ActualNestedFullBondKernel ActualNestedFullKernelSource
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputVolume
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)
  (child : Finset (MoleculeData.incidence (generalCutOutputData data wf first true)).Atom)

local notation "hp" => wf.linePathWellFormed
local notation "second" => originalChildSelection data wf first child
local notation "Parent" => generalCutOutputData data wf first true
local notation "ParentWF" => generalCutOutputData_wellFormed data wf first true
local notation "Out" side => MoleculeData.incidence (generalCutOutputData Parent ParentWF child side)
local notation "Class" => OriginalClass data wf first child
local notation "Index" => FreeIndex data wf first child
local notation "parentIndex" => freeIndexOutputEquiv data wf first child

private abbrev FreeSideIndex :=
  {entry : Index // OriginalStarSide Parent ParentWF child (parentIndex entry) = true}

private abbrev FixedSideIndex :=
  {entry : Index // OriginalStarSide Parent ParentWF child (parentIndex entry) = false}

private def freeSideOutputEquiv : FreeSideIndex data wf first child ≃ Definition73StarEdge (Out true) :=
  ((parentIndex).subtypeEquiv fun _ => Iff.rfl).trans
    (outputStarOriginalSubtypeEquiv Parent ParentWF child true).symm

private def fixedSideOutputEquiv : FixedSideIndex data wf first child ≃ Definition73StarEdge (Out false) :=
  ((parentIndex).subtypeEquiv fun _ => Iff.rfl).trans
    (outputStarOriginalSubtypeEquiv Parent ParentWF child false).symm

private theorem freeSideOutput_parent (entry : FreeSideIndex data wf first child) :
    outputOriginalStar Parent ParentWF child true (freeSideOutputEquiv data wf first child entry) =
      parentIndex entry.val :=
  congrArg Subtype.val ((outputStarOriginalSubtypeEquiv Parent ParentWF child true).apply_symm_apply
    (((parentIndex).subtypeEquiv fun _ => Iff.rfl) entry))

private theorem fixedSideOutput_parent (entry : FixedSideIndex data wf first child) :
    outputOriginalStar Parent ParentWF child false (fixedSideOutputEquiv data wf first child entry) =
      parentIndex entry.val :=
  congrArg Subtype.val ((outputStarOriginalSubtypeEquiv Parent ParentWF child false).apply_symm_apply
    (((parentIndex).subtypeEquiv fun _ => Iff.rfl) entry))

private theorem member_of_actual_free (edgeClass : Class)
    (bond : FirstFreeBond data wf first child edgeClass)
    (side : OriginalStarSide Parent ParentWF child
      (parentIndex (Sum.inr ⟨edgeClass, bond⟩)) = true) :
    bond.val ∈ secondFreeBonds data wf first child edgeClass :=
  (mem_secondFreeBonds data wf first child edgeClass bond).mpr side

private theorem absent_of_actual_fixed (edgeClass : Class)
    (bond : FirstFreeBond data wf first child edgeClass)
    (side : OriginalStarSide Parent ParentWF child
      (parentIndex (Sum.inr ⟨edgeClass, bond⟩)) = false) :
    bond.val ∉ secondFreeBonds data wf first child edgeClass := by
  intro member
  have freeSide := (mem_secondFreeBonds data wf first child edgeClass bond).mp member
  have impossible : false = true := side.symm.trans freeSide
  cases impossible

private theorem untouched_not_free (edge : FreeUntouched data wf first child)
    (side : OriginalStarSide Parent ParentWF child (parentIndex (Sum.inl edge)) = false) :
    ¬ childSide data wf first child edge = true := by
  change ¬ OriginalStarSide Parent ParentWF child (parentIndex (Sum.inl edge)) = true
  rw [side]
  decide

variable (d : ℕ)

local notation "FF" => FullFreeBlock data wf first child d
local notation "FX" => FullFixedBlock data wf first child d
local notation "X" => FixedBlock data wf first child d

private def freeIndexValue (free : FF) : FreeSideIndex data wf first child → PhasePoint d
  | ⟨Sum.inl edge, side⟩ => free.1 ⟨edge, side⟩
  | ⟨Sum.inr ⟨edgeClass, bond⟩, side⟩ =>
      let member := member_of_actual_free data wf first child edgeClass bond side
      free.2 ⟨edgeClass, ⟨bond.val, member⟩⟩ ⟨bond.val, member⟩

private def fixedIndexValue (middle : FX) : FixedSideIndex data wf first child → PhasePoint d
  | ⟨Sum.inl edge, side⟩ => middle.1
      ⟨edge, untouched_not_free data wf first child edge side⟩
  | ⟨Sum.inr ⟨edgeClass, bond⟩, side⟩ => middle.2 edgeClass
      ⟨bond, absent_of_actual_fixed data wf first child edgeClass bond side⟩

/-- Actual FF STAR values use only their own full untouched/bond block. -/
def fullFFStarReader (free : FF) : Definition73StarPhaseConfiguration d (Out true) :=
  fun edge => freeIndexValue data wf first child d free
    ((freeSideOutputEquiv data wf first child).symm edge)

/-- Actual FX STAR values use the full FX bond assignment, not the FF
anchor. The genuine FX source law remains conditioned on the full FF block. -/
def fullFXStarReader (middle : FX) : Definition73StarPhaseConfiguration d (Out false) :=
  fun edge => fixedIndexValue data wf first child d middle
    ((fixedSideOutputEquiv data wf first child).symm edge)

private theorem freeIndexValue_parent (free : FF) (middle : FX)
    (entry : FreeSideIndex data wf first child) :
    freeIndexValue data wf first child d free entry =
      freeStarReader data wf first child d (fullParentBlock data wf first child d free middle)
        (parentIndex entry.val) := by
  rcases entry with ⟨edge | ⟨edgeClass, bond⟩, side⟩
  · rw [freeStarReader_index]
    have readers := (childUntouchedSplit data wf first child d).apply_symm_apply (free.1, middle.1)
    exact (congrFun (congrArg Prod.fst readers) ⟨edge, side⟩).symm
  · rw [freeStarReader_index]
    let member := member_of_actual_free data wf first child edgeClass bond side
    exact (fullParentJoin_free data wf first child d free.2 middle.2
      ⟨edgeClass, ⟨bond.val, member⟩⟩ ⟨bond.val, member⟩).symm

private theorem fixedIndexValue_parent (free : FF) (middle : FX)
    (entry : FixedSideIndex data wf first child) :
    fixedIndexValue data wf first child d middle entry =
      freeStarReader data wf first child d (fullParentBlock data wf first child d free middle)
        (parentIndex entry.val) := by
  rcases entry with ⟨edge | ⟨edgeClass, bond⟩, side⟩
  · rw [freeStarReader_index]
    have readers := (childUntouchedSplit data wf first child d).apply_symm_apply (free.1, middle.1)
    exact (congrFun (congrArg Prod.snd readers)
      ⟨edge, untouched_not_free data wf first child edge side⟩).symm
  · rw [freeStarReader_index]
    exact (fullParentJoin_fixed data wf first child d free.2 middle.2 edgeClass
      ⟨bond, absent_of_actual_fixed data wf first child edgeClass bond side⟩).symm

private theorem second_free_phase
    (phases : Definition73StarPhaseConfiguration d (MoleculeData.incidence Parent))
    (edge : Definition73StarEdge (Out true)) :
    (generalCutOutputPhaseMeasurableEquiv Parent ParentWF child d phases).1 edge =
      phases (outputOriginalStar Parent ParentWF child true edge) := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : Definition73StarEdge (Out true) ⊕ Definition73StarEdge (Out false) => PhasePoint d)
    (generalCutOutputOriginalStarSumEquiv Parent ParentWF child).symm phases (Sum.inl edge) = _
  simpa only [Equiv.symm_apply_apply, outputOriginalStar] using
    MeasurableEquiv.piCongrLeft_apply_apply
      (generalCutOutputOriginalStarSumEquiv Parent ParentWF child).symm
      (β := fun _ => PhasePoint d) phases
      (generalCutOutputOriginalStarSumEquiv Parent ParentWF child (Sum.inl edge))

private theorem second_fixed_phase
    (phases : Definition73StarPhaseConfiguration d (MoleculeData.incidence Parent))
    (edge : Definition73StarEdge (Out false)) :
    (generalCutOutputPhaseMeasurableEquiv Parent ParentWF child d phases).2 edge =
      phases (outputOriginalStar Parent ParentWF child false edge) := by
  change MeasurableEquiv.piCongrLeft
    (fun _ : Definition73StarEdge (Out true) ⊕ Definition73StarEdge (Out false) => PhasePoint d)
    (generalCutOutputOriginalStarSumEquiv Parent ParentWF child).symm phases (Sum.inr edge) = _
  simpa only [Equiv.symm_apply_apply, outputOriginalStar] using
    MeasurableEquiv.piCongrLeft_apply_apply
      (generalCutOutputOriginalStarSumEquiv Parent ParentWF child).symm
      (β := fun _ => PhasePoint d) phases
      (generalCutOutputOriginalStarSumEquiv Parent ParentWF child (Sum.inr edge))

/-- EVERY full FF/FX assignment gives the literal actual child phase chart.
No normalization, diagonal, AE, or opposite-output placeholder is needed. -/
theorem actualSecondPhase_pair (free : FF) (middle : FX) :
    generalCutOutputPhaseMeasurableEquiv Parent ParentWF child d
        (freeStarReader data wf first child d (fullParentBlock data wf first child d free middle)) =
      (fullFFStarReader data wf first child d free, fullFXStarReader data wf first child d middle) := by
  apply Prod.ext
  · funext edge
    obtain ⟨entry, rfl⟩ := (freeSideOutputEquiv data wf first child).surjective edge
    have readback := second_free_phase data wf first child d
      (freeStarReader data wf first child d (fullParentBlock data wf first child d free middle))
      (freeSideOutputEquiv data wf first child entry)
    rw [freeSideOutput_parent] at readback
    change _ = freeIndexValue data wf first child d free
      ((freeSideOutputEquiv data wf first child).symm
        (freeSideOutputEquiv data wf first child entry))
    rw [Equiv.symm_apply_apply]
    exact readback.trans (freeIndexValue_parent data wf first child d free middle entry).symm
  · funext edge
    obtain ⟨entry, rfl⟩ := (fixedSideOutputEquiv data wf first child).surjective edge
    have readback := second_fixed_phase data wf first child d
      (freeStarReader data wf first child d (fullParentBlock data wf first child d free middle))
      (fixedSideOutputEquiv data wf first child entry)
    rw [fixedSideOutput_parent] at readback
    change _ = fixedIndexValue data wf first child d middle
      ((fixedSideOutputEquiv data wf first child).symm
        (fixedSideOutputEquiv data wf first child entry))
    rw [Equiv.symm_apply_apply]
    exact readback.trans (fixedIndexValue_parent data wf first child d free middle entry).symm

theorem measurable_fullFFStarReader : Measurable (fullFFStarReader data wf first child d) := by
  refine measurable_pi_iff.mpr fun edge => ?_
  unfold fullFFStarReader
  rcases (freeSideOutputEquiv data wf first child).symm edge with ⟨entry, side⟩
  cases entry with
  | inl untouched =>
    change Measurable (fun free : FF => free.1 ⟨untouched, side⟩)
    exact (measurable_pi_apply (⟨untouched, side⟩ : SecondFree data wf first child)).comp
      measurable_fst
  | inr affected =>
    let member := member_of_actual_free data wf first child affected.1 affected.2 side
    change Measurable (fun free : FF =>
      free.2 ⟨affected.1, ⟨affected.2.val, member⟩⟩ ⟨affected.2.val, member⟩)
    exact (measurable_pi_apply
      (⟨affected.2.val, member⟩ : FFBond data wf first child affected.1)).comp
        ((measurable_pi_apply
          (⟨affected.1, ⟨affected.2.val, member⟩⟩ : FreeRootClass data wf first child)).comp
          measurable_snd)

theorem measurable_fullFXStarReader : Measurable (fullFXStarReader data wf first child d) := by
  refine measurable_pi_iff.mpr fun edge => ?_
  unfold fullFXStarReader
  rcases (fixedSideOutputEquiv data wf first child).symm edge with ⟨entry, side⟩
  cases entry with
  | inl untouched =>
    change Measurable (fun middle : FX => middle.1
      ⟨untouched, untouched_not_free data wf first child untouched side⟩)
    exact (measurable_pi_apply
      (⟨untouched, untouched_not_free data wf first child untouched side⟩ :
        SecondFixed data wf first child)).comp measurable_fst
  | inr affected =>
    let absent := absent_of_actual_fixed data wf first child affected.1 affected.2 side
    change Measurable (fun middle : FX => middle.2 affected.1 ⟨affected.2, absent⟩)
    exact (measurable_pi_apply
      (⟨affected.2, absent⟩ : FXBond data wf first child affected.1)).comp
        ((measurable_pi_apply affected.1).comp measurable_snd)

/-- The full-bond readers agree with the existing root readers on their
proved native parametrization, without restricting any ambient AE fact. -/
theorem fullReaders_roots
    (free : ActualNestedRootOutputReadback.FFBlock data wf first child d)
    (middle : ActualNestedRootOutputReadback.FXBlock data wf first child d) :
    (fullFFStarReader data wf first child d (fullFreeReader data wf first child d free),
      fullFXStarReader data wf first child d
        (fullFixedReader data wf first child d (fullFreeReader data wf first child d free) middle)) =
      (ActualNestedRootOutputReadback.ffStarReader data wf first child d free,
        ActualNestedRootOutputReadback.fxStarReader data wf first child d free middle) := by
  rw [← actualSecondPhase_pair, fullParentBlock_roots,
    ActualNestedRootOutputReadback.actualSecondPhase_pair]

/-- Original union tuple to literal ordered FF/FX/X stars for all supplied
full blocks. The first-fixed block is unchanged, and its kernel still reads
the WHOLE fullParentBlock in the source theorem. -/
theorem actualNestedOutputStar_triplet (free : FF) (middle : FX) (fixed : X) :
    let original := blockJoin data wf first child d
      (fullParentBlock data wf first child d free middle, fixed)
    let parent := generalCutOutputPhaseMeasurableEquiv data wf first d
      (OriginalUnionStarSource.starReader hp first second d original)
    let nested := generalCutOutputPhaseMeasurableEquiv Parent ParentWF child d parent.1
    (nested.1, nested.2, parent.2) =
      (fullFFStarReader data wf first child d free,
        fullFXStarReader data wf first child d middle,
        fixedStarReader data wf first child d fixed) := by
  dsimp only
  rw [actualOutputPhase_pair, actualSecondPhase_pair]

/-- The original union source paired with the SAME joint actual FF/FX/X
star test equals the ordered independently defined full-bond kernel pairing.
No source-alignment, diagonal, normalization or factorization input is added. -/
theorem lintegral_originalUnion_actualFullOutputStars
    {Q : Definition73StarPhaseConfiguration d (Out true) ×
      Definition73StarPhaseConfiguration d (Out false) ×
      Definition73StarPhaseConfiguration d
        (MoleculeData.incidence (generalCutOutputData data wf first false)) → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ original, Q (ActualNestedRootSource.nestedStarReader data wf first child d original)
      ∂OriginalUnionStarSource.blockMeasure hp first second wf.parentAcyclic d =
      ∫⁻ free : FF, ∫⁻ middle : FX, ∫⁻ fixed : X,
        Q (fullFFStarReader data wf first child d free,
          fullFXStarReader data wf first child d middle,
          fixedStarReader data wf first child d fixed)
          ∂fixedBlockFiber data wf first child d (fullParentBlock data wf first child d free middle)
          ∂fullFixedKernel data wf first child d free ∂fullFreeMeasure data wf first child d := by
  have source := lintegral_originalUnion_actualFullKernels data wf first child d
    (hQ.comp ((ActualNestedRootSource.measurable_nestedStarReader data wf first child d).comp
      (measurable_blockJoin data wf first child d)))
  simpa only [Function.comp_apply, blockJoin_split, ActualNestedRootSource.nestedStarReader,
    actualNestedOutputStar_triplet] using source

end

end Boltzmann.Molecule.ActualFullKernelOutputReadback
