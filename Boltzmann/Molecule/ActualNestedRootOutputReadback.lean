module

public import Boltzmann.Molecule.ActualSecondUnionChainProduct
public import Boltzmann.Molecule.ActualNestedUntouchedVolume

/-!
# Actual nested output readers under the original union root partition

The second-free output is read from only its OWN untouched variables and
the roots of classes having an actual second-free bond. A root assigned
to FX because its actual FF bond set is empty cannot appear in the FF
reader: every actual FF bond itself proves the required nonempty witness.
The second-fixed reader retains both root blocks. These are pointwise
coordinate statements, with no source-support or diagonal premise.

The first-fixed block remains an independent supplied STAR tuple in the
readback. Its source fiber is still conditioned on the full reconstructed
parent-free block; no new independence or normalization of that fiber is
claimed. Original fixed-end inputs and newly fixed anchor dependencies
remain those of the existing all-edge construction.

This file proves readers and their measurability only. The whole ordered
source integral and the canonical child copy-fiber identification are
separate statements, not consequences of support or equal dimensions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualNestedRootOutputReadback

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts
open ActualCutStarVectorSplit ActualNestedUnionClassAllocation
open ActualUnionFirstSourceSplit ActualUnionFirstOutputReadback
open ActualSecondUnionAllocation ActualSecondUnionChainProduct ActualNestedUntouchedVolume
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputVolume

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

private theorem parentIndex_bond (edgeClass : Class)
    (bond : FirstFreeBond data wf first child edgeClass) :
    parentIndex (Sum.inr ⟨edgeClass, bond⟩) = firstFreeOutput data wf first child edgeClass bond := rfl

/-- The actual FF bond itself witnesses that its original class root is
in FF. Empty-FF classes cannot contribute a hidden coordinate to this side. -/
private theorem nonempty_of_actual_free (edgeClass : Class)
    (bond : FirstFreeBond data wf first child edgeClass)
    (side : OriginalStarSide Parent ParentWF child
      (parentIndex (Sum.inr ⟨edgeClass, bond⟩)) = true) :
    (secondFreeBonds data wf first child edgeClass).Nonempty := by
  refine ⟨bond.val, (mem_secondFreeBonds data wf first child edgeClass bond).mpr ?_⟩
  rw [← parentIndex_bond]
  exact side

private theorem untouched_not_free (edge : FreeUntouched data wf first child)
    (side : OriginalStarSide Parent ParentWF child (parentIndex (Sum.inl edge)) = false) :
    ¬ childSide data wf first child edge = true := by
  change ¬ OriginalStarSide Parent ParentWF child (parentIndex (Sum.inl edge)) = true
  rw [side]
  decide

variable (d : ℕ)

/-- Actual second-free native untouched variables and its original class roots. -/
abbrev FFBlock := (SecondFree data wf first child → PhasePoint d) ×
  (FreeRootClass data wf first child → PhasePoint d)

/-- Actual second-fixed native untouched variables and empty-FF class roots. -/
abbrev FXBlock := (SecondFixed data wf first child → PhasePoint d) ×
  (FixedRootClass data wf first child → PhasePoint d)

local notation "FF" => FFBlock data wf first child d
local notation "FX" => FXBlock data wf first child d
local notation "X" => FixedBlock data wf first child d

/-- The exact enhanced first-free source tuple reconstructed from both
native root blocks and both actual child untouched blocks. -/
def parentFreeBlock (free : FF) (middle : FX) : FreeBlock data wf first child d :=
  ((childUntouchedSplit data wf first child d).symm (free.1, middle.1),
    parentFreeFromRoots data wf first child d (rootJoin data wf first child d (free.2, middle.2)))

theorem measurable_parentFreeBlock :
    Measurable (fun pair : FF × FX => parentFreeBlock data wf first child d pair.1 pair.2) :=
  ((childUntouchedSplit data wf first child d).symm.measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_parentFreeFromRoots data wf first child d).comp
        ((measurable_rootJoin data wf first child d).comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))

private def freeIndexValue (free : FF) : FreeSideIndex data wf first child → PhasePoint d
  | ⟨Sum.inl edge, side⟩ => free.1 ⟨edge, side⟩
  | ⟨Sum.inr ⟨edgeClass, bond⟩, side⟩ => free.2
      ⟨edgeClass, nonempty_of_actual_free data wf first child edgeClass bond side⟩

private def fixedIndexValue (free : FF) (middle : FX) :
    FixedSideIndex data wf first child → PhasePoint d
  | ⟨Sum.inl edge, side⟩ => middle.1
      ⟨edge, untouched_not_free data wf first child edge side⟩
  | ⟨Sum.inr ⟨edgeClass, _bond⟩, _side⟩ =>
      rootJoin data wf first child d (free.2, middle.2) edgeClass

/-- Independent actual FF reader: no FX tuple or empty-FF class root is
even an argument. Membership of every used root is proved internally. -/
def ffStarReader (free : FF) : Definition73StarPhaseConfiguration d (Out true) :=
  fun edge => freeIndexValue data wf first child d free
    ((freeSideOutputEquiv data wf first child).symm edge)

/-- Actual FX star reader keeps FF roots when its copies belong to a class
with FF bonds, and keeps its own native root for every empty-FF class. -/
def fxStarReader (free : FF) (middle : FX) : Definition73StarPhaseConfiguration d (Out false) :=
  fun edge => fixedIndexValue data wf first child d free middle
    ((fixedSideOutputEquiv data wf first child).symm edge)

private theorem freeIndexValue_parent (free : FF) (middle : FX)
    (entry : FreeSideIndex data wf first child) :
    freeIndexValue data wf first child d free entry =
      freeStarReader data wf first child d (parentFreeBlock data wf first child d free middle)
        (parentIndex entry.val) := by
  rcases entry with ⟨edge | ⟨edgeClass, bond⟩, side⟩
  · rw [freeStarReader_index]
    have readers := (childUntouchedSplit data wf first child d).apply_symm_apply (free.1, middle.1)
    exact (congrFun (congrArg Prod.fst readers) ⟨edge, side⟩).symm
  · rw [freeStarReader_index]
    exact (rootJoin_nonempty data wf first child d (free.2, middle.2)
      ⟨edgeClass, nonempty_of_actual_free data wf first child edgeClass bond side⟩).symm

private theorem fixedIndexValue_parent (free : FF) (middle : FX)
    (entry : FixedSideIndex data wf first child) :
    fixedIndexValue data wf first child d free middle entry =
      freeStarReader data wf first child d (parentFreeBlock data wf first child d free middle)
        (parentIndex entry.val) := by
  rcases entry with ⟨edge | ⟨edgeClass, bond⟩, side⟩
  · rw [freeStarReader_index]
    have readers := (childUntouchedSplit data wf first child d).apply_symm_apply (free.1, middle.1)
    exact (congrFun (congrArg Prod.snd readers)
      ⟨edge, untouched_not_free data wf first child edge side⟩).symm
  · rw [freeStarReader_index]
    rfl

/-- The actual second chart factors pointwise through the independently
defined leaf readers. No actual FX source or conditional kernel is assumed. -/
theorem actualSecondPhase_pair (free : FF) (middle : FX) :
    generalCutOutputPhaseMeasurableEquiv Parent ParentWF child d
        (freeStarReader data wf first child d (parentFreeBlock data wf first child d free middle)) =
      (ffStarReader data wf first child d free, fxStarReader data wf first child d free middle) := by
  apply Prod.ext
  · funext edge
    obtain ⟨entry, rfl⟩ := (freeSideOutputEquiv data wf first child).surjective edge
    have readback := generalCutOutputRealAssociatedMeasurableEquiv_free_phase Parent ParentWF child d
      (freeStarReader data wf first child d (parentFreeBlock data wf first child d free middle),
        fun _ => 0) (freeSideOutputEquiv data wf first child entry)
    change _ = freeStarReader data wf first child d
      (parentFreeBlock data wf first child d free middle)
      (outputOriginalStar Parent ParentWF child true
        (freeSideOutputEquiv data wf first child entry)) at readback
    rw [freeSideOutput_parent] at readback
    change _ = freeIndexValue data wf first child d free
      ((freeSideOutputEquiv data wf first child).symm
        (freeSideOutputEquiv data wf first child entry))
    rw [Equiv.symm_apply_apply]
    exact readback.trans (freeIndexValue_parent data wf first child d free middle entry).symm
  · funext edge
    obtain ⟨entry, rfl⟩ := (fixedSideOutputEquiv data wf first child).surjective edge
    have readback := generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase Parent ParentWF child d
      (freeStarReader data wf first child d (parentFreeBlock data wf first child d free middle),
        fun _ => 0) (fixedSideOutputEquiv data wf first child entry)
    change _ = freeStarReader data wf first child d
      (parentFreeBlock data wf first child d free middle)
      (outputOriginalStar Parent ParentWF child false
        (fixedSideOutputEquiv data wf first child entry)) at readback
    rw [fixedSideOutput_parent] at readback
    change _ = fixedIndexValue data wf first child d free middle
      ((fixedSideOutputEquiv data wf first child).symm
        (fixedSideOutputEquiv data wf first child entry))
    rw [Equiv.symm_apply_apply]
    exact readback.trans (fixedIndexValue_parent data wf first child d free middle entry).symm

theorem measurable_ffStarReader : Measurable (ffStarReader data wf first child d) := by
  refine measurable_pi_iff.mpr fun edge => ?_
  unfold ffStarReader
  rcases (freeSideOutputEquiv data wf first child).symm edge with ⟨entry, side⟩
  cases entry with
  | inl untouched =>
    change Measurable (fun free : FF => free.1 ⟨untouched, side⟩)
    exact (measurable_pi_apply (⟨untouched, side⟩ : SecondFree data wf first child)).comp
      measurable_fst
  | inr affected =>
    change Measurable (fun free : FF => free.2
      ⟨affected.1, nonempty_of_actual_free data wf first child affected.1 affected.2 side⟩)
    exact (measurable_pi_apply
      (⟨affected.1, nonempty_of_actual_free data wf first child affected.1 affected.2 side⟩ :
        FreeRootClass data wf first child)).comp
        measurable_snd

theorem measurable_fxStarReader :
    Measurable (fun pair : FF × FX => fxStarReader data wf first child d pair.1 pair.2) := by
  have joint : Measurable (fun pair : FF × FX =>
      generalCutOutputPhaseMeasurableEquiv Parent ParentWF child d
        (freeStarReader data wf first child d
          (parentFreeBlock data wf first child d pair.1 pair.2))) :=
    (generalCutOutputPhaseMeasurableEquiv Parent ParentWF child d).measurable.comp
    ((measurable_freeStarReader data wf first child d).comp
      (measurable_parentFreeBlock data wf first child d))
  have same : (fun pair : FF × FX => fxStarReader data wf first child d pair.1 pair.2) =
      (fun pair : FF × FX => (generalCutOutputPhaseMeasurableEquiv Parent ParentWF child d
        (freeStarReader data wf first child d
          (parentFreeBlock data wf first child d pair.1 pair.2))).2) := by
    funext pair
    exact (congrArg Prod.snd (actualSecondPhase_pair data wf first child d pair.1 pair.2)).symm
  rw [same]
  exact joint.snd

/-- The actual ordered FF/FX/X output readback of the original union tuple.
The supplied first-fixed block is not renormalized or made independent of
its source fiber, which is evaluated at this SAME parentFreeBlock. -/
theorem actualNestedOutputStar_triplet (free : FF) (middle : FX) (fixed : X) :
    let original := blockJoin data wf first child d
      (parentFreeBlock data wf first child d free middle, fixed)
    let parent := generalCutOutputPhaseMeasurableEquiv data wf first d
      (OriginalUnionStarSource.starReader hp first second d original)
    let nested := generalCutOutputPhaseMeasurableEquiv Parent ParentWF child d parent.1
    (nested.1, nested.2, parent.2) =
      (ffStarReader data wf first child d free,
        fxStarReader data wf first child d free middle,
        fixedStarReader data wf first child d fixed) := by
  dsimp only
  rw [actualOutputPhase_pair, actualSecondPhase_pair]

end

end Boltzmann.Molecule.ActualNestedRootOutputReadback
