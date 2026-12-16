module

public import Boltzmann.Molecule.ActualUnionFirstSourceSplit

/-!
# Sidewise actual first-output readers for the original union source

The genuine union-source blocks are placed on the actual output star
carriers, through the same original labels and the actual first-cut side.
The free reader uses ONLY the free block; the fixed STAR reader uses ONLY
the fixed block. No phase of the opposite side enters either definition.
All union classes, native untouched stars and isolated empty ends remain
in the literal carrier equivalences; no source-support or diagonal premise
is used for the readbacks, which hold for EVERY pair of blocks.

Original fixed-end parameters are outside these integrated star carriers.
They remain the supplied original tuple under the existing all-edge gluing.
New cut fixed ends still depend on the free anchor by the existing fixed
phase construction: independence of the entire fixed-output all-edge tuple
is neither true in general nor claimed here.

The genuine first union-source law consequently has independent sidewise
actual star readers and the SAME arbitrary measurable joint test. The
remaining second-cut enhanced-source/canonical-class identification and
whole nested radial/printed-flux source identity are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualUnionFirstOutputReadback

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorChart
open RawIncidence.OvSegment.SelectedBondConditionalMeasure
open ActualCutStarVectorSplit ActualNestedUnionClassAllocation OriginalUnionClassMeasure
open ActualUnionFirstSourceSplit
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputVolume
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (first : Finset data.incidence.Atom)

local notation "M" => data.incidence
local notation "hp" => wf.linePathWellFormed
local notation "ha" => wf.parentAcyclic
local notation "Out" side => MoleculeData.incidence (generalCutOutputData data wf first side)

variable (child : Finset (MoleculeData.incidence (generalCutOutputData data wf first true)).Atom)

local notation "second" => originalChildSelection data wf first child
local notation "Class" => UnionClass hp first second
local notation "UnionBlocks" => OriginalUnionStarSource.UnionStarBlocks hp first second
local notation "starEquiv" => OriginalUnionStarSource.starBlockEquiv hp first second

abbrev FreeIndex := FreeUntouched data wf first child ⊕
  (Σ edgeClass : Class, FirstFreeBond data wf first child edgeClass)

abbrev FixedIndex := FixedUntouched data wf first child ⊕
  (Σ edgeClass : Class, FirstFixedBond data wf first child edgeClass)

private def freeIndexSubtypeEquiv : FreeIndex data wf first child ≃
    {entry : UnionBlocks // OriginalStarSide data wf first (starEquiv entry) = true} where
  toFun
    | Sum.inl edge => ⟨Sum.inl edge.val, edge.property⟩
    | Sum.inr ⟨edgeClass, bond⟩ => ⟨Sum.inr ⟨edgeClass, bond.val⟩,
        (mem_firstFreeBonds data wf first child edgeClass bond.val).mp bond.property⟩
  invFun
    | ⟨Sum.inl edge, allocation⟩ => Sum.inl ⟨edge, allocation⟩
    | ⟨Sum.inr ⟨edgeClass, bond⟩, allocation⟩ => Sum.inr ⟨edgeClass, ⟨bond,
        (mem_firstFreeBonds data wf first child edgeClass bond).mpr allocation⟩⟩
  left_inv := by rintro (edge | ⟨edgeClass, bond⟩) <;> rfl
  right_inv := by rintro ⟨edge | ⟨edgeClass, bond⟩, allocation⟩ <;> rfl

private def fixedIndexSubtypeEquiv : FixedIndex data wf first child ≃
    {entry : UnionBlocks // OriginalStarSide data wf first (starEquiv entry) = false} where
  toFun
    | Sum.inl edge => ⟨Sum.inl edge.val, fixedUntouched_side data wf first child edge⟩
    | Sum.inr ⟨edgeClass, bond⟩ => ⟨Sum.inr ⟨edgeClass, bond.val⟩,
        firstFixedBond_side data wf first child edgeClass bond⟩
  invFun
    | ⟨Sum.inl edge, allocation⟩ => Sum.inl ⟨edge, by
        change ¬ OriginalStarSide data wf first (starEquiv (Sum.inl edge)) = true
        rw [allocation]
        decide⟩
    | ⟨Sum.inr ⟨edgeClass, bond⟩, allocation⟩ => Sum.inr ⟨edgeClass, ⟨bond, by
        rw [mem_firstFreeBonds, allocation]
        decide⟩⟩
  left_inv := by rintro (edge | ⟨edgeClass, bond⟩) <;> rfl
  right_inv := by rintro ⟨edge | ⟨edgeClass, bond⟩, allocation⟩ <;> rfl

/-- Every original union free coordinate is exactly an actual first-free
star coordinate, including untouched empty ends and newly affected bonds. -/
def freeIndexOutputEquiv : FreeIndex data wf first child ≃ Definition73StarEdge (Out true) :=
  ((freeIndexSubtypeEquiv data wf first child).trans
    ((starEquiv).subtypeEquiv fun _ => Iff.rfl)).trans
      (outputStarOriginalSubtypeEquiv data wf first true).symm

/-- The actual fixed star carrier is the literal complementary block, not
a carrier chosen from its cardinality or a new fixed-end parameter space. -/
def fixedIndexOutputEquiv : FixedIndex data wf first child ≃ Definition73StarEdge (Out false) :=
  ((fixedIndexSubtypeEquiv data wf first child).trans
    ((starEquiv).subtypeEquiv fun _ => Iff.rfl)).trans
      (outputStarOriginalSubtypeEquiv data wf first false).symm

private theorem outputOriginalStar_freeIndex (entry : FreeIndex data wf first child) :
    outputOriginalStar data wf first true (freeIndexOutputEquiv data wf first child entry) =
      starEquiv ((freeIndexSubtypeEquiv data wf first child entry).val) :=
  congrArg Subtype.val ((outputStarOriginalSubtypeEquiv data wf first true).apply_symm_apply
    (((starEquiv).subtypeEquiv fun _ => Iff.rfl)
      (freeIndexSubtypeEquiv data wf first child entry)))

private theorem outputOriginalStar_fixedIndex (entry : FixedIndex data wf first child) :
    outputOriginalStar data wf first false (fixedIndexOutputEquiv data wf first child entry) =
      starEquiv ((fixedIndexSubtypeEquiv data wf first child entry).val) :=
  congrArg Subtype.val ((outputStarOriginalSubtypeEquiv data wf first false).apply_symm_apply
    (((starEquiv).subtypeEquiv fun _ => Iff.rfl)
      (fixedIndexSubtypeEquiv data wf first child entry)))

variable (d : ℕ)

local notation "BF" => FreeBlock data wf first child d
local notation "BX" => FixedBlock data wf first child d

/-- This reader is defined solely from the supplied FREE block. -/
def freeStarReader (free : BF) : Definition73StarPhaseConfiguration d (Out true) :=
  fun edge => Sum.elim free.1 (fun entry => free.2 entry.1 entry.2)
    ((freeIndexOutputEquiv data wf first child).symm edge)

/-- This reader is defined solely from the supplied FIXED STAR block. -/
def fixedStarReader (fixed : BX) : Definition73StarPhaseConfiguration d (Out false) :=
  fun edge => Sum.elim fixed.1 (fun entry => fixed.2 entry.1 entry.2)
    ((fixedIndexOutputEquiv data wf first child).symm edge)

theorem freeStarReader_index (free : BF) (entry : FreeIndex data wf first child) :
    freeStarReader data wf first child d free (freeIndexOutputEquiv data wf first child entry) =
      Sum.elim free.1 (fun entry => free.2 entry.1 entry.2) entry := by
  unfold freeStarReader
  rw [Equiv.symm_apply_apply]

theorem fixedStarReader_index (fixed : BX) (entry : FixedIndex data wf first child) :
    fixedStarReader data wf first child d fixed (fixedIndexOutputEquiv data wf first child entry) =
      Sum.elim fixed.1 (fun entry => fixed.2 entry.1 entry.2) entry := by
  unfold fixedStarReader
  rw [Equiv.symm_apply_apply]

theorem measurable_freeStarReader : Measurable (freeStarReader data wf first child d) := by
  refine measurable_pi_iff.mpr fun edge => ?_
  unfold freeStarReader
  cases (freeIndexOutputEquiv data wf first child).symm edge with
  | inl untouched => exact (measurable_pi_apply untouched).comp measurable_fst
  | inr affected =>
    exact (measurable_pi_apply affected.2).comp
      ((measurable_pi_apply affected.1).comp measurable_snd)

theorem measurable_fixedStarReader : Measurable (fixedStarReader data wf first child d) := by
  refine measurable_pi_iff.mpr fun edge => ?_
  unfold fixedStarReader
  cases (fixedIndexOutputEquiv data wf first child).symm edge with
  | inl untouched => exact (measurable_pi_apply untouched).comp measurable_fst
  | inr affected =>
    exact (measurable_pi_apply affected.2).comp
      ((measurable_pi_apply affected.1).comp measurable_snd)

theorem blockJoin_free_untouched (free : BF) (fixed : BX)
    (edge : FreeUntouched data wf first child) :
    (blockJoin data wf first child d (free, fixed)).1 edge.val = free.1 edge := by
  have readers := (untouchedSplit data wf first child d).apply_symm_apply (free.1, fixed.1)
  exact congrFun (congrArg Prod.fst readers) edge

theorem blockJoin_fixed_untouched (free : BF) (fixed : BX)
    (edge : FixedUntouched data wf first child) :
    (blockJoin data wf first child d (free, fixed)).1 edge.val = fixed.1 edge := by
  have readers := (untouchedSplit data wf first child d).apply_symm_apply (free.1, fixed.1)
  exact congrFun (congrArg Prod.snd readers) edge

theorem blockJoin_free_bond (free : BF) (fixed : BX) (edgeClass : Class)
    (bond : FirstFreeBond data wf first child edgeClass) :
    (blockJoin data wf first child d (free, fixed)).2 edgeClass bond.val = free.2 edgeClass bond := by
  have readers := (bondSplit (canonicalOriginalSegment hp edgeClass.val)
    (firstFreeBonds data wf first child edgeClass) d).apply_symm_apply
      (free.2 edgeClass, fixed.2 edgeClass)
  exact congrFun (congrArg Prod.fst readers) bond

theorem blockJoin_fixed_bond (free : BF) (fixed : BX) (edgeClass : Class)
    (bond : FirstFixedBond data wf first child edgeClass) :
    (blockJoin data wf first child d (free, fixed)).2 edgeClass bond.val = fixed.2 edgeClass bond := by
  have readers := (bondSplit (canonicalOriginalSegment hp edgeClass.val)
    (firstFreeBonds data wf first child edgeClass) d).apply_symm_apply
      (free.2 edgeClass, fixed.2 edgeClass)
  exact congrFun (congrArg Prod.snd readers) bond

/-- Pointwise, without a diagonal/source hypothesis, the FREE actual star
sees only its own block of the original union reconstruction. -/
theorem freeStarReader_reassemble (free : BF) (fixed : BX)
    (edge : Definition73StarEdge (Out true)) :
    freeStarReader data wf first child d free edge =
      OriginalUnionStarSource.starReader hp first second d
        (blockJoin data wf first child d (free, fixed))
        (outputOriginalStar data wf first true edge) := by
  obtain ⟨entry, rfl⟩ := (freeIndexOutputEquiv data wf first child).surjective edge
  rw [freeStarReader_index, outputOriginalStar_freeIndex, OriginalUnionStarSource.starReader_block]
  rcases entry with untouched | ⟨edgeClass, bond⟩
  · exact (blockJoin_free_untouched data wf first child d free fixed untouched).symm
  · exact (blockJoin_free_bond data wf first child d free fixed edgeClass bond).symm

/-- Pointwise FIXED STAR readback likewise needs no opposite-block phase
or conditional compatibility assumption. -/
theorem fixedStarReader_reassemble (free : BF) (fixed : BX)
    (edge : Definition73StarEdge (Out false)) :
    fixedStarReader data wf first child d fixed edge =
      OriginalUnionStarSource.starReader hp first second d
        (blockJoin data wf first child d (free, fixed))
        (outputOriginalStar data wf first false edge) := by
  obtain ⟨entry, rfl⟩ := (fixedIndexOutputEquiv data wf first child).surjective edge
  rw [fixedStarReader_index, outputOriginalStar_fixedIndex, OriginalUnionStarSource.starReader_block]
  rcases entry with untouched | ⟨edgeClass, bond⟩
  · exact (blockJoin_fixed_untouched data wf first child d free fixed untouched).symm
  · exact (blockJoin_fixed_bond data wf first child d free fixed edgeClass bond).symm

/-- Exact sidewise factorization of the EXISTING actual output phase chart.
Both readers are independent definitions on their own source block. -/
theorem actualOutputPhase_pair (free : BF) (fixed : BX) :
    generalCutOutputPhaseMeasurableEquiv data wf first d
        (OriginalUnionStarSource.starReader hp first second d
          (blockJoin data wf first child d (free, fixed))) =
      (freeStarReader data wf first child d free, fixedStarReader data wf first child d fixed) := by
  apply Prod.ext
  · funext edge
    have readback := generalCutOutputRealAssociatedMeasurableEquiv_free_phase data wf first d
      (OriginalUnionStarSource.starReader hp first second d
        (blockJoin data wf first child d (free, fixed)), fun _ => 0) edge
    exact readback.trans (freeStarReader_reassemble data wf first child d free fixed edge).symm
  · funext edge
    have readback := generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase data wf first d
      (OriginalUnionStarSource.starReader hp first second d
        (blockJoin data wf first child d (free, fixed)), fun _ => 0) edge
    exact readback.trans (fixedStarReader_reassemble data wf first child d free fixed edge).symm

/-- The original UNION vector source has the exact first-free outer,
dependent-copy/native fixed inner law with independent actual output STAR
readers and the SAME arbitrary measurable joint test. -/
theorem lintegral_originalUnion_actualFirstOutputs
    {Q : Definition73StarPhaseConfiguration d (Out true) ×
      Definition73StarPhaseConfiguration d (Out false) → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ original, Q (generalCutOutputPhaseMeasurableEquiv data wf first d
        (OriginalUnionStarSource.starReader hp first second d original))
        ∂OriginalUnionStarSource.blockMeasure hp first second ha d =
      ∫⁻ free, ∫⁻ fixed, Q
        (freeStarReader data wf first child d free, fixedStarReader data wf first child d fixed)
        ∂fixedBlockFiber data wf first child d free ∂freeBlockMeasure data wf first child d := by
  have joint := lintegral_originalUnionBlock_firstOutputStars data wf first child d hQ
  simpa only [actualOutputPhase_pair] using joint

end

end Boltzmann.Molecule.ActualUnionFirstOutputReadback
