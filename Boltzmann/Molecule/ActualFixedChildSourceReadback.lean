module

public import Boltzmann.Molecule.ActualFixedChildSourceInsertion

/-!
# Actual first-fixed STAR readback after new-child source insertion

The fixed reader is defined independently on three actual coordinate blocks:
native untouched stars, old parent copy phases, and the actual new-child
canonical class/bond family. The original union STAR classification proves
that this reader is exactly the first-fixed output chart of the recovered
original source, for EVERY coordinate assignment, not merely on a diagonal.

Parent copies still have the dependent copyProduct law supplied by the
first-free block. No fresh root volume, compatibility assumption or source
identity premise enters the reader. Original fixed parameters and new cut
fixed ends are not integrated STAR coordinates; no independence claim for
the full all-edge fixed-output tuple is made. This is the first-fixed reader,
not yet the second-cut kernel or the full legal-operation induction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildSourceReadback

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorChart
open ActualCutStarVectorSplit ActualBothChildClassAllocation
open ActualBothChildNewClass ActualBothChildClassFamily ActualBothChildFamilySource
open ActualFixedChildRetainedFamily ActualFixedChildSourceInsertion
open ActualTwoSidedUnionClassSource ActualTwoSidedUnionBlockSource
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputVolume

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (childSelection : Finset (MoleculeData.incidence
    (generalCutOutputData data wf selection false)).Atom)

local notation "hp" => wf.linePathWellFormed
local notation "second" => originalChildSelection data wf selection false childSelection
local notation "Blocks" => OriginalUnionStarSource.UnionStarBlocks hp selection second
local notation "starEquiv" => OriginalUnionStarSource.starBlockEquiv hp selection second
local notation "Out" => MoleculeData.incidence (generalCutOutputData data wf selection false)

/-- Actual first-fixed original union coordinates, including empty ends. -/
abbrev FixedIndex := {entry : Blocks //
  OriginalStarSide data wf selection (starEquiv entry) = false}

/-- This exact carrier equivalence keeps the original STAR labels. -/
def fixedIndexOutputEquiv : FixedIndex data wf selection childSelection ≃
    Definition73StarEdge Out :=
  ((starEquiv).subtypeEquiv fun _ => Iff.rfl).trans
    (outputStarOriginalSubtypeEquiv data wf selection false).symm

theorem outputOriginalStar_fixedIndex (entry : FixedIndex data wf selection childSelection) :
    outputOriginalStar data wf selection false
      (fixedIndexOutputEquiv data wf selection childSelection entry) = starEquiv entry.val :=
  congrArg Subtype.val ((outputStarOriginalSubtypeEquiv data wf selection false).apply_symm_apply
    (((starEquiv).subtypeEquiv fun _ => Iff.rfl) entry))

variable (d : ℕ)

local notation "BF" => FreeBlock data wf selection second d
local notation "IX" => InsertedFixedBlock data wf selection childSelection d
local notation "CP" => FreeRootClass data wf selection second
local notation "CZ" => FixedRootClass data wf selection second

/-- An independent coordinate reader: untouched, parent copy, or genuine
new-child bond. It does not apply the desired output chart. -/
def fixedIndexReader (inner : IX) : FixedIndex data wf selection childSelection → PhasePoint d
  | ⟨Sum.inl edge, allocation⟩ => inner.1 ⟨edge, by
      change ¬ OriginalStarSide data wf selection (starEquiv (Sum.inl edge)) = true
      rw [allocation]
      decide⟩
  | ⟨Sum.inr ⟨edgeClass, bond⟩, allocation⟩ =>
      if nonempty : (firstFreeBonds data wf selection second edgeClass).Nonempty then
        inner.2.1 ⟨edgeClass, nonempty⟩ ⟨bond, by
          rw [mem_firstFreeBonds, allocation]
          decide⟩
      else
        inner.2.2
          (classEquiv data wf selection false childSelection
            (fixedRootClassEquiv data wf selection childSelection ⟨edgeClass, nonempty⟩))
          (originalBondChildEquiv data wf selection false childSelection
            (fixedRootClassEquiv data wf selection childSelection ⟨edgeClass, nonempty⟩) bond)

/-- The actual fixed STAR reader uses only the inserted inner coordinates. -/
def fixedStarReader (inner : IX) : Definition73StarPhaseConfiguration d Out :=
  fun edge => fixedIndexReader data wf selection childSelection d inner
    ((fixedIndexOutputEquiv data wf selection childSelection).symm edge)

theorem fixedStarReader_index (inner : IX)
    (entry : FixedIndex data wf selection childSelection) :
    fixedStarReader data wf selection childSelection d inner
        (fixedIndexOutputEquiv data wf selection childSelection entry) =
      fixedIndexReader data wf selection childSelection d inner entry := by
  unfold fixedStarReader
  rw [Equiv.symm_apply_apply]

theorem measurable_fixedIndexReader (entry : FixedIndex data wf selection childSelection) :
    Measurable (fun inner : IX => fixedIndexReader data wf selection childSelection d inner entry) := by
  rcases entry with ⟨entry, allocation⟩
  rcases entry with edge | ⟨edgeClass, bond⟩
  · exact (measurable_pi_apply _).comp measurable_fst
  · by_cases nonempty : (firstFreeBonds data wf selection second edgeClass).Nonempty
    · have notMember : bond ∉ firstFreeBonds data wf selection second edgeClass := by
        rw [mem_firstFreeBonds, allocation]
        decide
      have hm : Measurable (fun inner : IX =>
          inner.2.1 (⟨edgeClass, nonempty⟩ : CP)
            (⟨bond, notMember⟩ : CopyBond data wf selection second edgeClass)) :=
        (measurable_pi_apply _).comp
          ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
      simpa only [fixedIndexReader, dite_eq_left nonempty] using hm
    · have hm : Measurable (fun inner : IX => inner.2.2
          (classEquiv data wf selection false childSelection
            (fixedRootClassEquiv data wf selection childSelection
              (⟨edgeClass, nonempty⟩ : CZ)))
          (originalBondChildEquiv data wf selection false childSelection
            (fixedRootClassEquiv data wf selection childSelection
              (⟨edgeClass, nonempty⟩ : CZ)) bond)) :=
        (measurable_pi_apply _).comp
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
      simpa only [fixedIndexReader, dite_eq_right nonempty] using hm

theorem measurable_fixedStarReader : Measurable (fixedStarReader data wf selection childSelection d) :=
  measurable_pi_iff.mpr fun edge => measurable_fixedIndexReader data wf selection childSelection d
    ((fixedIndexOutputEquiv data wf selection childSelection).symm edge)

/-- Literal branch readback for all off-diagonal input phases. The retained
branch reads its actual child canonical bond via the proved inverse chart. -/
theorem fixedIndexReader_originalReader (free : BF) (inner : IX)
    (entry : FixedIndex data wf selection childSelection) :
    fixedIndexReader data wf selection childSelection d inner entry =
      Sum.elim (originalReader data wf selection childSelection d (free, inner)).1
        (fun cb => (originalReader data wf selection childSelection d (free, inner)).2 cb.1 cb.2)
        entry.val := by
  rcases entry with ⟨entry, allocation⟩
  rcases entry with edge | ⟨edgeClass, bond⟩
  · let fixedEdge : FixedUntouched data wf selection second := ⟨edge, by
      change ¬ OriginalStarSide data wf selection (starEquiv (Sum.inl edge)) = true
      rw [allocation]
      decide⟩
    have readers := (untouchedSplit data wf selection second d).apply_symm_apply
      (free.1, inner.1)
    exact (congrFun (congrArg Prod.snd readers) fixedEdge).symm
  · have notMember : bond ∉ firstFreeBonds data wf selection second edgeClass := by
      rw [mem_firstFreeBonds, allocation]
      decide
    by_cases nonempty : (firstFreeBonds data wf selection second edgeClass).Nonempty
    · simp only [fixedIndexReader, dite_eq_left nonempty]
      change inner.2.1 (⟨edgeClass, nonempty⟩ : CP)
          (⟨bond, notMember⟩ : CopyBond data wf selection second edgeClass) =
        classJoin data wf selection second d
          (free.2, (inner.2.1,
            (retainedFamilyPhases data wf selection childSelection d).symm inner.2.2)) edgeClass bond
      simp only [classJoin, dite_eq_left nonempty, dite_eq_right notMember]
    · simp only [fixedIndexReader, dite_eq_right nonempty]
      change inner.2.2
          (classEquiv data wf selection false childSelection
            (fixedRootClassEquiv data wf selection childSelection (⟨edgeClass, nonempty⟩ : CZ)))
          (originalBondChildEquiv data wf selection false childSelection
            (fixedRootClassEquiv data wf selection childSelection (⟨edgeClass, nonempty⟩ : CZ)) bond) =
        classJoin data wf selection second d
          (free.2, (inner.2.1,
            (retainedFamilyPhases data wf selection childSelection d).symm inner.2.2)) edgeClass bond
      rw [classJoin, dite_eq_right nonempty]
      exact (retainedFamilyPhases_symm_apply data wf selection childSelection d inner.2.2
        ⟨edgeClass, nonempty⟩ bond).symm

/-- The independently defined inner reader is exactly the actual first-fixed
STAR readback of the recovered original union source, with no AE premise. -/
theorem fixedStarReader_reassemble (free : BF) (inner : IX)
    (edge : Definition73StarEdge Out) :
    fixedStarReader data wf selection childSelection d inner edge =
      OriginalUnionStarSource.starReader hp selection second d
        (originalReader data wf selection childSelection d (free, inner))
        (outputOriginalStar data wf selection false edge) := by
  obtain ⟨entry, rfl⟩ := (fixedIndexOutputEquiv data wf selection childSelection).surjective edge
  rw [fixedStarReader_index, outputOriginalStar_fixedIndex, OriginalUnionStarSource.starReader_block]
  exact fixedIndexReader_originalReader data wf selection childSelection d free inner entry

/-- Exact first-fixed component of the existing actual cut chart. Parent
copy phases retain their source dependence on free, but no other free
coordinate is hidden in this STAR reader. -/
theorem actualOutputPhase_fixed (free : BF) (inner : IX) :
    (generalCutOutputPhaseMeasurableEquiv data wf selection d
      (OriginalUnionStarSource.starReader hp selection second d
        (originalReader data wf selection childSelection d (free, inner)))).2 =
      fixedStarReader data wf selection childSelection d inner := by
  funext edge
  have readback := generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase data wf selection d
    (OriginalUnionStarSource.starReader hp selection second d
      (originalReader data wf selection childSelection d (free, inner)), fun _ => 0) edge
  exact readback.trans (fixedStarReader_reassemble data wf selection childSelection d free inner edge).symm

end

end Boltzmann.Molecule.ActualFixedChildSourceReadback
