module

public import Boltzmann.Molecule.ActualFixedChildKernels

/-!
# Side-local actual outputs of the fixed-child source

Every untouched, old-copy and new canonical bond coordinate is read on its
actual child side. Pointwise side-locality is proved FIRST for arbitrary
off-diagonal assignments. The two independent output readers then restrict
the existing coordinate reader; zero completion of the unread side is
harmless by that proved locality, not a compatibility or support assumption.
No old parent root is resampled and no source-measure assertion is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualFixedChildOutputReadback

open Classical MeasureTheory
open RawIncidence.OvSegment AffectedSegmentPorts OriginalVectorChart
open RawIncidence.OvSegment.GeneralCutStarData
open ActualCutStarVectorSplit ActualBothChildClassAllocation
open ActualBothChildNewClass ActualBothChildClassFamily ActualBothChildFamilySource
open ActualFixedChildRetainedFamily ActualFixedChildSourceInsertion
open ActualTwoSidedUnionClassSource ActualTwoSidedUnionBlockSource
open ActualFixedChildSourceReadback ActualFixedChildKernels
open MoleculeData.GeneralCutComponents MoleculeData.GeneralCutOutputVolume

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (selection : Finset data.incidence.Atom)
  (childSelection : Finset (MoleculeData.incidence
    (generalCutOutputData data wf selection false)).Atom)

local notation "hp" => wf.linePathWellFormed
local notation "second" => originalChildSelection data wf selection false childSelection
local notation "Child" => generalCutOutputData data wf selection false
local notation "ChildWF" => generalCutOutputData_wellFormed data wf selection false
local notation "CZ" => FixedRootClass data wf selection second

/-- Actual child canonical bonds and the union fixed index have the SAME
first-fixed STAR, proved through their literal original labels. -/
private theorem newBondStar (c : CZ)
    (bond : OriginalBond (canonicalOriginalSegment hp c.val.val))
    (allocation : OriginalStarSide data wf selection
      (OriginalUnionStarSource.starBlockEquiv hp selection second (Sum.inr ⟨c.val, bond⟩)) = false) :
    fixedIndexOutputEquiv data wf selection childSelection ⟨Sum.inr ⟨c.val, bond⟩, allocation⟩ =
      originalStarBlockEquiv (ChildWF).linePathWellFormed childSelection
        (Sum.inr ⟨(classEquiv data wf selection false childSelection
          (fixedRootClassEquiv data wf selection childSelection c)).val,
          originalBondChildEquiv data wf selection false childSelection
            (fixedRootClassEquiv data wf selection childSelection c) bond⟩) := by
  apply (outputStarOriginalSubtypeEquiv data wf selection false).injective
  apply Subtype.ext
  apply Subtype.ext
  have firstLabel := congrArg Subtype.val
    (outputOriginalStar_fixedIndex data wf selection childSelection
      ⟨Sum.inr ⟨c.val, bond⟩, allocation⟩)
  have secondLabel := originalBondChildEquiv_original data wf selection false childSelection
    (fixedRootClassEquiv data wf selection childSelection c) bond
  exact firstLabel.trans secondLabel.symm

variable (d : ℕ)

local notation "CF" => ChildFreeBlock data wf selection childSelection d
local notation "CX" => ChildFixedBlock data wf selection childSelection d
local notation "IX" => InsertedFixedBlock data wf selection childSelection d
local notation "read" => ActualFixedChildSourceReadback.fixedStarReader data wf selection childSelection d
local notation "join" => innerJoin data wf selection childSelection d

/-- All-input locality of the independent first-fixed coordinate reader.
The implications only express equality of the relevant supplied blocks;
the public chart theorems below discharge them without caller premises. -/
private theorem read_join_congr (left right : CF × CX)
    (edge : Definition73StarEdge (MoleculeData.incidence Child))
    (free : OriginalStarSide Child ChildWF childSelection edge = true → left.1 = right.1)
    (fixed : OriginalStarSide Child ChildWF childSelection edge = false → left.2 = right.2) :
    read (join left) edge = read (join right) edge := by
  obtain ⟨⟨entry, allocation⟩, rfl⟩ :=
    (fixedIndexOutputEquiv data wf selection childSelection).surjective edge
  rcases entry with untouched | ⟨edgeClass, bond⟩
  · let u : FixedUntouched data wf selection second := ⟨untouched, by
      change ¬ OriginalStarSide data wf selection
        (OriginalUnionStarSource.starBlockEquiv hp selection second (Sum.inl untouched)) = true
      rw [allocation]
      decide⟩
    change read (join left) (ActualFixedChildUntouchedSplit.firstFixedStar data wf selection childSelection u) =
      read (join right) (ActualFixedChildUntouchedSplit.firstFixedStar data wf selection childSelection u)
    rw [ActualFixedChildUntouchedSplit.firstFixedStar_phase,
      ActualFixedChildUntouchedSplit.firstFixedStar_phase]
    cases side : ActualFixedChildUntouchedSplit.childSide data wf selection childSelection u with
    | false =>
      have absent : ¬ ActualFixedChildUntouchedSplit.childSide data wf selection childSelection u = true := by
        rw [side]; decide
      have lhs := ActualFixedChildUntouchedSplit.childUntouchedJoin_fixed data wf selection childSelection d
        (left.1.1, left.2.1) ⟨u, absent⟩
      have rhs := ActualFixedChildUntouchedSplit.childUntouchedJoin_fixed data wf selection childSelection d
        (right.1.1, right.2.1) ⟨u, absent⟩
      exact lhs.trans ((congrArg (fun block : CX => block.1 ⟨u, absent⟩) (fixed side)).trans rhs.symm)
    | true =>
      have lhs := ActualFixedChildUntouchedSplit.childUntouchedJoin_free data wf selection childSelection d
        (left.1.1, left.2.1) ⟨u, side⟩
      have rhs := ActualFixedChildUntouchedSplit.childUntouchedJoin_free data wf selection childSelection d
        (right.1.1, right.2.1) ⟨u, side⟩
      exact lhs.trans ((congrArg (fun block : CF => block.1 ⟨u, side⟩) (free side)).trans rhs.symm)
  · have notMember : bond ∉ firstFreeBonds data wf selection second edgeClass := by
      rw [mem_firstFreeBonds, allocation]; decide
    by_cases nonempty : (firstFreeBonds data wf selection second edgeClass).Nonempty
    · let c : FreeRootClass data wf selection second := ⟨edgeClass, nonempty⟩
      let b : CopyBond data wf selection second edgeClass := ⟨bond, notMember⟩
      change read (join left) (ActualFixedChildOldCopySplit.firstFixedCopyStar data wf selection childSelection c b) =
        read (join right) (ActualFixedChildOldCopySplit.firstFixedCopyStar data wf selection childSelection c b)
      rw [ActualFixedChildOldCopySplit.firstFixedCopyStar_phase,
        ActualFixedChildOldCopySplit.firstFixedCopyStar_phase]
      cases side : ActualFixedChildOldCopySplit.childSide data wf selection childSelection c b with
      | false =>
        have absent : ¬ ActualFixedChildOldCopySplit.childSide data wf selection childSelection c b = true := by
          rw [side]; decide
        have lhs := ActualFixedChildOldCopySplit.copyJoin_fixed data wf selection childSelection d
          (left.1.2.1, left.2.2.1) c ⟨b, absent⟩
        have rhs := ActualFixedChildOldCopySplit.copyJoin_fixed data wf selection childSelection d
          (right.1.2.1, right.2.2.1) c ⟨b, absent⟩
        exact lhs.trans ((congrArg (fun block : CX => block.2.1 c ⟨b, absent⟩) (fixed side)).trans rhs.symm)
      | true =>
        have lhs := ActualFixedChildOldCopySplit.copyJoin_free data wf selection childSelection d
          (left.1.2.1, left.2.2.1) c ⟨b, side⟩
        have rhs := ActualFixedChildOldCopySplit.copyJoin_free data wf selection childSelection d
          (right.1.2.1, right.2.2.1) c ⟨b, side⟩
        exact lhs.trans ((congrArg (fun block : CF => block.2.1 c ⟨b, side⟩) (free side)).trans rhs.symm)
    · let c : CZ := ⟨edgeClass, nonempty⟩
      let nc := fixedRootClassEquiv data wf selection childSelection c
      let cc := classEquiv data wf selection false childSelection nc
      let cb := originalBondChildEquiv data wf selection false childSelection nc bond
      have same := newBondStar data wf selection childSelection c bond allocation
      rw [same] at free fixed
      rw [fixedStarReader_index, fixedStarReader_index]
      simp only [fixedIndexReader, dite_eq_right nonempty]
      change ActualNewChildFamilyCut.familyJoin data wf selection false childSelection d
          (left.1.2.2, left.2.2.2) cc cb =
        ActualNewChildFamilyCut.familyJoin data wf selection false childSelection d
          (right.1.2.2, right.2.2.2) cc cb
      cases side : OriginalStarSide Child ChildWF childSelection
          (originalStarBlockEquiv (ChildWF).linePathWellFormed childSelection (Sum.inr ⟨cc.val, cb⟩)) with
      | false =>
        let b : BondOnSide Child ChildWF childSelection false cc.val := ⟨cb, side⟩
        have lhs := congrFun (congrFun (congrArg Prod.snd
          (ActualNewChildFamilyCut.familySplit_join data wf selection false childSelection d
            (left.1.2.2, left.2.2.2))) cc) b
        have rhs := congrFun (congrFun (congrArg Prod.snd
          (ActualNewChildFamilyCut.familySplit_join data wf selection false childSelection d
            (right.1.2.2, right.2.2.2))) cc) b
        exact lhs.trans ((congrArg (fun block : CX => block.2.2 cc b) (fixed side)).trans rhs.symm)
      | true =>
        let b : BondOnSide Child ChildWF childSelection true cc.val := ⟨cb, side⟩
        have lhs := congrFun (congrFun (congrArg Prod.fst
          (ActualNewChildFamilyCut.familySplit_join data wf selection false childSelection d
            (left.1.2.2, left.2.2.2))) cc) b
        have rhs := congrFun (congrFun (congrArg Prod.fst
          (ActualNewChildFamilyCut.familySplit_join data wf selection false childSelection d
            (right.1.2.2, right.2.2.2))) cc) b
        exact lhs.trans ((congrArg (fun block : CF => block.2.2 cc b) (free side)).trans rhs.symm)

/-- The actual child-free reader only uses its own coordinates. The zero
completion is eliminated for every other completion by read_join_congr. -/
def childFreeReader (free : CF) : Definition73StarPhaseConfiguration d
    (MoleculeData.incidence (generalCutOutputData Child ChildWF childSelection true)) :=
  fun edge => read (join (free, 0)) (outputOriginalStar Child ChildWF childSelection true edge)

/-- The child-fixed STAR reader likewise reads only its own three factors. -/
def childFixedReader (fixed : CX) : Definition73StarPhaseConfiguration d
    (MoleculeData.incidence (generalCutOutputData Child ChildWF childSelection false)) :=
  fun edge => read (join (0, fixed)) (outputOriginalStar Child ChildWF childSelection false edge)

theorem measurable_childFreeReader : Measurable (childFreeReader data wf selection childSelection d) := by
  refine measurable_pi_iff.mpr fun edge => ?_
  exact (measurable_pi_apply _).comp
    ((measurable_fixedStarReader data wf selection childSelection d).comp
      ((measurable_innerJoin data wf selection childSelection d).comp
        (measurable_id.prodMk measurable_const)))

theorem measurable_childFixedReader : Measurable (childFixedReader data wf selection childSelection d) := by
  refine measurable_pi_iff.mpr fun edge => ?_
  exact (measurable_pi_apply _).comp
    ((measurable_fixedStarReader data wf selection childSelection d).comp
      ((measurable_innerJoin data wf selection childSelection d).comp
        (measurable_const.prodMk measurable_id)))

/-- Pointwise actual second-cut chart on ALL supplied child coordinates.
In particular no zero-completion condition survives in this statement. -/
theorem actualChildOutputPhase_pair (pair : CF × CX) :
    generalCutOutputPhaseMeasurableEquiv Child ChildWF childSelection d (read (join pair)) =
      (childFreeReader data wf selection childSelection d pair.1,
        childFixedReader data wf selection childSelection d pair.2) := by
  apply Prod.ext
  · funext edge
    have actual := outputOriginalStar_side Child ChildWF childSelection true edge
    have chart := generalCutOutputRealAssociatedMeasurableEquiv_free_phase Child ChildWF childSelection d
      (read (join pair), fun _ => 0) edge
    refine chart.trans (read_join_congr data wf selection childSelection d pair (pair.1, 0) _
      (fun _ => rfl) ?_)
    intro allocation
    exact False.elim (Bool.noConfusion (actual.symm.trans allocation))
  · funext edge
    have actual := outputOriginalStar_side Child ChildWF childSelection false edge
    have chart := generalCutOutputRealAssociatedMeasurableEquiv_fixed_phase Child ChildWF childSelection d
      (read (join pair), fun _ => 0) edge
    refine chart.trans (read_join_congr data wf selection childSelection d pair (0, pair.2) _
      ?_ (fun _ => rfl))
    intro allocation
    exact False.elim (Bool.noConfusion (actual.symm.trans allocation))

/-- Whole-source consumer through BOTH actual charts; no source or support
premise, and the parent-free tuple remains a literal outside parameter. -/
theorem actualSourceChildOutputPhase_pair
    (parent : FreeBlock data wf selection second d) (pair : CF × CX) :
    generalCutOutputPhaseMeasurableEquiv Child ChildWF childSelection d
      (generalCutOutputPhaseMeasurableEquiv data wf selection d
        (OriginalUnionStarSource.starReader hp selection second d
          (sourceJoin data wf selection childSelection d parent pair))).2 =
      (childFreeReader data wf selection childSelection d pair.1,
        childFixedReader data wf selection childSelection d pair.2) := by
  change generalCutOutputPhaseMeasurableEquiv Child ChildWF childSelection d
      (generalCutOutputPhaseMeasurableEquiv data wf selection d
        (OriginalUnionStarSource.starReader hp selection second d
          (originalReader data wf selection childSelection d (parent, join pair)))).2 = _
  rw [actualOutputPhase_fixed]
  exact actualChildOutputPhase_pair data wf selection childSelection d pair

end

end Boltzmann.Molecule.ActualFixedChildOutputReadback
