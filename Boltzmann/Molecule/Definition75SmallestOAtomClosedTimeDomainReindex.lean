module

public import Boltzmann.Molecule.Definition75ClosedScheduleTimeDomain
public import Boltzmann.Molecule.Definition75SmallestOAtomTimeReindex

/-!
# Proposition 7.5: closed time-domain reindexing after the smallest O deletion

Locked source: arXiv:2408.07818v3, Proposition 7.5, proof part 3,
printed pages 65--67.

This module transports the literal closed schedule-time domain
through the exact head--tail measurable equivalence constructed in C688.  The
head is the removed atom's time.  The tail is indexed by the actual atoms of
the canonical deletion target and uses C687's inherited schedule.  The
chronological condition is split pointwise: the first retained time is no
earlier than the head and the remaining retained times are monotone in the
target schedule.

The restricted time volumes and nonnegative integrals are transported exactly;
for a measurable integrand, Tonelli gives the iterated head-dependent domain.
No cardinality equality is used as a coordinate identification. This file
does not replace closed endpoints by strict ones, transport phase variables
or trajectory indicators, prove equation (7.15), or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set RawIncidence
open scoped ENNReal

noncomputable section

namespace Definition75SmallestOAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestOAtomRemovalInput source)

local notation "target" => input.deletionResult.target
local notation "deletion" => input.deletionResult.deletion

/-! ## Exact coordinate formulas -/

/-- Coordinate zero in the successor chart is the head of C688's literal
head--tail presentation. -/
@[simp]
theorem sourceSuccScheduleRealTimesMeasurableEquiv_zero
    (times : Definition73RealAtomTimes source.incidence) :
    input.sourceSuccScheduleRealTimesMeasurableEquiv times 0 =
      (input.realAtomTimesHeadTailMeasurableEquiv times).1 := by
  rw [input.sourceSuccScheduleRealTimesMeasurableEquiv_apply,
    input.sourceSuccIndexOrderIso_zero,
    input.realAtomTimesHeadTailMeasurableEquiv_fst]
  rfl

/-- Every successor coordinate is the corresponding inherited target
schedule coordinate in the tail of C688's presentation. -/
@[simp]
theorem sourceSuccScheduleRealTimesMeasurableEquiv_succ
    (times : Definition73RealAtomTimes source.incidence)
    (index : Fin (target).incidence.atomCount) :
    input.sourceSuccScheduleRealTimesMeasurableEquiv times index.succ =
      definition75ScheduleRealTimesMeasurableEquiv
        input.inheritedTargetSchedule
        (input.realAtomTimesHeadTailMeasurableEquiv times).2 index := by
  rw [input.sourceSuccScheduleRealTimesMeasurableEquiv_apply,
    input.sourceSuccIndexOrderIso_succ]
  change
    times
        (input.schedule.atomAt
          (input.positiveSourceIndexOrderIso index).1) =
      (input.realAtomTimesHeadTailMeasurableEquiv times).2
        (input.inheritedTargetSchedule.atomAt index)
  rw [input.realAtomTimesHeadTailMeasurableEquiv_snd,
    input.atomEquiv_symm_inheritedTargetSchedule_atomAt]

/-- The inherited target schedule retains the exact numerical layer of each
positive source-schedule coordinate. -/
@[simp]
theorem deletionTarget_atomLayer_val_inheritedTargetSchedule_atomAt
    (index : Fin (target).incidence.atomCount) :
    ((target).layers.atomLayer
      (input.inheritedTargetSchedule.atomAt index)).1 =
        (source.layers.atomLayer
          (input.schedule.atomAt
            (input.positiveSourceIndexOrderIso index).1)).1 := by
  let retained : RetainedODeletionAtom (deletion).site :=
    input.scheduledRetainedAtomEquiv
      (input.positiveSourceIndexOrderIso index)
  have hlayer := congrArg Subtype.val ((deletion).atomLayer_map retained)
  simpa only [input.inheritedTargetSchedule_atomAt, retained,
    input.scheduledRetainedAtomEquiv_apply_val, AtomLayer.val_cast] using
      hlayer

/-- The lower endpoint of every inherited target layer band is literally the
lower endpoint of its retained source atom. -/
@[simp]
theorem definition75AtomLayerLowerTime_inheritedTargetSchedule_atomAt
    (tau : PositiveLayerWidth)
    (index : Fin (target).incidence.atomCount) :
    definition75AtomLayerLowerTime (target).layers tau
        (input.inheritedTargetSchedule.atomAt index) =
      definition75AtomLayerLowerTime source.layers tau
        (input.schedule.atomAt
          (input.positiveSourceIndexOrderIso index).1) := by
  unfold definition75AtomLayerLowerTime
  rw [input.deletionTarget_atomLayer_val_inheritedTargetSchedule_atomAt]

/-- The upper endpoint of every inherited target layer band is literally the
upper endpoint of its retained source atom. -/
@[simp]
theorem definition75AtomLayerUpperTime_inheritedTargetSchedule_atomAt
    (tau : PositiveLayerWidth)
    (index : Fin (target).incidence.atomCount) :
    definition75AtomLayerUpperTime (target).layers tau
        (input.inheritedTargetSchedule.atomAt index) =
      definition75AtomLayerUpperTime source.layers tau
        (input.schedule.atomAt
          (input.positiveSourceIndexOrderIso index).1) := by
  unfold definition75AtomLayerUpperTime
  rw [input.deletionTarget_atomLayer_val_inheritedTargetSchedule_atomAt]

/-! ## Monotone successor splitting -/

/-- A monotone function on a successor finite ordinal is exactly a monotone
tail together with the first head-to-tail inequality.  The head condition is
universally guarded by `index.val = 0`, so it is vacuous for an empty tail. -/
theorem monotone_fin_succ_iff_head_tail
    {n : ℕ} (f : Fin (n + 1) → ℝ) :
    Monotone f ↔
      (∀ index : Fin n, index.1 = 0 → f 0 ≤ f index.succ) ∧
        Monotone (fun index : Fin n ↦ f index.succ) := by
  constructor
  · intro hmonotone
    refine ⟨?_, ?_⟩
    · intro index hzero
      exact hmonotone (Fin.zero_le index.succ)
    · intro first second hle
      exact hmonotone (Fin.succ_le_succ_iff.mpr hle)
  · rintro ⟨hhead, htail⟩
    rw [Fin.monotone_iff_le_succ]
    intro index
    by_cases hzero : index.1 = 0
    · have hcast : index.castSucc = (0 : Fin (n + 1)) := by
        apply Fin.ext
        exact hzero
      rw [hcast]
      exact hhead index hzero
    · let previous : Fin n :=
        ⟨index.1 - 1, by omega⟩
      have hprevious_le : previous ≤ index := by
        change index.1 - 1 ≤ index.1
        omega
      have hstep := htail hprevious_le
      change f previous.succ ≤ f index.succ at hstep
      have hprevious_succ : previous.succ = index.castSucc := by
        apply Fin.ext
        change index.1 - 1 + 1 = index.1
        omega
      rw [hprevious_succ] at hstep
      exact hstep

/-- Monotonicity in the original source schedule is exactly monotonicity in
the successor-sized chart.  The bridge is the actual order isomorphism from
C688, not the atom-count equation alone. -/
theorem monotone_sourceSuccScheduleRealTimesMeasurableEquiv_iff
    (times : Definition73RealAtomTimes source.incidence) :
    Monotone (input.sourceSuccScheduleRealTimesMeasurableEquiv times) ↔
      Monotone
        (definition75ScheduleRealTimesMeasurableEquiv input.schedule times) := by
  constructor
  · intro hmonotone first second hle
    have hstep := hmonotone
      (input.sourceSuccIndexOrderIso.symm.monotone hle)
    simpa only [input.sourceSuccScheduleRealTimesMeasurableEquiv_apply,
      OrderIso.apply_symm_apply,
      definition75ScheduleRealTimesMeasurableEquiv_apply] using hstep
  · intro hmonotone first second hle
    have hstep := hmonotone
      (input.sourceSuccIndexOrderIso.monotone hle)
    simpa only [input.sourceSuccScheduleRealTimesMeasurableEquiv_apply,
      definition75ScheduleRealTimesMeasurableEquiv_apply]
      using hstep

/-- Exact chronological split induced by the head--tail coordinate change.
It includes the singleton-source case, where the target first-coordinate
condition and target monotonicity are both vacuous. -/
theorem monotone_sourceSchedule_iff_head_targetSchedule
    (times : Definition73RealAtomTimes source.incidence) :
    Monotone
        (definition75ScheduleRealTimesMeasurableEquiv input.schedule times) ↔
      (∀ index : Fin (target).incidence.atomCount, index.1 = 0 →
        (input.realAtomTimesHeadTailMeasurableEquiv times).1 ≤
          definition75ScheduleRealTimesMeasurableEquiv
            input.inheritedTargetSchedule
            (input.realAtomTimesHeadTailMeasurableEquiv times).2 index) ∧
      Monotone
        (definition75ScheduleRealTimesMeasurableEquiv
          input.inheritedTargetSchedule
          (input.realAtomTimesHeadTailMeasurableEquiv times).2) := by
  rw [← input.monotone_sourceSuccScheduleRealTimesMeasurableEquiv_iff times]
  rw [monotone_fin_succ_iff_head_tail]
  simp only [input.sourceSuccScheduleRealTimesMeasurableEquiv_zero,
    input.sourceSuccScheduleRealTimesMeasurableEquiv_succ]

/-! ## Layer-band and lower-endpoint splitting -/

/-- The complete family of source layer-band conditions splits into the
removed head band and the complete inherited target family. -/
theorem source_closedLayerBands_iff_head_target
    (tau : PositiveLayerWidth)
    (times : Definition73RealAtomTimes source.incidence) :
    (∀ index : Fin source.incidence.atomCount,
      times (input.schedule.atomAt index) ∈
        Set.Icc
          (definition75AtomLayerLowerTime source.layers tau
            (input.schedule.atomAt index))
          (definition75AtomLayerUpperTime source.layers tau
            (input.schedule.atomAt index))) ↔
      ((input.realAtomTimesHeadTailMeasurableEquiv times).1 ∈
        Set.Icc
          (definition75AtomLayerLowerTime source.layers tau input.currentAtom)
          (definition75AtomLayerUpperTime source.layers tau input.currentAtom)) ∧
      ∀ index : Fin (target).incidence.atomCount,
        definition75ScheduleRealTimesMeasurableEquiv
            input.inheritedTargetSchedule
            (input.realAtomTimesHeadTailMeasurableEquiv times).2 index ∈
          Set.Icc
            (definition75AtomLayerLowerTime (target).layers tau
              (input.inheritedTargetSchedule.atomAt index))
            (definition75AtomLayerUpperTime (target).layers tau
              (input.inheritedTargetSchedule.atomAt index)) := by
  constructor
  · intro hbands
    refine ⟨?_, ?_⟩
    · have hcurrent := hbands input.index
      simpa only [input.currentAtom_eq_atomAt,
        input.realAtomTimesHeadTailMeasurableEquiv_fst] using hcurrent
    · intro index
      have hretained :=
        hbands (input.positiveSourceIndexOrderIso index).1
      rw [← input.sourceSuccScheduleRealTimesMeasurableEquiv_succ times index,
        input.sourceSuccScheduleRealTimesMeasurableEquiv_apply,
        input.sourceSuccIndexOrderIso_succ]
      simpa only [
        input.definition75AtomLayerLowerTime_inheritedTargetSchedule_atomAt,
        input.definition75AtomLayerUpperTime_inheritedTargetSchedule_atomAt]
        using hretained
  · rintro ⟨hhead, htarget⟩ index
    by_cases hzero : index.1 = 0
    · have hindex : index = input.index := by
        apply Fin.ext
        exact hzero.trans input.index_zero.symm
      subst index
      simpa only [input.currentAtom_eq_atomAt,
        input.realAtomTimesHeadTailMeasurableEquiv_fst] using hhead
    · let retainedIndex :
          {index : Fin source.incidence.atomCount // index ≠ input.index} :=
        ⟨index, by
          intro heq
          have hval := congrArg Fin.val heq
          exact hzero (hval.trans input.index_zero)⟩
      let targetIndex : Fin (target).incidence.atomCount :=
        input.positiveSourceIndexOrderIso.symm retainedIndex
      have htargetBand := htarget targetIndex
      have hpositive :
          input.positiveSourceIndexOrderIso targetIndex = retainedIndex :=
        input.positiveSourceIndexOrderIso.apply_symm_apply retainedIndex
      have hsourceIndex :
          (input.positiveSourceIndexOrderIso targetIndex).1 = index := by
        exact congrArg Subtype.val hpositive
      rw [← input.sourceSuccScheduleRealTimesMeasurableEquiv_succ times
          targetIndex,
        input.sourceSuccScheduleRealTimesMeasurableEquiv_apply,
        input.sourceSuccIndexOrderIso_succ,
        input.definition75AtomLayerLowerTime_inheritedTargetSchedule_atomAt,
        input.definition75AtomLayerUpperTime_inheritedTargetSchedule_atomAt,
        hsourceIndex] at htargetBand
      exact htargetBand

/-- The source's universally guarded original lower endpoint is exactly the
head lower endpoint after splitting off the zero coordinate. -/
theorem source_firstLowerBound_iff_head
    (tMin : ℝ)
    (times : Definition73RealAtomTimes source.incidence) :
    (∀ index : Fin source.incidence.atomCount, index.1 = 0 →
      tMin ≤ times (input.schedule.atomAt index)) ↔
      tMin ≤ (input.realAtomTimesHeadTailMeasurableEquiv times).1 := by
  constructor
  · intro hfirst
    rw [input.realAtomTimesHeadTailMeasurableEquiv_fst,
      input.currentAtom_eq_atomAt]
    exact hfirst input.index input.index_zero
  · intro hhead index hzero
    have hindex : index = input.index := by
      apply Fin.ext
      exact hzero.trans input.index_zero.symm
    subst index
    simpa only [input.realAtomTimesHeadTailMeasurableEquiv_fst,
      input.currentAtom_eq_atomAt] using hhead

/-! ## Exact closed-domain image -/

/-- The literal head--tail target set for one smallest-O induction step. -/
def headTailClosedScheduleTimeDomain
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    Set (ℝ × Definition73RealAtomTimes (target).incidence) :=
  {pair |
    pair.1 ∈ definition75ClosedInductionTimeWindow source.layers tau
        input.currentAtom tMin ∧
      pair.2 ∈ definition75ClosedScheduleTimeDomain
        input.inheritedTargetSchedule (target).layers tau pair.1}

@[simp]
theorem mem_headTailClosedScheduleTimeDomain_iff
    {tau : PositiveLayerWidth} {tMin : ℝ}
    {pair : ℝ × Definition73RealAtomTimes (target).incidence} :
    pair ∈ input.headTailClosedScheduleTimeDomain tau tMin ↔
      pair.1 ∈ definition75ClosedInductionTimeWindow source.layers tau
          input.currentAtom tMin ∧
        pair.2 ∈ definition75ClosedScheduleTimeDomain
          input.inheritedTargetSchedule (target).layers tau pair.1 :=
  Iff.rfl

/-- Exact pointwise transport of the complete source closed schedule-time
domain.  Both layer bands and every chronological inequality are retained. -/
theorem mem_definition75ClosedScheduleTimeDomain_iff_headTail
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (times : Definition73RealAtomTimes source.incidence) :
    times ∈ definition75ClosedScheduleTimeDomain input.schedule source.layers
        tau tMin ↔
      input.realAtomTimesHeadTailMeasurableEquiv times ∈
        input.headTailClosedScheduleTimeDomain tau tMin := by
  rw [RawIncidence.mem_definition75ClosedScheduleTimeDomain_iff_monotone]
  rw [input.mem_headTailClosedScheduleTimeDomain_iff]
  rw [RawIncidence.mem_definition75ClosedScheduleTimeDomain_iff_monotone]
  have hbands := input.source_closedLayerBands_iff_head_target tau times
  have hfirst := input.source_firstLowerBound_iff_head tMin times
  have hmonotone := input.monotone_sourceSchedule_iff_head_targetSchedule times
  simp only [definition75ScheduleRealTimesMeasurableEquiv_apply] at hbands hfirst hmonotone ⊢
  rw [hbands, hfirst, hmonotone]
  rw [mem_definition75ClosedInductionTimeWindow_iff]
  simp only [Set.mem_Icc]
  tauto

/-- Preimage form of the exact closed-domain reindexing. -/
theorem realAtomTimesHeadTailMeasurableEquiv_preimage_closedDomain
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    input.realAtomTimesHeadTailMeasurableEquiv ⁻¹'
        input.headTailClosedScheduleTimeDomain tau tMin =
      definition75ClosedScheduleTimeDomain input.schedule source.layers tau
        tMin := by
  ext times
  exact (input.mem_definition75ClosedScheduleTimeDomain_iff_headTail
    tau tMin times).symm

/-- Inverse-preimage form on the product carrier.  This orientation makes
measurability of the exact target domain immediate from the source domain. -/
theorem headTailClosedScheduleTimeDomain_eq_symm_preimage
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    input.headTailClosedScheduleTimeDomain tau tMin =
      input.realAtomTimesHeadTailMeasurableEquiv.symm ⁻¹'
        definition75ClosedScheduleTimeDomain input.schedule source.layers tau
          tMin := by
  ext pair
  have h := input.mem_definition75ClosedScheduleTimeDomain_iff_headTail
    tau tMin (input.realAtomTimesHeadTailMeasurableEquiv.symm pair)
  simpa only [MeasurableEquiv.apply_symm_apply, Set.mem_preimage] using h.symm

/-- The reindexed head--tail closed domain is Borel measurable in the exact
product carrier. -/
theorem measurableSet_headTailClosedScheduleTimeDomain
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    MeasurableSet (input.headTailClosedScheduleTimeDomain tau tMin) := by
  rw [input.headTailClosedScheduleTimeDomain_eq_symm_preimage tau tMin]
  exact
    (RawIncidence.measurableSet_definition75ClosedScheduleTimeDomain
      input.schedule source.layers tau tMin).preimage
        input.realAtomTimesHeadTailMeasurableEquiv.symm.measurable

/-- The exact head--tail map preserves the real time volume restricted to
the complete closed schedule domain, including its head-dependent tail. -/
theorem measurePreserving_realAtomTimesHeadTailMeasurableEquiv_closedDomain
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    MeasurePreserving input.realAtomTimesHeadTailMeasurableEquiv
      ((definition73RealAtomTimeLebesgueVolume source.incidence).restrict
        (definition75ClosedScheduleTimeDomain input.schedule source.layers
          tau tMin))
      (((volume : Measure ℝ).prod
        (definition73RealAtomTimeLebesgueVolume (target).incidence)).restrict
          (input.headTailClosedScheduleTimeDomain tau tMin)) := by
  simpa only [input.realAtomTimesHeadTailMeasurableEquiv_preimage_closedDomain
    tau tMin] using
    input.measurePreserving_realAtomTimesHeadTailMeasurableEquiv.restrict_preimage
      (input.measurableSet_headTailClosedScheduleTimeDomain tau tMin)

/-- Exact nonnegative change of variables on the closed time domain. The
measurable equivalence makes an integrand-measurability premise unnecessary. -/
theorem lintegral_closedDomain_eq_headTail
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (F : ℝ × Definition73RealAtomTimes (target).incidence → ℝ≥0∞) :
    ∫⁻ times in definition75ClosedScheduleTimeDomain input.schedule
        source.layers tau tMin,
      F (input.realAtomTimesHeadTailMeasurableEquiv times)
        ∂definition73RealAtomTimeLebesgueVolume source.incidence =
      ∫⁻ pair in input.headTailClosedScheduleTimeDomain tau tMin, F pair
        ∂((volume : Measure ℝ).prod
          (definition73RealAtomTimeLebesgueVolume (target).incidence)) := by
  exact (input.measurePreserving_realAtomTimesHeadTailMeasurableEquiv_closedDomain
    tau tMin).lintegral_comp_emb
      input.realAtomTimesHeadTailMeasurableEquiv.measurableEmbedding F

/-- Tonelli on the exact nonrectangular head--tail domain: the target's
chronological lower bound is the actual removed atom's time. This is a pure
Lebesgue-time identity and does not discharge the paper's singular kernels. -/
theorem lintegral_closedDomain_eq_iterated
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (F : ℝ × Definition73RealAtomTimes (target).incidence → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ times in definition75ClosedScheduleTimeDomain input.schedule
        source.layers tau tMin,
      F (input.realAtomTimesHeadTailMeasurableEquiv times)
        ∂definition73RealAtomTimeLebesgueVolume source.incidence =
      ∫⁻ head in definition75ClosedInductionTimeWindow source.layers tau
          input.currentAtom tMin,
        ∫⁻ tail in definition75ClosedScheduleTimeDomain
            input.inheritedTargetSchedule (target).layers tau head,
          F (head, tail)
            ∂definition73RealAtomTimeLebesgueVolume (target).incidence := by
  rw [input.lintegral_closedDomain_eq_headTail tau tMin F]
  rw [← lintegral_indicator
    (input.measurableSet_headTailClosedScheduleTimeDomain tau tMin)]
  rw [lintegral_prod _
    (hF.indicator
      (input.measurableSet_headTailClosedScheduleTimeDomain tau tMin)).aemeasurable]
  rw [← lintegral_indicator
    (measurableSet_definition75ClosedInductionTimeWindow
      source.layers tau input.currentAtom tMin)]
  apply lintegral_congr
  intro head
  by_cases hhead : head ∈ definition75ClosedInductionTimeWindow
      source.layers tau input.currentAtom tMin
  · rw [Set.indicator_of_mem hhead]
    rw [← lintegral_indicator
      (RawIncidence.measurableSet_definition75ClosedScheduleTimeDomain
        input.inheritedTargetSchedule (target).layers tau head)]
    apply lintegral_congr
    intro tail
    by_cases htail : tail ∈ definition75ClosedScheduleTimeDomain
        input.inheritedTargetSchedule (target).layers tau head
    · simp only [Set.indicator_of_mem htail,
        Set.indicator_of_mem (show (head, tail) ∈
          input.headTailClosedScheduleTimeDomain tau tMin from ⟨hhead, htail⟩)]
    · have hpair : (head, tail) ∉
          input.headTailClosedScheduleTimeDomain tau tMin := fun h ↦ htail h.2
      simp only [Set.indicator_of_notMem hpair, Set.indicator_of_notMem htail]
  · rw [Set.indicator_of_notMem hhead]
    have hzero : (fun tail : Definition73RealAtomTimes (target).incidence ↦
        (input.headTailClosedScheduleTimeDomain tau tMin).indicator F
          (head, tail)) = 0 := by
      funext tail
      exact Set.indicator_of_notMem
        (show (head, tail) ∉ input.headTailClosedScheduleTimeDomain tau tMin
          from fun h ↦ hhead h.1) F
    rw [hzero]
    exact lintegral_zero

end Definition75SmallestOAtomRemovalInput

end

end Boltzmann.Molecule
