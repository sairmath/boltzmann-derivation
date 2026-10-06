module

public import Boltzmann.Molecule.Definition75SmallestOAtomInheritedSchedule

/-!
# Proposition 7.5: real-time reindexing after the smallest O-atom deletion

Locked source: arXiv:2408.07818v3, Proposition 7.5, proof part 3,
printed pages 65--67.

This module splits the literal real atom-time tuple at the
zero-coordinate atom deleted in C687.  The first output coordinate is the
removed atom's time, and the second output block is indexed by the actual
atoms of the canonical deletion target through C687's inherited schedule.
The construction is an explicit measurable equivalence and preserves the
exact finite-product Lebesgue volume.

This file is deliberately restricted to the smallest-O branch.  It does not
construct or identify a collision-atom deletion, transport a chronological
or layered time domain, compare phase variables or trajectory indicators,
prove equations (7.13)/(7.15), or prove Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory

noncomputable section

namespace Definition75SmallestOAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestOAtomRemovalInput source)

local notation "target" => input.deletionResult.target
local notation "deletion" => input.deletionResult.deletion

/-- The exact cast from a successor-sized target index carrier to the source
index carrier.  C687 proves the required non-truncated count equality. -/
def sourceSuccIndexOrderIso :
    Fin ((target).incidence.atomCount + 1) ≃o
      Fin source.incidence.atomCount :=
  Fin.castOrderIso input.deletionTarget_atomCount_add_one

/-- The zero coordinate of the successor presentation is the literal source
index stored by the smallest-atom input. -/
@[simp]
theorem sourceSuccIndexOrderIso_zero :
    input.sourceSuccIndexOrderIso 0 = input.index := by
  apply Fin.ext
  change (0 : ℕ) = input.index.1
  exact input.index_zero.symm

/-- Every successor coordinate is exactly C687's positive source index. -/
@[simp]
theorem sourceSuccIndexOrderIso_succ
    (index : Fin (target).incidence.atomCount) :
    input.sourceSuccIndexOrderIso index.succ =
      (input.positiveSourceIndexOrderIso index).1 := by
  apply Fin.ext
  change index.1 + 1 = index.1 + 1
  rfl

/-- Source atom times in a successor-sized schedule chart whose coordinate
zero is the removed atom and whose successor coordinates are the target
schedule coordinates. -/
def sourceSuccScheduleRealTimesMeasurableEquiv :
    Definition73RealAtomTimes source.incidence ≃ᵐ
      (Fin ((target).incidence.atomCount + 1) → ℝ) :=
  (definition75ScheduleRealTimesMeasurableEquiv input.schedule).trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : Fin source.incidence.atomCount ↦ ℝ)
      input.sourceSuccIndexOrderIso.toEquiv).symm

/-- The successor schedule chart reads the exact source atom selected by the
count cast and the original source schedule. -/
@[simp]
theorem sourceSuccScheduleRealTimesMeasurableEquiv_apply
    (times : Definition73RealAtomTimes source.incidence)
    (index : Fin ((target).incidence.atomCount + 1)) :
    input.sourceSuccScheduleRealTimesMeasurableEquiv times index =
      times (input.schedule.atomAt
        (input.sourceSuccIndexOrderIso index)) := by
  rfl

/-- Split source real atom times into the removed current time and the exact
target real atom-time tuple.  The target block is reindexed by C687's
inherited target schedule, rather than identified through cardinality. -/
def realAtomTimesHeadTailMeasurableEquiv :
    Definition73RealAtomTimes source.incidence ≃ᵐ
      ℝ × Definition73RealAtomTimes (target).incidence :=
  input.sourceSuccScheduleRealTimesMeasurableEquiv.trans
    ((MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin ((target).incidence.atomCount + 1) ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (definition75ScheduleRealTimesMeasurableEquiv
          input.inheritedTargetSchedule).symm))

/-- The head coordinate is literally the removed atom's source time. -/
@[simp]
theorem realAtomTimesHeadTailMeasurableEquiv_fst
    (times : Definition73RealAtomTimes source.incidence) :
    (input.realAtomTimesHeadTailMeasurableEquiv times).1 =
      times input.currentAtom := by
  change input.sourceSuccScheduleRealTimesMeasurableEquiv times 0 = _
  rw [input.sourceSuccScheduleRealTimesMeasurableEquiv_apply,
    input.sourceSuccIndexOrderIso_zero]
  rfl

/-- A target time coordinate reads the time of its exact retained source
preimage under the deletion's atom equivalence. -/
@[simp]
theorem realAtomTimesHeadTailMeasurableEquiv_snd
    (times : Definition73RealAtomTimes source.incidence)
    (atom : (target).incidence.Atom) :
    (input.realAtomTimesHeadTailMeasurableEquiv times).2 atom =
      times ((deletion).atomEquiv.symm atom).1 := by
  simp only [realAtomTimesHeadTailMeasurableEquiv,
    MeasurableEquiv.trans_apply]
  change (definition75ScheduleRealTimesMeasurableEquiv
      input.inheritedTargetSchedule).symm
        ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin ((target).incidence.atomCount + 1) ↦ ℝ) 0)
          (input.sourceSuccScheduleRealTimesMeasurableEquiv times)).2 atom = _
  rw [definition75ScheduleRealTimesMeasurableEquiv_symm_apply,
    MeasurableEquiv.piFinSuccAbove_apply,
    Fin.insertNthEquiv_symm_apply]
  change Fin.removeNth 0
      (input.sourceSuccScheduleRealTimesMeasurableEquiv times)
      (input.inheritedTargetSchedule.indexOf atom) = _
  rw [Fin.removeNth_apply, Fin.zero_succAbove]
  rw [input.sourceSuccScheduleRealTimesMeasurableEquiv_apply,
    input.sourceSuccIndexOrderIso_succ]
  have hatom := input.atomEquiv_symm_inheritedTargetSchedule_atomAt
    (input.inheritedTargetSchedule.indexOf atom)
  simpa only [input.inheritedTargetSchedule.atomAt_indexOf] using
    congrArg times hatom.symm

/-- Reassembling a head-tail tuple writes the head into the removed source
atom coordinate. -/
@[simp]
theorem realAtomTimesHeadTailMeasurableEquiv_symm_currentAtom
    (head : ℝ)
    (tail : Definition73RealAtomTimes (target).incidence) :
    input.realAtomTimesHeadTailMeasurableEquiv.symm (head, tail)
        input.currentAtom = head := by
  have hroundtrip := congrArg Prod.fst
    (input.realAtomTimesHeadTailMeasurableEquiv.apply_symm_apply (head, tail))
  simpa only [input.realAtomTimesHeadTailMeasurableEquiv_fst] using hroundtrip

/-- Reassembling a head-tail tuple writes every target coordinate into its
exact retained source atom coordinate. -/
@[simp]
theorem realAtomTimesHeadTailMeasurableEquiv_symm_retainedAtom
    (head : ℝ)
    (tail : Definition73RealAtomTimes (target).incidence)
    (atom : RetainedODeletionAtom (deletion).site) :
    input.realAtomTimesHeadTailMeasurableEquiv.symm (head, tail) atom.1 =
      tail ((deletion).atomEquiv atom) := by
  have hroundtrip := congrArg
    (fun pair : ℝ × Definition73RealAtomTimes (target).incidence ↦
      pair.2 ((deletion).atomEquiv atom))
    (input.realAtomTimesHeadTailMeasurableEquiv.apply_symm_apply (head, tail))
  simpa only [input.realAtomTimesHeadTailMeasurableEquiv_snd,
    Equiv.symm_apply_apply] using hroundtrip

/-- The exact source-to-head-tail coordinate change has Jacobian one for the
paper's literal real atom-time Lebesgue volume. -/
theorem measurePreserving_realAtomTimesHeadTailMeasurableEquiv :
    MeasurePreserving input.realAtomTimesHeadTailMeasurableEquiv
      (definition73RealAtomTimeLebesgueVolume source.incidence)
      ((volume : Measure ℝ).prod
        (definition73RealAtomTimeLebesgueVolume (target).incidence)) := by
  have hsource :=
    measurePreserving_definition75ScheduleRealTimesMeasurableEquiv
      input.schedule
  have hcast :=
    (volume_measurePreserving_piCongrLeft
      (fun _ : Fin source.incidence.atomCount ↦ ℝ)
      input.sourceSuccIndexOrderIso.toEquiv).symm
  have hsplit :=
    volume_preserving_piFinSuccAbove
      (fun _ : Fin ((target).incidence.atomCount + 1) ↦ ℝ) 0
  have htarget := MeasurePreserving.prod
    (MeasurePreserving.id (volume : Measure ℝ))
    (measurePreserving_definition75ScheduleRealTimesMeasurableEquiv
      input.inheritedTargetSchedule).symm
  refine (htarget.comp (hsplit.comp (hcast.comp hsource))).congr
    input.realAtomTimesHeadTailMeasurableEquiv.measurable ?_
  exact Filter.Eventually.of_forall (fun _ ↦ rfl)

end Definition75SmallestOAtomRemovalInput

end

end Boltzmann.Molecule
