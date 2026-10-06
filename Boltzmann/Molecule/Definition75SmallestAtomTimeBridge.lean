module

public import Boltzmann.Molecule.Definition75SmallestAtomStructuralBridge
public import Boltzmann.Molecule.Definition75SmallestOAtomClosedTimeDomainReindex

/-!
# Proposition 7.5: original-source times for a kind-neutral smallest atom

Locked source: arXiv:2408.07818v3, Proposition 7.5, proof part 3,
printed pages 65--67.

This module lifts the smallest-O time-coordinate results through
the exact structural retag bridge. The source time tuple is indexed by the
original molecule's atoms. The head is the removed original atom's time;
every tail coordinate comes from the exact retained original atom. Explicit
equalities record the unchanged schedule chart, Lebesgue time volume, and
closed schedule domain under the kind-only retag.

The resulting change of variables and head-dependent Tonelli formula apply
to either original C/O kind. They concern only literal Lebesgue time and
retain closed endpoints. The original removed kind stays in `removedKind`;
the deletion certificate remains on the retagged source. No collision or
overlap kernel, strict-endpoint replacement, trajectory indicator, equation
(7.15), or Proposition 7.5 conclusion is transported here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set RawIncidence
open scoped ENNReal

noncomputable section

namespace Definition75SmallestAtomRemovalInput

variable {source : MoleculeData}
  (input : Definition75SmallestAtomRemovalInput source)

/-- Kind retagging leaves the full measurable schedule chart literal. -/
theorem retaggedSchedule_realTimesMeasurableEquiv_eq :
    definition75ScheduleRealTimesMeasurableEquiv input.retaggedSchedule =
      definition75ScheduleRealTimesMeasurableEquiv input.schedule :=
  rfl

/-- The retagged source has exactly the original real atom-time volume. -/
theorem retaggedSource_realAtomTimeLebesgueVolume_eq :
    definition73RealAtomTimeLebesgueVolume input.retaggedSource.incidence =
      definition73RealAtomTimeLebesgueVolume source.incidence :=
  rfl

/-- Closed layer bands, first-time bounds, and adjacent chronological
inequalities are all unchanged by retagging the smallest atom's kind. -/
theorem retaggedSource_closedScheduleTimeDomain_eq
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    definition75ClosedScheduleTimeDomain input.retaggedSchedule
        input.retaggedSource.layers tau tMin =
      definition75ClosedScheduleTimeDomain input.schedule source.layers
        tau tMin :=
  rfl

/-- Exact original-source time coordinates: the removed head and the
actual canonical target atom-time tuple. -/
def realAtomTimesHeadTailMeasurableEquiv :
    Definition73RealAtomTimes source.incidence ≃ᵐ
      ℝ × Definition73RealAtomTimes input.deletionTarget.incidence :=
  input.toRetaggedSmallestOAtomRemovalInput.realAtomTimesHeadTailMeasurableEquiv

/-- The head reads the time of the removed original source atom. -/
@[simp] theorem realAtomTimesHeadTailMeasurableEquiv_fst
    (times : Definition73RealAtomTimes source.incidence) :
    (input.realAtomTimesHeadTailMeasurableEquiv times).1 =
      times input.currentAtom :=
  input.toRetaggedSmallestOAtomRemovalInput.realAtomTimesHeadTailMeasurableEquiv_fst
    times

/-- Each target coordinate reads its exact retained original source atom. -/
@[simp] theorem realAtomTimesHeadTailMeasurableEquiv_snd
    (times : Definition73RealAtomTimes source.incidence)
    (atom : input.deletionTarget.incidence.Atom) :
    (input.realAtomTimesHeadTailMeasurableEquiv times).2 atom =
      times (input.retainedAtomEquiv.symm atom).1 :=
  input.toRetaggedSmallestOAtomRemovalInput.realAtomTimesHeadTailMeasurableEquiv_snd
    times atom

/-- The inverse chart writes the head into the removed original atom. -/
@[simp] theorem realAtomTimesHeadTailMeasurableEquiv_symm_currentAtom
    (head : ℝ)
    (tail : Definition73RealAtomTimes input.deletionTarget.incidence) :
    input.realAtomTimesHeadTailMeasurableEquiv.symm (head, tail)
        input.currentAtom = head :=
  input.toRetaggedSmallestOAtomRemovalInput.realAtomTimesHeadTailMeasurableEquiv_symm_currentAtom
    head tail

/-- The inverse chart writes each target time at its corresponding original
retained atom, using the explicit original-to-target equivalence. -/
@[simp] theorem realAtomTimesHeadTailMeasurableEquiv_symm_retainedAtom
    (head : ℝ)
    (tail : Definition73RealAtomTimes input.deletionTarget.incidence)
    (atom : {atom : source.incidence.Atom // atom ≠ input.currentAtom}) :
    input.realAtomTimesHeadTailMeasurableEquiv.symm (head, tail) atom.1 =
      tail (input.retainedAtomEquiv atom) :=
  input.toRetaggedSmallestOAtomRemovalInput.realAtomTimesHeadTailMeasurableEquiv_symm_retainedAtom
    head tail (input.retainedAtom atom.1 atom.2)

/-- The original-source head-tail chart preserves literal real time volume,
with one Lebesgue head coordinate and the actual target time volume. -/
theorem measurePreserving_realAtomTimesHeadTailMeasurableEquiv :
    MeasurePreserving input.realAtomTimesHeadTailMeasurableEquiv
      (definition73RealAtomTimeLebesgueVolume source.incidence)
      ((volume : Measure ℝ).prod
        (definition73RealAtomTimeLebesgueVolume input.deletionTarget.incidence)) :=
  input.toRetaggedSmallestOAtomRemovalInput.measurePreserving_realAtomTimesHeadTailMeasurableEquiv

/-- The exact image of the original closed schedule domain. The retained
target schedule starts at the actual head time. -/
def headTailClosedScheduleTimeDomain
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    Set (ℝ × Definition73RealAtomTimes input.deletionTarget.incidence) :=
  {pair |
    pair.1 ∈ definition75ClosedInductionTimeWindow source.layers tau
        input.currentAtom tMin ∧
      pair.2 ∈ definition75ClosedScheduleTimeDomain
        input.inheritedTargetSchedule input.deletionTarget.layers tau pair.1}

/-- The kind-only retag preserves both the original head window and the
head-dependent inherited target domain exactly. -/
theorem retaggedSource_headTailClosedScheduleTimeDomain_eq
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    input.toRetaggedSmallestOAtomRemovalInput.headTailClosedScheduleTimeDomain tau tMin =
      input.headTailClosedScheduleTimeDomain tau tMin :=
  rfl

/-- Pointwise equivalence of the full original source closed domain with
the head-dependent domain on the actual target atom carrier. -/
theorem mem_definition75ClosedScheduleTimeDomain_iff_headTail
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (times : Definition73RealAtomTimes source.incidence) :
    times ∈ definition75ClosedScheduleTimeDomain input.schedule source.layers
        tau tMin ↔
      input.realAtomTimesHeadTailMeasurableEquiv times ∈
        input.headTailClosedScheduleTimeDomain tau tMin :=
  input.toRetaggedSmallestOAtomRemovalInput.mem_definition75ClosedScheduleTimeDomain_iff_headTail
    tau tMin times

/-- The head-dependent image of the original closed time domain is Borel. -/
theorem measurableSet_headTailClosedScheduleTimeDomain
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    MeasurableSet (input.headTailClosedScheduleTimeDomain tau tMin) :=
  input.toRetaggedSmallestOAtomRemovalInput.measurableSet_headTailClosedScheduleTimeDomain
    tau tMin

/-- Exact measure preservation after restricting the original time volume
to the full closed schedule domain. -/
theorem measurePreserving_realAtomTimesHeadTailMeasurableEquiv_closedDomain
    (tau : PositiveLayerWidth) (tMin : ℝ) :
    MeasurePreserving input.realAtomTimesHeadTailMeasurableEquiv
      ((definition73RealAtomTimeLebesgueVolume source.incidence).restrict
        (definition75ClosedScheduleTimeDomain input.schedule source.layers
          tau tMin))
      (((volume : Measure ℝ).prod
        (definition73RealAtomTimeLebesgueVolume
          input.deletionTarget.incidence)).restrict
        (input.headTailClosedScheduleTimeDomain tau tMin)) :=
  input.toRetaggedSmallestOAtomRemovalInput.measurePreserving_realAtomTimesHeadTailMeasurableEquiv_closedDomain
    tau tMin

/-- Head-dependent Tonelli for the exact original-source closed time domain.
The tail lower endpoint is the removed atom's time for either original kind. -/
theorem lintegral_closedDomain_eq_iterated
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (F : ℝ × Definition73RealAtomTimes input.deletionTarget.incidence → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ times in definition75ClosedScheduleTimeDomain input.schedule
        source.layers tau tMin,
      F (input.realAtomTimesHeadTailMeasurableEquiv times)
        ∂definition73RealAtomTimeLebesgueVolume source.incidence =
      ∫⁻ head in definition75ClosedInductionTimeWindow source.layers tau
          input.currentAtom tMin,
        ∫⁻ tail in definition75ClosedScheduleTimeDomain
            input.inheritedTargetSchedule input.deletionTarget.layers tau head,
          F (head, tail)
            ∂definition73RealAtomTimeLebesgueVolume input.deletionTarget.incidence :=
  input.toRetaggedSmallestOAtomRemovalInput.lintegral_closedDomain_eq_iterated
    tau tMin F hF

/-- Original-integrand form of the closed-domain Tonelli formula. The
iterated side reconstructs every literal original source atom time through
the inverse head-tail chart before evaluating the same integrand. -/
theorem lintegral_source_closedDomain_eq_iterated
    (tau : PositiveLayerWidth) (tMin : ℝ)
    (G : Definition73RealAtomTimes source.incidence → ℝ≥0∞)
    (hG : Measurable G) :
    ∫⁻ times in definition75ClosedScheduleTimeDomain input.schedule
        source.layers tau tMin,
      G times ∂definition73RealAtomTimeLebesgueVolume source.incidence =
      ∫⁻ head in definition75ClosedInductionTimeWindow source.layers tau
          input.currentAtom tMin,
        ∫⁻ tail in definition75ClosedScheduleTimeDomain
            input.inheritedTargetSchedule input.deletionTarget.layers tau head,
          G (input.realAtomTimesHeadTailMeasurableEquiv.symm (head, tail))
            ∂definition73RealAtomTimeLebesgueVolume input.deletionTarget.incidence := by
  have h := input.lintegral_closedDomain_eq_iterated tau tMin
    (fun pair ↦ G (input.realAtomTimesHeadTailMeasurableEquiv.symm pair))
    (hG.comp input.realAtomTimesHeadTailMeasurableEquiv.symm.measurable)
  simpa only [MeasurableEquiv.symm_apply_apply] using h

end Definition75SmallestAtomRemovalInput

end

end Boltzmann.Molecule
