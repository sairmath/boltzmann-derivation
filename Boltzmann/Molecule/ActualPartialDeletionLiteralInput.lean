module

public import Boltzmann.Molecule.ActualODeletionPrefix
public import Boltzmann.Molecule.Definition73ODeletionLiteralIntegral
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# Literal (7.8) domination after an actual partial O-deletion prefix

Definition 8.10 permits a finite deletion prefix to stop with O atoms still
present. Compose the actual one-step normalized labeling and admissible
initial-link factor transports on that existing prefix. Fullness and the
lowest layer are derived from its genuine surgeries, rather than supplied
as target alignment hypotheses.

The final inequality follows by induction from the proved one-step literal
(7.8) inequality. It retains the printed input, its original time domain,
minus shifts, density and initial-link factors, every empty bottom end,
and the original real epsilon prefactor. Schedules and presentations on
both endpoints are arbitrary; the zero prefix uses actual construction
choice independence. There is no terminal all-C assumption, arbitrary
observable-descent hypothesis, or per-step measure-law premise.

This is the regular-only full-molecule lower-integral input for the actual
deletion/splitting/CutTree consumer. It does not drop an arbitrary event
depending on deleted clocks or identify unrestricted Delta/physical Q_M.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ODeletionPrefix

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} {d : ℕ}

/-- The exact original layer interval survives every actual deletion. -/
theorem bounds_eq (trace : ODeletionPrefix source target) :
    source.layers.bounds = target.layers.bounds := by
  induction trace with
  | done _ _ => rfl
  | step first _ ih => exact first.bounds_eq.trans ih

/-- Fullness is inherited through the actual surgeries; O atoms may remain. -/
theorem target_isFull (trace : ODeletionPrefix source target)
    (hfull : source.IsFull) : target.IsFull := by
  induction trace with
  | done _ _ => exact hfull
  | step first _ ih => exact ih (first.target_isFull hfull)

/-- Compose the genuine one-step normalized particle labelings, without
choosing a new labeling or postulating endpoint agreement. -/
def transportNormalizedLineLabeling :
    {source target : MoleculeData} → (trace : ODeletionPrefix source target) →
      NormalizedLineLabeling source.incidence → NormalizedLineLabeling target.incidence
  | _, _, .done _ _, labels => labels
  | _, _, .step first rest, labels =>
      rest.transportNormalizedLineLabeling
        (first.definition73TransportNormalizedLineLabeling labels)

/-- Compose the proved exact one-step initial-link transports, including
the original factor's chosen values on separation-equals-epsilon boundaries. -/
def definition73TransportAdmissibleInitialLinkFactor :
    {source target : MoleculeData} → (trace : ODeletionPrefix source target) →
      (labels : NormalizedLineLabeling source.incidence) → (epsilon : ℝ) →
      AdmissibleInitialLinkFactor (d := d) trace.source_wellFormed labels epsilon →
      AdmissibleInitialLinkFactor (d := d) trace.target_wellFormed
        (trace.transportNormalizedLineLabeling labels) epsilon
  | _, _, .done _ _, _, _, factor => factor
  | _, _, .step first rest, labels, epsilon, factor =>
      rest.definition73TransportAdmissibleInitialLinkFactor
        (first.definition73TransportNormalizedLineLabeling labels) epsilon
        (first.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor)

/-- Any actual finite deletion prefix satisfies the literal (7.8)
lower-integral comparison, even when its target still has O atoms.
The exact target input is constructed, and intermediate source laws come
from the proved one-step theorem, not from caller-supplied compatibility. -/
theorem definition73FullRegularAssociatedLIntegral_literalEquation78_le
    (trace : ODeletionPrefix source target) (hfull : source.IsFull)
    (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d) (epsilon : ℝ)
    (factor : AdmissibleInitialLinkFactor (d := d) trace.source_wellFormed labels epsilon)
    (sourceSchedule : source.incidence.Definition73AtomLinearization)
    (targetSchedule : target.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (targetPresentations : target.incidence.Definition73AtomBranchPresentationFamily) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
      trace.source_wellFormed.linePathWellFormed sourcePresentations epsilon
      (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull lowest labels tau fA factor) input)) ≤
    targetSchedule.definition73FullRegularAssociatedLIntegral (trace.target_isFull hfull)
      trace.target_wellFormed.linePathWellFormed targetPresentations epsilon
      (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input (trace.target_isFull hfull)
          (by simpa only [← trace.bounds_eq] using lowest)
          (trace.transportNormalizedLineLabeling labels) tau fA
          (trace.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor)) input)) := by
  induction trace with
  | done data wellFormed =>
      have measureEquality :
          sourceSchedule.definition73FullRegularAssociatedMeasure (d := d) hfull
            wellFormed.linePathWellFormed sourcePresentations epsilon =
          targetSchedule.definition73FullRegularAssociatedMeasure hfull
            wellFormed.linePathWellFormed targetPresentations epsilon := by
        apply MeasurableEquiv.map_measurableEquiv_injective
          (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull)
        rw [sourceSchedule.definition73FullRegularAssociatedMeasure_map_allEdge,
          targetSchedule.definition73FullRegularAssociatedMeasure_map_allEdge]
        exact sourceSchedule.definition73ScheduledRegularJointMeasure_eq_of_choices
          targetSchedule wellFormed.linePathWellFormed
          sourcePresentations targetPresentations epsilon
      change sourceSchedule.definition73FullRegularAssociatedLIntegral hfull
          wellFormed.linePathWellFormed sourcePresentations epsilon
          (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input hfull lowest labels tau fA factor) input)) ≤
        targetSchedule.definition73FullRegularAssociatedLIntegral hfull
          wellFormed.linePathWellFormed targetPresentations epsilon
          (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input hfull lowest labels tau fA factor) input))
      unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
      rw [measureEquality]
  | step first rest ih =>
      let middleSchedule := first.targetWellFormed.parentAcyclic.definition73AtomLinearization
      let middlePresentations := first.targetWellFormed.definition73AtomBranchPresentationFamily
      have firstBound := first.definition73FullRegularAssociatedLIntegral_literalEquation78_le
        hfull lowest labels tau fA epsilon factor sourceSchedule middleSchedule
        sourcePresentations middlePresentations
      have restBound := ih
        (hfull := first.target_isFull hfull)
        (lowest := by simpa only [← first.bounds_eq] using lowest)
        (labels := first.definition73TransportNormalizedLineLabeling labels)
        (factor := first.definition73TransportAdmissibleInitialLinkFactor labels epsilon factor)
        (sourceSchedule := middleSchedule) (targetSchedule := targetSchedule)
        (sourcePresentations := middlePresentations) (targetPresentations := targetPresentations)
      exact firstBound.trans restBound

end

end Boltzmann.Molecule.ODeletionPrefix
