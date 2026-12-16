module

public import Boltzmann.Molecule.Definition73FullRegularAssociatedMeasure
public import Boltzmann.Molecule.Definition73FixedEventTimeNullity

/-!
# Time-event measure on the actual original regular associated carrier

Locked source: arXiv:2408.07818v3, equations (7.5)--(7.6), Proposition 7.5
and Remark 7.6, printed pages 64--67. The actual independent regular
associated measure assigns a measurable time event precisely the ordinary
bottom volume of its COMPLETE regular-extension event. Both inverse charts
retain every real time coordinate, so the original-carrier Tonelli formula
and the actual zero-or-one residual fiber mass prove this equality.

In particular fixed and countably many prescribed event times are null for
this actual singular associated measure, by the independently proved bottom
clock argument. This is not ambient time-nullity pulled through a Dirac
measure, a physical-indicator identification, or an appeal to Remark 7.6.
Fullness, all bottom ends, all real times and diameters, natural dimensions
and possible infinite event measures are retained. No epsilon factor or
total-order restriction is inserted into the measure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RawIncidence.Definition73AtomLinearization

variable {M : RawIncidence} {d : ℕ}

attribute [local instance 2000] Fintype.ofFinite

/-- Exact time-event mass of the actual regular associated measure on the
original full-star phase and all-real-time carrier, without totalization. -/
theorem definition73FullRegularAssociatedMeasure_apply_time
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (timeSet : Set (Definition73RealAtomTimes M)) (htimeSet : MeasurableSet timeSet) :
    schedule.definition73FullRegularAssociatedMeasure (d := d)
        hfull hpath presentations epsilon (Prod.snd ⁻¹' timeSet) =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d M))
        (definition73RegularTimeExtensionBottomSet presentations epsilon timeSet) := by
  have hsource : MeasurableSet
      ((Prod.snd : Definition73RealAssociatedVariables d M →
        Definition73RealAtomTimes M) ⁻¹' timeSet) :=
    htimeSet.preimage measurable_snd
  have houtputs : MeasurableSet
      ((fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
        fun atom ↦ (outputs atom).2) ⁻¹' timeSet) := by
    apply htimeSet.preimage
    fun_prop
  have hbottom := schedule.measurableSet_definition73RegularTimeExtensionBottomSet
    (d := d) hpath presentations epsilon timeSet htimeSet
  have hQ : Measurable ((Prod.snd ⁻¹' timeSet).indicator
      (1 : Definition73RealAssociatedVariables d M → ℝ≥0∞)) :=
    measurable_const.indicator hsource
  rw [← lintegral_indicator_one hsource]
  rw [schedule.lintegral_definition73FullRegularAssociatedMeasure
    hfull hpath presentations epsilon hQ]
  have hinner : ∀ bottom : Definition73BottomEndPhaseConfiguration d M,
      (∫⁻ outputs,
        (Prod.snd ⁻¹' timeSet).indicator (1 : Definition73RealAssociatedVariables d M → ℝ≥0∞)
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
            ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
              (bottom, outputs)))
        ∂definition73FixedBottomResidualDiracMeasure hpath presentations epsilon bottom) =
      (definition73RegularTimeExtensionBottomSet presentations epsilon timeSet).indicator
        (1 : Definition73BottomEndPhaseConfiguration d M → ℝ≥0∞) bottom := by
    intro bottom
    have hreader : ∀ outputs : M.Atom → Definition73LocalPhaseTimeOutput d,
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
          ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
            (bottom, outputs))).2 = (fun atom ↦ (outputs atom).2) := by
      intro outputs
      rfl
    have hintegrand :
        (fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
          (Prod.snd ⁻¹' timeSet).indicator (1 : Definition73RealAssociatedVariables d M → ℝ≥0∞)
            ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
              ((definition73AtomOutputHistoryMeasurableEquiv hpath presentations).symm
                (bottom, outputs)))) =
        ((fun outputs : M.Atom → Definition73LocalPhaseTimeOutput d ↦
          fun atom ↦ (outputs atom).2) ⁻¹' timeSet).indicator
            (1 : (M.Atom → Definition73LocalPhaseTimeOutput d) → ℝ≥0∞) := by
      funext outputs
      simp only [Set.indicator, Set.mem_preimage, hreader, Pi.one_apply]
    rw [hintegrand, lintegral_indicator_one houtputs,
      schedule.definition73FixedBottomResidualDiracMeasure_apply_time_eq_indicator
        hpath presentations epsilon timeSet htimeSet bottom]
    rfl
  simp_rw [hinner]
  exact lintegral_indicator_one hbottom

/-- A fixed value of an actual atom time is null for the actual singular
regular associated measure, using the proved ordinary-bottom nullity. -/
theorem definition73FullRegularAssociatedMeasure_fixedTime_eq_zero
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (atom : M.Atom) (time : ℝ) :
    schedule.definition73FullRegularAssociatedMeasure (d := d)
        hfull hpath presentations epsilon
        {input | input.2 atom = time} = 0 := by
  rw [show {input : Definition73RealAssociatedVariables d M | input.2 atom = time} =
    Prod.snd ⁻¹' {times : Definition73RealAtomTimes M | times atom = time} from rfl]
  rw [schedule.definition73FullRegularAssociatedMeasure_apply_time
    hfull hpath presentations epsilon _
    (measurableSet_eq_fun (measurable_pi_apply atom) measurable_const)]
  exact schedule.volume_definition73RegularTimeExtensionBottomSet_fixedTime
    hpath presentations epsilon atom time

/-- Countably many prescribed values are null on the original associated
carrier. No finite-mass or nonnegative-time assumption is required. -/
theorem definition73FullRegularAssociatedMeasure_countableTimes_eq_zero
    (schedule : M.Definition73AtomLinearization) (hfull : M.IsFull)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (atom : M.Atom) (times : Set ℝ) (htimes : times.Countable) :
    schedule.definition73FullRegularAssociatedMeasure (d := d)
        hfull hpath presentations epsilon
        {input | input.2 atom ∈ times} = 0 := by
  rw [show {input : Definition73RealAssociatedVariables d M | input.2 atom ∈ times} =
    Prod.snd ⁻¹' {storedTimes : Definition73RealAtomTimes M | storedTimes atom ∈ times}
      from rfl]
  rw [schedule.definition73FullRegularAssociatedMeasure_apply_time
    hfull hpath presentations epsilon
    {storedTimes : Definition73RealAtomTimes M | storedTimes atom ∈ times}
    (htimes.measurableSet.preimage (measurable_pi_apply atom))]
  exact schedule.volume_definition73RegularTimeExtensionBottomSet_countableTimes
    hpath presentations epsilon atom times htimes

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
