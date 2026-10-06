module

public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral
public import Boltzmann.Molecule.Definition73Equation78PlusInput
public import Boltzmann.Molecule.Definition73ResidualDiracTimeEventMass
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Regular associated integrals for the user-approved plus equation (7.8)

Apply the existing full regular functional, residual zero-or-one time-event
mass and real/lower Fubini laws to the EXISTING plus-magnitude input.
The complete original epsilon factor, strict real domain, bottom carrier,
pointwise absolute values and initial-link factor remain unchanged.
This is the active plus consumer; historical literal-minus results remain
separate. Full physical support and unrestricted Delta are not asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} {data : MoleculeData}
  {wellFormed : data.WellFormed} {epsilon : ℝ}

namespace RawIncidence.Definition73AtomLinearization

attribute [local instance 2000] Fintype.ofFinite

/-- The approved plus input's lower regular functional is its exact
bottom weight over the actual complete regular-extension event in D.
Infinite lower integrals are retained. The whole real weight is under
ofReal; its nonnegative source interpretation uses positive epsilon. -/
theorem definition73FullRegularAssociatedLIntegral_equation78Plus
    (schedule : data.incidence.Definition73AtomLinearization) (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wellFormed.linePathWellFormed
        presentations epsilon (fun input ↦ ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullProofPlusMagnitudeInput hfull lowestLayerPositive
              labels tau fA initialLinks) input)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ bottom in definition73RegularTimeExtensionBottomSet presentations epsilon
            (definition73RealAssociatedTimeDomain data.layers tau),
          ENNReal.ofReal (definition73Equation78PlusBottomWeight
            lowestLayerPositive labels tau fA initialLinks bottom)
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
  have hQ : Measurable (fun input : Definition73RealAssociatedVariables d data.incidence ↦
      ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput hfull lowestLayerPositive
          labels tau fA initialLinks) input)) := ENNReal.measurable_ofReal.comp
    (measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullProofPlusMagnitudeInput
        hfull lowestLayerPositive labels tau fA initialLinks))
  have htime := measurableSet_definition73RealAssociatedTimeDomain data.layers tau
  have hevent : MeasurableSet
      ((fun outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d ↦
        fun atom ↦ (outputs atom).2) ⁻¹'
          definition73RealAssociatedTimeDomain data.layers tau) :=
    htime.preimage (by fun_prop)
  have hbottom := schedule.measurableSet_definition73RegularTimeExtensionBottomSet
    (d := d) wellFormed.linePathWellFormed presentations epsilon
    (definition73RealAssociatedTimeDomain data.layers tau) htime
  rw [schedule.definition73FullRegularAssociatedLIntegral_eq_iterated
    hfull wellFormed.linePathWellFormed presentations epsilon hQ]
  congr 1
  rw [← lintegral_indicator hbottom]
  apply lintegral_congr
  intro bottom
  calc
    _ = ∫⁻ outputs,
        ((fun outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d ↦
          fun atom ↦ (outputs atom).2) ⁻¹'
          definition73RealAssociatedTimeDomain data.layers tau).indicator
          (fun _ ↦ ENNReal.ofReal (definition73Equation78PlusBottomWeight
            lowestLayerPositive labels tau fA initialLinks bottom)) outputs
        ∂definition73FixedBottomResidualDiracMeasure
          wellFormed.linePathWellFormed presentations epsilon bottom := by
      apply lintegral_congr
      intro outputs
      rw [definition73RealTimeZeroExtension_equation78Plus_history]
      by_cases ht : (fun atom ↦ (outputs atom).2) ∈
          definition73RealAssociatedTimeDomain data.layers tau
      · simp [Set.indicator, ht]
      · simp [Set.indicator, ht]
    _ = _ := by
      rw [lintegral_indicator_const hevent,
        schedule.definition73FixedBottomResidualDiracMeasure_apply_realAssociated_eq_indicator
          wellFormed.linePathWellFormed presentations epsilon data.layers tau bottom]
      by_cases hb : bottom ∈ definition73RegularTimeExtensionBottomSet presentations epsilon
          (definition73RealAssociatedTimeDomain data.layers tau)
      · simp [Set.indicator, hb]
      · simp [Set.indicator, hb]

/-- The same exact bottom-event formula for the real regular functional,
under integrability of the ORIGINAL approved plus real-time input against its
actual singular associated measure. No bottom integrability is assumed. -/
theorem definition73FullRegularAssociatedIntegral_equation78Plus
    (schedule : data.incidence.Definition73AtomLinearization) (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hQ : Integrable
      (definition73RealTimeZeroExtension
        (definition73FullProofPlusMagnitudeInput hfull lowestLayerPositive
          labels tau fA initialLinks))
      (schedule.definition73FullRegularAssociatedMeasure hfull wellFormed.linePathWellFormed
        presentations epsilon)) :
    schedule.definition73FullRegularAssociatedIntegral hfull wellFormed.linePathWellFormed
        presentations epsilon (definition73RealTimeZeroExtension
          (definition73FullProofPlusMagnitudeInput hfull lowestLayerPositive
            labels tau fA initialLinks)) =
      definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ bottom in definition73RegularTimeExtensionBottomSet presentations epsilon
            (definition73RealAssociatedTimeDomain data.layers tau),
          definition73Equation78PlusBottomWeight
            lowestLayerPositive labels tau fA initialLinks bottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
  have htime := measurableSet_definition73RealAssociatedTimeDomain data.layers tau
  have hevent : MeasurableSet
      ((fun outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d ↦
        fun atom ↦ (outputs atom).2) ⁻¹'
          definition73RealAssociatedTimeDomain data.layers tau) :=
    htime.preimage (by fun_prop)
  have hbottom := schedule.measurableSet_definition73RegularTimeExtensionBottomSet
    (d := d) wellFormed.linePathWellFormed presentations epsilon
    (definition73RealAssociatedTimeDomain data.layers tau) htime
  rw [schedule.definition73FullRegularAssociatedIntegral_eq_iterated
    hfull wellFormed.linePathWellFormed presentations epsilon hQ]
  congr 1
  rw [← integral_indicator hbottom]
  apply integral_congr_ae
  filter_upwards [] with bottom
  calc
    _ = ∫ outputs,
        ((fun outputs : data.incidence.Atom → Definition73LocalPhaseTimeOutput d ↦
          fun atom ↦ (outputs atom).2) ⁻¹'
          definition73RealAssociatedTimeDomain data.layers tau).indicator
          (fun _ ↦ definition73Equation78PlusBottomWeight
            lowestLayerPositive labels tau fA initialLinks bottom) outputs
        ∂definition73FixedBottomResidualDiracMeasure
          wellFormed.linePathWellFormed presentations epsilon bottom := by
      apply integral_congr_ae
      filter_upwards [] with outputs
      rw [definition73RealTimeZeroExtension_equation78Plus_history]
      rfl
    _ = _ := by
      rw [integral_indicator_const _ hevent]
      simp only [measureReal_def, smul_eq_mul]
      rw [schedule.definition73FixedBottomResidualDiracMeasure_apply_realAssociated_eq_indicator
        wellFormed.linePathWellFormed presentations epsilon data.layers tau bottom]
      by_cases hb : bottom ∈ definition73RegularTimeExtensionBottomSet presentations epsilon
          (definition73RealAssociatedTimeDomain data.layers tau)
      · simp [Set.indicator, hb]
      · simp [Set.indicator, hb]

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
