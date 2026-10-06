module

public import Boltzmann.Molecule.InitialLinkRelationalAE
public import Boltzmann.Molecule.Definition73PhysicalInitialBottomCoordinates
public import Boltzmann.Molecule.Definition73LiteralRegularIntegrabilityEquivalence

/-!
# Literal regular integrals and initial-link choice

Equations (3.9), (7.5)--(7.8), printed pages 32--33 and 64--67. The exact
volume-preserving bottom chart and actual regular-event formula transfer whole
factor uniqueness. Original source fullness and positive diameter remain explicit.

Locked source: arXiv:2408.07818v3. See docs/INITIAL_FACTOR_CHOICE_C537.md
for the exact premises, source mapping, frozen inventory and verification record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

variable {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed}
  {epsilon : ℝ}

/-- The exact original bottom chart carries relational factor uniqueness
to the COMPLETE literal weight, with all density factors and minus shifts
unchanged. This is ordinary ALL-bottom volume, not a singular ambient AE claim. -/
theorem definition73LiteralEquation78BottomWeight_factor_ae_eq
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (first second : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (positive : 0 < epsilon) :
    definition73LiteralEquation78BottomWeight lowest labels tau fA first =ᵐ[volume]
      definition73LiteralEquation78BottomWeight lowest labels tau fA second := by
  have values :=
    (measurePreserving_definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      (d := d) wellFormed.lineEndWellFormed labels).quasiMeasurePreserving.ae
        (first.value_ae_eq second positive)
  filter_upwards [values] with bottom hvalue
  unfold definition73LiteralEquation78BottomWeight
  rw [hvalue]

/-- On ANY actual bottom event, integrability is independent of the
admissible whole initial-link factor. No global bottom L1 is assumed. -/
theorem integrableOn_definition73LiteralEquation78BottomWeight_factor_iff
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (first second : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (positive : 0 < epsilon)
    (event : Set (Definition73BottomEndPhaseConfiguration d data.incidence)) :
    IntegrableOn (definition73LiteralEquation78BottomWeight lowest labels tau fA first)
      event volume ↔
    IntegrableOn (definition73LiteralEquation78BottomWeight lowest labels tau fA second)
      event volume :=
  integrable_congr (ae_restrict_of_ae
    (definition73LiteralEquation78BottomWeight_factor_ae_eq
      lowest labels tau fA first second positive))

namespace RawIncidence.Definition73AtomLinearization

/-- Actual original full-real Q-L1 is independent of arbitrary admissible
factor choice, by the proved exact regular-event criterion, not by
transferring ambient-volume AE equality to a singular measure. -/
theorem integrable_definition73LiteralEquation78Input_factor_iff
    (schedule : data.incidence.Definition73AtomLinearization) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (first second : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (positive : 0 < epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    Integrable (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA first))
      (schedule.definition73FullRegularAssociatedMeasure full
        wellFormed.linePathWellFormed presentations epsilon) ↔
    Integrable (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA second))
      (schedule.definition73FullRegularAssociatedMeasure full
        wellFormed.linePathWellFormed presentations epsilon) := by
  have firstIff := schedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
    full lowest labels tau fA first presentations
  have secondIff := schedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
    full lowest labels tau fA second presentations
  have same : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [same] at firstIff secondIff
  exact firstIff.trans
    ((integrableOn_definition73LiteralEquation78BottomWeight_factor_iff
      lowest labels tau fA first second positive _).trans secondIff.symm)

/-- The actual regular lower integral is independent of ANY admissible
whole initial-link factor, with infinite values and original prefactor retained. -/
theorem definition73FullRegularAssociatedLIntegral_factor_eq
    (schedule : data.incidence.Definition73AtomLinearization) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (first second : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (positive : 0 < epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    schedule.definition73FullRegularAssociatedLIntegral full wellFormed.linePathWellFormed
        presentations epsilon (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input full lowest labels tau fA first) input)) =
      schedule.definition73FullRegularAssociatedLIntegral full wellFormed.linePathWellFormed
        presentations epsilon (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input full lowest labels tau fA second) input)) := by
  rw [schedule.definition73FullRegularAssociatedLIntegral_literalEquation78
      full lowest labels tau fA first presentations,
    schedule.definition73FullRegularAssociatedLIntegral_literalEquation78
      full lowest labels tau fA second presentations]
  congr 1
  have same : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [same]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae
    (definition73LiteralEquation78BottomWeight_factor_ae_eq
      lowest labels tau fA first second positive)] with bottom hweight
  rw [hweight]

/-- Actual regular REAL integral equality requires L1 for ONE input and
derives it for the other. The boundary AE bridge is used only under the
exact ordinary bottom-event formula, never an ambient singular substitution. -/
theorem definition73FullRegularAssociatedIntegral_factor_eq
    (schedule : data.incidence.Definition73AtomLinearization) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (first second : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (positive : 0 < epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstL1 : Integrable (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels tau fA first))
      (schedule.definition73FullRegularAssociatedMeasure full
        wellFormed.linePathWellFormed presentations epsilon)) :
    schedule.definition73FullRegularAssociatedIntegral full wellFormed.linePathWellFormed
        presentations epsilon (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input full lowest labels tau fA first)) =
      schedule.definition73FullRegularAssociatedIntegral full wellFormed.linePathWellFormed
        presentations epsilon (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input full lowest labels tau fA second)) := by
  have secondL1 := (schedule.integrable_definition73LiteralEquation78Input_factor_iff
    full lowest labels tau fA first second positive presentations).mp firstL1
  rw [schedule.definition73FullRegularAssociatedIntegral_literalEquation78
      full lowest labels tau fA first presentations firstL1,
    schedule.definition73FullRegularAssociatedIntegral_literalEquation78
      full lowest labels tau fA second presentations secondL1]
  congr 1
  have same : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [same]
  exact integral_congr_ae (ae_restrict_of_ae
    (definition73LiteralEquation78BottomWeight_factor_ae_eq
      lowest labels tau fA first second positive))

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
