module

public import Boltzmann.Molecule.Definition73LiteralLabelFactorChoice

/-!
# Original regular integrals for independent labels and factors

Equations (7.5)--(7.8) and Remark 7.6. Original full-real Q-L1 and lower/real
functionals are compared through their exact regular-bottom-event formulas.
Infinite lower values are permitted; real equality derives the second L1 first.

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

namespace RawIncidence.Definition73AtomLinearization

/-- Actual original full-real Q-L1 is independent of normalized labels and arbitrary
admissible factor choice, by the proved exact regular-event criterion, not by
transferring ambient-volume AE equality to a singular measure. -/
theorem integrable_definition73LiteralEquation78Input_label_factor_iff
    (schedule : data.incidence.Definition73AtomLinearization) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (firstLabels secondLabels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (first : AdmissibleInitialLinkFactor (d := d) wellFormed firstLabels epsilon)
    (second : AdmissibleInitialLinkFactor (d := d) wellFormed secondLabels epsilon)
    (positive : 0 < epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    Integrable (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest firstLabels tau fA first))
      (schedule.definition73FullRegularAssociatedMeasure full
        wellFormed.linePathWellFormed presentations epsilon) ↔
    Integrable (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest secondLabels tau fA second))
      (schedule.definition73FullRegularAssociatedMeasure full
        wellFormed.linePathWellFormed presentations epsilon) := by
  have firstIff := schedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
    full lowest firstLabels tau fA first presentations
  have secondIff := schedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
    full lowest secondLabels tau fA second presentations
  have same : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [same] at firstIff secondIff
  exact firstIff.trans
    ((integrable_congr (ae_restrict_of_ae
      (definition73LiteralEquation78BottomWeight_label_factor_ae_eq
        lowest firstLabels secondLabels tau fA first second positive))).trans secondIff.symm)

/-- The actual regular lower integral is independent of ANY admissible
whole initial-link factor and normalized labeling, retaining infinite values
and the original prefactor. -/
theorem definition73FullRegularAssociatedLIntegral_label_factor_eq
    (schedule : data.incidence.Definition73AtomLinearization) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (firstLabels secondLabels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (first : AdmissibleInitialLinkFactor (d := d) wellFormed firstLabels epsilon)
    (second : AdmissibleInitialLinkFactor (d := d) wellFormed secondLabels epsilon)
    (positive : 0 < epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    schedule.definition73FullRegularAssociatedLIntegral full wellFormed.linePathWellFormed
        presentations epsilon (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input full lowest firstLabels tau fA first) input)) =
      schedule.definition73FullRegularAssociatedLIntegral full wellFormed.linePathWellFormed
        presentations epsilon (fun input => ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input full lowest secondLabels tau fA second) input)) := by
  rw [schedule.definition73FullRegularAssociatedLIntegral_literalEquation78
      full lowest firstLabels tau fA first presentations,
    schedule.definition73FullRegularAssociatedLIntegral_literalEquation78
      full lowest secondLabels tau fA second presentations]
  congr 1
  have same : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [same]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae
    (definition73LiteralEquation78BottomWeight_label_factor_ae_eq
      lowest firstLabels secondLabels tau fA first second positive)] with bottom hweight
  rw [hweight]

/-- Actual regular REAL integral equality requires L1 for ONE input and
derives it for the other. The boundary AE bridge is used only under the
exact ordinary bottom-event formula, never an ambient singular substitution. -/
theorem definition73FullRegularAssociatedIntegral_label_factor_eq
    (schedule : data.incidence.Definition73AtomLinearization) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (firstLabels secondLabels : NormalizedLineLabeling data.incidence) (tau : PositiveLayerWidth)
    (fA : ApproximateOneParticleDensity d)
    (first : AdmissibleInitialLinkFactor (d := d) wellFormed firstLabels epsilon)
    (second : AdmissibleInitialLinkFactor (d := d) wellFormed secondLabels epsilon)
    (positive : 0 < epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstL1 : Integrable (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest firstLabels tau fA first))
      (schedule.definition73FullRegularAssociatedMeasure full
        wellFormed.linePathWellFormed presentations epsilon)) :
    schedule.definition73FullRegularAssociatedIntegral full wellFormed.linePathWellFormed
        presentations epsilon (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input full lowest firstLabels tau fA first)) =
      schedule.definition73FullRegularAssociatedIntegral full wellFormed.linePathWellFormed
        presentations epsilon (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input full lowest secondLabels tau fA second)) := by
  have secondL1 := (schedule.integrable_definition73LiteralEquation78Input_label_factor_iff
    full lowest firstLabels secondLabels tau fA first second positive presentations).mp firstL1
  rw [schedule.definition73FullRegularAssociatedIntegral_literalEquation78
      full lowest firstLabels tau fA first presentations firstL1,
    schedule.definition73FullRegularAssociatedIntegral_literalEquation78
      full lowest secondLabels tau fA second presentations secondL1]
  congr 1
  have same : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [same]
  exact integral_congr_ae (ae_restrict_of_ae
    (definition73LiteralEquation78BottomWeight_label_factor_ae_eq
      lowest firstLabels secondLabels tau fA first second positive))

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
