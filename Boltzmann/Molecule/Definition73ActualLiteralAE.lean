module

public import Boltzmann.Molecule.Definition73LiteralLabelFactorIntegral

/-!
# Actual singular-measure compatibility of complete literal inputs

Locked source: arXiv:2408.07818v3, equations (3.9), (7.5)--(7.8) and
Remark 7.6, printed pages 32--33 and 64--67. The actual restricted bottom
marginal proves COMPLETE input AE equality under the singular regular measure.
Original carriers, clocks, whole strict D, minus shifts and epsilon factors
remain. Arbitrary observations concern actual phases/clocks, not a replacement
measure. Real equality retains source product L1 and derives target L1 first.
No physical-indicator correspondence, fixed-end cutting, unrestricted Delta
or full Proposition 7.5 is asserted. See docs/OBSERVED_LITERAL_INPUT_C538.md.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical MeasureTheory Set
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed} {epsilon : ℝ}
  (schedule : data.incidence.Definition73AtomLinearization) (full : data.IsFull)
  (lowest : 1 ≤ data.layers.bounds.ellLo)
  (firstLabels secondLabels : NormalizedLineLabeling data.incidence)
  (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
  (first : AdmissibleInitialLinkFactor (d := d) wellFormed firstLabels epsilon)
  (second : AdmissibleInitialLinkFactor (d := d) wellFormed secondLabels epsilon)
  (positive : 0 < epsilon)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)

local notation "FirstInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input full lowest firstLabels tau fA first)
local notation "SecondInput" => definition73RealTimeZeroExtension
  (definition73FullLiteralEquation78Input full lowest secondLabels tau fA second)
local notation "ActualMeasure" => schedule.definition73FullRegularAssociatedMeasure full
  (MoleculeData.WellFormed.linePathWellFormed wellFormed) presentations epsilon

include positive

/-- The COMPLETE original literal inputs agree AE under the ACTUAL singular
regular measure. This is proved through its exact bottom marginal restricted
to the whole original D,not inferred from equal masses or equal integrals. -/
theorem definition73RealTimeZeroExtension_literalEquation78_label_factor_ae_eq :
    FirstInput =ᵐ[ActualMeasure] SecondInput := by
  let states : Set (Definition73RealAssociatedVariables d data.incidence) :=
    Prod.snd ⁻¹' definition73RealAssociatedTimeDomain data.layers tau
  let reader : Definition73RealAssociatedVariables d data.incidence →
      Definition73BottomEndPhaseConfiguration d data.incidence :=
    fun input => definition73BottomEndPhaseRestriction
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full input).1
  let firstWeight := definition73LiteralEquation78BottomWeight
    lowest firstLabels tau fA first
  let secondWeight := definition73LiteralEquation78BottomWeight
    lowest secondLabels tau fA second
  have measurableStates : MeasurableSet states :=
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd
  have measurableReader : Measurable reader :=
    (measurable_definition73BottomEndPhaseRestriction.comp measurable_fst).comp
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).measurable
  have weights := definition73LiteralEquation78BottomWeight_label_factor_ae_eq
    lowest firstLabels secondLabels tau fA first second positive
  have same : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  rw [← same] at weights
  have bottomMap := schedule.definition73FullRegularAssociatedMeasure_restrict_time_map_bottom
    (d := d) full wellFormed.linePathWellFormed presentations epsilon
    (definition73RealAssociatedTimeDomain data.layers tau)
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau)
  have restricted : firstWeight ∘ reader =ᵐ[(ActualMeasure).restrict states]
      secondWeight ∘ reader := by
    apply ae_of_ae_map (μ := (ActualMeasure).restrict states)
      (p := fun bottom => firstWeight bottom = secondWeight bottom)
      measurableReader.aemeasurable
    change ∀ᵐ bottom ∂((ActualMeasure).restrict states).map reader,
      firstWeight bottom = secondWeight bottom
    rw [bottomMap]
    exact ae_restrict_of_ae weights
  have firstEq : FirstInput = states.indicator (firstWeight ∘ reader) := by
    funext input
    rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight
      full lowest firstLabels tau fA first]
    rfl
  have secondEq : SecondInput = states.indicator (secondWeight ∘ reader) := by
    funext input
    rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight
      full lowest secondLabels tau fA second]
    rfl
  rw [firstEq, secondEq]
  exact (ae_eq_restrict_iff_indicator_ae_eq measurableStates).mp restricted

/-- An arbitrary SAME observation on original phases and clocks retains
choice-independent L1. No bottom-only or indicator measurability is added:
integrability of the product itself remains exactly the source condition. -/
theorem integrable_definition73LiteralObservedInput_label_factor_iff
    (observable : Definition73RealAssociatedVariables d data.incidence → ℝ) :
    Integrable (fun input => observable input * FirstInput input) ActualMeasure ↔
      Integrable (fun input => observable input * SecondInput input) ActualMeasure := by
  apply integrable_congr
  filter_upwards [schedule.definition73RealTimeZeroExtension_literalEquation78_label_factor_ae_eq
    full lowest firstLabels secondLabels tau fA first second positive presentations] with input heq
  rw [heq]

/-- Lower literal functionals remain independent after ANY nonnegative
observation on all actual variables. Infinite values,including infinite
observable values,are retained under the original epsilon prefactor. -/
theorem definition73FullRegularObservedLIntegral_label_factor_eq
    (observable : Definition73RealAssociatedVariables d data.incidence → ℝ≥0∞) :
    schedule.definition73FullRegularAssociatedLIntegral full wellFormed.linePathWellFormed
        presentations epsilon (fun input => observable input * ENNReal.ofReal (FirstInput input)) =
      schedule.definition73FullRegularAssociatedLIntegral full wellFormed.linePathWellFormed
        presentations epsilon (fun input => observable input * ENNReal.ofReal (SecondInput input)) := by
  unfold definition73FullRegularAssociatedLIntegral
  congr 1
  apply lintegral_congr_ae
  filter_upwards [schedule.definition73RealTimeZeroExtension_literalEquation78_label_factor_ae_eq
    full lowest firstLabels secondLabels tau fA first second positive presentations] with input heq
  rw [heq]

/-- Source observed-Q L1 derives target observed-Q L1 and actual real
functional equality. This never treats a totalized divergent integral as
the original physical value and does not identify any physical indicator. -/
theorem integrable_and_definition73FullRegularObservedIntegral_label_factor_eq
    (observable : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (firstL1 : Integrable (fun input => observable input * FirstInput input) ActualMeasure) :
    Integrable (fun input => observable input * SecondInput input) ActualMeasure ∧
      schedule.definition73FullRegularAssociatedIntegral full wellFormed.linePathWellFormed
          presentations epsilon (fun input => observable input * FirstInput input) =
        schedule.definition73FullRegularAssociatedIntegral full wellFormed.linePathWellFormed
          presentations epsilon (fun input => observable input * SecondInput input) := by
  refine ⟨(schedule.integrable_definition73LiteralObservedInput_label_factor_iff
    full lowest firstLabels secondLabels tau fA first second positive presentations observable).mp
      firstL1, ?_⟩
  unfold definition73FullRegularAssociatedIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards [schedule.definition73RealTimeZeroExtension_literalEquation78_label_factor_ae_eq
    full lowest firstLabels secondLabels tau fA first second positive presentations] with input heq
  rw [heq]

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
