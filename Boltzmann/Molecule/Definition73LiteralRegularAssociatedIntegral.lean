module

public import Boltzmann.Molecule.Definition73FullRegularAssociatedIntegral
public import Boltzmann.Molecule.Definition73LiteralRealInputHistory
public import Boltzmann.Molecule.Definition73ResidualDiracTimeEventMass
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Literal input integral over the actual regular-extension bottom event

Locked source: arXiv:2408.07818v3, equations (7.5)--(7.8), printed
pages 64--65, and the bottom-conditioned argument on pages 65--67.
Evaluate the regular-only associated functional at the EXISTING literal
equation-(7.8) input's real-time zero extension. The result is ordinary
all-bottom volume restricted to the exact existence set of a COMPLETE
regular same-bottom state with its whole real time tuple in D.

The weight retains the printed minus spatial shift, each pointwise |f^A|,
the supplied exact initial-link factor and all bottom ends, including empty
ends. No existence predicate is exchanged with a product of atomwise
existentials. Actual residual fibers give the zero-or-one time-event mass;
no probability normalization or physical realization is assumed.

The lower theorem uses ofReal of the COMPLETE real weight for every real
epsilon, not an unproved factorwise conversion. For the paper's positive
epsilon the weight is proved nonnegative. The real theorem requires
integrability of the original Q against the actual regular associated
measure. Its inner event measure is proved zero or one before toReal is
used, so divergent masses are not hidden by totalization. The literal
epsilon factor remains outside the whole integral.

This is not the unrestricted source Delta or Proposition 7.5: general O
grazing, physical converse, endpoint exclusions, arbitrary fixed ends and
the separate printed-minus/proof-plus issue remain unresolved. In
particular the regular-extension event is not a physical molecule indicator.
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

/-- The literal bottom-only weight is measurable using only the original
fixed-time phase measurability of the approximate density. -/
theorem measurable_definition73LiteralEquation78BottomWeight
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon) :
    Measurable (definition73LiteralEquation78BottomWeight
      lowestLayerPositive labels tau fA initialLinks) := by
  unfold definition73LiteralEquation78BottomWeight
  apply (initialLinks.measurable_value.comp
    (definition73BottomEndToNormalizedConfigurationMeasurableEquiv
      wellFormed.lineEndWellFormed labels d).measurable).mul
  apply Finset.measurable_prod
  intro endEdge _
  apply Measurable.abs
  apply (fA.measurable_phase _).comp
  fun_prop

/-- The source's positive diameter makes the actual link factor positive;
all printed absolute density factors then give a nonnegative weight. -/
theorem definition73LiteralEquation78BottomWeight_nonneg
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (hepsilon : 0 < epsilon)
    (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
    0 ≤ definition73LiteralEquation78BottomWeight
      lowestLayerPositive labels tau fA initialLinks bottom := by
  unfold definition73LiteralEquation78BottomWeight
  apply mul_nonneg (le_of_lt ((initialLinks.satisfies _).pos hepsilon))
  exact Finset.prod_nonneg (fun _ _ ↦ abs_nonneg _)

namespace RawIncidence.Definition73AtomLinearization

attribute [local instance 2000] Fintype.ofFinite

/-- The literal original input's lower regular functional is its exact
bottom weight over the actual complete regular-extension event in D.
Infinite lower integrals are retained. The whole real weight is under
ofReal; its nonnegative source interpretation uses positive epsilon. -/
theorem definition73FullRegularAssociatedLIntegral_literalEquation78
    (schedule : data.incidence.Definition73AtomLinearization) (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    schedule.definition73FullRegularAssociatedLIntegral hfull wellFormed.linePathWellFormed
        presentations epsilon (fun input ↦ ENNReal.ofReal
          (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input hfull lowestLayerPositive
              labels tau fA initialLinks) input)) =
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        ∫⁻ bottom in definition73RegularTimeExtensionBottomSet presentations epsilon
            (definition73RealAssociatedTimeDomain data.layers tau),
          ENNReal.ofReal (definition73LiteralEquation78BottomWeight
            lowestLayerPositive labels tau fA initialLinks bottom)
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) := by
  have hQ : Measurable (fun input : Definition73RealAssociatedVariables d data.incidence ↦
      ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull lowestLayerPositive
          labels tau fA initialLinks) input)) := ENNReal.measurable_ofReal.comp
    (measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullLiteralEquation78Input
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
          (fun _ ↦ ENNReal.ofReal (definition73LiteralEquation78BottomWeight
            lowestLayerPositive labels tau fA initialLinks bottom)) outputs
        ∂definition73FixedBottomResidualDiracMeasure
          wellFormed.linePathWellFormed presentations epsilon bottom := by
      apply lintegral_congr
      intro outputs
      rw [definition73RealTimeZeroExtension_literalEquation78_history]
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
under integrability of the ORIGINAL literal real-time input against its
actual singular associated measure. No bottom integrability is assumed. -/
theorem definition73FullRegularAssociatedIntegral_literalEquation78
    (schedule : data.incidence.Definition73AtomLinearization) (hfull : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (hQ : Integrable
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull lowestLayerPositive
          labels tau fA initialLinks))
      (schedule.definition73FullRegularAssociatedMeasure hfull wellFormed.linePathWellFormed
        presentations epsilon)) :
    schedule.definition73FullRegularAssociatedIntegral hfull wellFormed.linePathWellFormed
        presentations epsilon (definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input hfull lowestLayerPositive
            labels tau fA initialLinks)) =
      definition73AssociatedEpsilonFactor d data.incidence epsilon *
        ∫ bottom in definition73RegularTimeExtensionBottomSet presentations epsilon
            (definition73RealAssociatedTimeDomain data.layers tau),
          definition73LiteralEquation78BottomWeight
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
          (fun _ ↦ definition73LiteralEquation78BottomWeight
            lowestLayerPositive labels tau fA initialLinks bottom) outputs
        ∂definition73FixedBottomResidualDiracMeasure
          wellFormed.linePathWellFormed presentations epsilon bottom := by
      apply integral_congr_ae
      filter_upwards [] with outputs
      rw [definition73RealTimeZeroExtension_literalEquation78_history]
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
