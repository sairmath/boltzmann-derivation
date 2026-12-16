module

public import Boltzmann.Molecule.Definition73LiteralRegularIntegrabilityEquivalence
public import Boltzmann.Molecule.Proposition325InitialDensityBridge
public import Boltzmann.HardSphere.ExactDefinition57Definition320RegularFBaseBridge
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Initial-layer normalized source integrability for the literal regular input

The original literal equation-(7.8) bottom weight is dominated by the
finite product of the actual normalized initial density when its genuine
bottom times are zero. The printed initial-link relation, including both
boundary choices, gives a factor in (0,1] for 0 < epsilon <= 1. No global
integrability hypothesis on an arbitrary approximation is introduced.

The actual strict-time regular-extension event is retained. The resulting
ordinary-bottom integrability is transported by the existing exact
equivalence to the original singular full regular measure; the original
Definition-7.3 epsilon prefactor is not changed. A genuine one-layer
Definition-5.7 exact-F input at layer one derives every zero bottom time.
The source initial-value clause, not a positive-time solution identity,
provides the normalized density. No unrestricted Delta, physical-event
identification or complete Proposition 7.5 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Boltzmann.Statistical
open scoped ENNReal BigOperators NNReal

noncomputable section

private theorem initialLinks_le_one
    {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed}
    {labels : NormalizedLineLabeling data.incidence} {epsilon : ℝ}
    (links : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (z : Configuration d data.incidence.lineCount) : links.value z ≤ 1 := by
  obtain ⟨contribution, admissible, value⟩ := links.satisfies z
  rw [value]
  apply Finset.prod_le_one₀
  · intro link _
    exact ((admissible link).pos positive).le
  · intro link _
    rcases admissible link with near | far
    · rw [near.2]
    · rw [far.2]
      exact Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le

private theorem initialProduct_integrable_and_integral_one
    {d : ℕ} {ι : Type} [Fintype ι]
    (f0 : OneParticleProbabilityDensity d) :
    Integrable (fun z : ι → PhasePoint d => ∏ i, (f0 (z i)).toReal) volume ∧
      (∫ z : ι → PhasePoint d, ∏ i, (f0 (z i)).toReal ∂volume) = 1 := by
  have massFinite : (∫⁻ z, f0 z ∂volume) ≠ ⊤ := by
    rw [f0.lintegral_eq_one]
    exact ENNReal.one_ne_top
  have single : Integrable (fun z => (f0 z).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top f0.measurable_toFun.aemeasurable massFinite
  have integralOne : (∫ z, (f0 z).toReal ∂volume) = 1 := by
    rw [integral_toReal f0.measurable_toFun.aemeasurable
      (ae_lt_top f0.measurable_toFun massFinite), f0.lintegral_eq_one]
    rfl
  constructor
  · simpa only [MeasureTheory.volume_pi] using
      (Integrable.fintype_prod (fun _ : ι => single))
  · simpa only [integralOne, Finset.prod_const_one] using
      (integral_fintype_prod_volume_eq_prod
        (fun _ : ι => fun z : PhasePoint d => (f0 z).toReal))

/-- The actual initial-layer literal weight is integrable on its exact
regular-extension event, and its ordinary integral is at most one. The
normalization comes from the supplied genuine probability density. -/
theorem definition73LiteralBottomEvent_integrable_and_le_one_of_initial
    {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed} {epsilon : ℝ}
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (f0 : OneParticleProbabilityDensity d)
    (initial : ∀ z, fA 0 z = (f0 z).toReal)
    (bottomTime : ∀ edge : data.incidence.BottomEnd,
      definition73BottomEndStartTime lowestLayerPositive tau edge = 0)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) :
    IntegrableOn
      (definition73LiteralEquation78BottomWeight
        lowestLayerPositive labels tau fA initialLinks)
      (definition73RegularTimeExtensionBottomSet presentations epsilon
        (definition73RealAssociatedTimeDomain data.layers tau))
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) ∧
    (∫ bottom in definition73RegularTimeExtensionBottomSet presentations epsilon
        (definition73RealAssociatedTimeDomain data.layers tau),
      definition73LiteralEquation78BottomWeight
        lowestLayerPositive labels tau fA initialLinks bottom
      ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence))) ≤ 1 := by
  let weight := definition73LiteralEquation78BottomWeight
    lowestLayerPositive labels tau fA initialLinks
  let product : Definition73BottomEndPhaseConfiguration d data.incidence → ℝ :=
    fun bottom => ∏ edge, (f0 (bottom edge)).toReal
  have productFacts := initialProduct_integrable_and_integral_one
    (ι := data.incidence.BottomEnd) f0
  have nonnegative (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
      0 ≤ weight bottom :=
    definition73LiteralEquation78BottomWeight_nonneg
      lowestLayerPositive labels tau fA initialLinks positive bottom
  have domination (bottom : Definition73BottomEndPhaseConfiguration d data.incidence) :
      weight bottom ≤ product bottom := by
    have densityEq :
        (∏ edge : data.incidence.BottomEnd,
          |fA (definition73BottomEndStartTime lowestLayerPositive tau edge)
            ((bottom edge).1 -
              (definition73BottomEndStartTime lowestLayerPositive tau edge : ℝ) •
                (bottom edge).2, (bottom edge).2)|) = product bottom := by
      apply Finset.prod_congr rfl
      intro edge _
      rw [bottomTime, NNReal.coe_zero, zero_smul, sub_zero, initial]
      exact abs_of_nonneg ENNReal.toReal_nonneg
    change initialLinks.value _ * _ ≤ _
    rw [densityEq]
    exact mul_le_of_le_one_left
      (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (initialLinks_le_one initialLinks positive small _)
  have integrableWeight : Integrable weight volume :=
    productFacts.1.mono_nonneg
      (measurable_definition73LiteralEquation78BottomWeight
        lowestLayerPositive labels tau fA initialLinks).aestronglyMeasurable
      (Filter.Eventually.of_forall nonnegative)
      (Filter.Eventually.of_forall domination)
  refine ⟨integrableWeight.integrableOn, ?_⟩
  calc
    _ ≤ ∫ bottom, weight bottom ∂volume :=
      setIntegral_le_integral integrableWeight (Filter.Eventually.of_forall nonnegative)
    _ ≤ ∫ bottom, product bottom ∂volume :=
      integral_mono integrableWeight productFacts.1 domination
    _ = 1 := productFacts.2

namespace RawIncidence.Definition73AtomLinearization

/-- A normalized source at all genuine zero bottom times supplies original
literal-input integrability and the real regular bound with its unchanged
epsilon prefactor. It does not assume original or event integrability. -/
theorem definition73FullRegularAssociatedIntegral_initial_integrable_and_le
    {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed} {epsilon : ℝ}
    (schedule : data.incidence.Definition73AtomLinearization) (full : data.IsFull)
    (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (f0 : OneParticleProbabilityDensity d)
    (initial : ∀ z, fA 0 z = (f0 z).toReal)
    (bottomTime : ∀ edge : data.incidence.BottomEnd,
      definition73BottomEndStartTime lowestLayerPositive tau edge = 0)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) :
    Integrable
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowestLayerPositive
          labels tau fA initialLinks))
      (schedule.definition73FullRegularAssociatedMeasure full
        wellFormed.linePathWellFormed presentations epsilon) ∧
    schedule.definition73FullRegularAssociatedIntegral full wellFormed.linePathWellFormed
      presentations epsilon (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowestLayerPositive
          labels tau fA initialLinks)) ≤
      definition73AssociatedEpsilonFactor d data.incidence epsilon := by
  obtain ⟨eventIntegrable, eventBound⟩ :=
    definition73LiteralBottomEvent_integrable_and_le_one_of_initial
      lowestLayerPositive labels tau fA initialLinks presentations f0 initial
      bottomTime positive small
  have sameBottomEnumeration : Fintype.ofFinite data.incidence.BottomEnd =
      Subtype.fintype data.incidence.IsBottomEnd := Subsingleton.elim _ _
  have inputIff :=
    schedule.integrable_definition73RealTimeZeroExtension_literalEquation78_iff_bottomEvent
      full lowestLayerPositive labels tau fA initialLinks presentations
  rw [sameBottomEnumeration] at inputIff
  refine ⟨inputIff.mpr eventIntegrable, ?_⟩
  have formula :=
    schedule.definition73FullRegularAssociatedIntegral_literalEquation78_of_bottomEvent_integrable
      full lowestLayerPositive labels tau fA initialLinks presentations
  rw [sameBottomEnumeration] at formula
  rw [formula eventIntegrable]
  exact mul_le_of_le_one_right (le_of_lt (zpow_pos positive _)) eventBound

end RawIncidence.Definition73AtomLinearization

end
end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory

noncomputable section

/-- The genuine Definition-5.7 single layer at one forces every original
bottom density time to zero, including atom-free and empty-line ends. -/
theorem definition57ExactFAtRoot_one_bottomEndStartTime_eq_zero
    {parameters : Definition57Parameters} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters 1 Q)
    (positive : 1 ≤ M.1.data.layers.bounds.ellLo) (tau : PositiveLayerWidth)
    (edge : M.1.data.incidence.BottomEnd) :
    definition73BottomEndStartTime positive tau edge = 0 := by
  have single := M.2.1.2.1
  have lower := AtomLayer.lower_le (M.1.data.layers.startLayerOfBottomEnd edge)
  have upper := AtomLayer.le_upper (M.1.data.layers.startLayerOfBottomEnd edge)
  have startOne := Nat.le_antisymm (upper.trans single.2.le) (single.1.ge.trans lower)
  simp only [definition73BottomEndStartTime, startOne, Nat.sub_self,
    Nat.cast_zero, zero_mul]

/-- Actual first-layer exact-F representatives have integrable original
literal Q from the normalized source and only its equation-(3.16) initial
clause. No positive-time or whole-formula package is assumed. -/
theorem definition57ExactFAtRoot_one_literalRegular_integrable_and_le
    {parameters : Definition57Parameters} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters 1 Q)
    {d : ℕ} {sourceParameters : Proposition325Parameters}
    (source : Proposition325Dependencies d sourceParameters)
    (initial : Proposition325InitialApproximation source)
    (schedule : M.1.data.incidence.Definition73AtomLinearization)
    (full : M.1.data.IsFull)
    (positiveLayer : 1 ≤ M.1.data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling M.1.data.incidence)
    (tau : PositiveLayerWidth) {epsilon : ℝ}
    (initialLinks : AdmissibleInitialLinkFactor (d := d) M.1.wellFormed labels epsilon)
    (presentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) :
    Integrable
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full positiveLayer
          labels tau source.fA initialLinks))
      (schedule.definition73FullRegularAssociatedMeasure full
        M.1.wellFormed.linePathWellFormed presentations epsilon) ∧
    schedule.definition73FullRegularAssociatedIntegral full M.1.wellFormed.linePathWellFormed
      presentations epsilon (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full positiveLayer
          labels tau source.fA initialLinks)) ≤
      definition73AssociatedEpsilonFactor d M.1.data.incidence epsilon := by
  exact schedule.definition73FullRegularAssociatedIntegral_initial_integrable_and_le
    full positiveLayer labels tau source.fA initialLinks presentations
    source.initialOneParticleDensity
    (fun z => (initialOneParticleDensity_toReal_eq_fA_zero_of_initialApproximation
      initial z).symm)
    (definition57ExactFAtRoot_one_bottomEndStartTime_eq_zero M positiveLayer tau)
    positive small

end
end Boltzmann.HardSphere
