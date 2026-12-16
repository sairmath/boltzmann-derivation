module

public import Boltzmann.Estimates.OriginalNonserialCCActualLogMarginalGain
public import Boltzmann.Estimates.OriginalNonserialCCActualBoundaryTestGain
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Algebra.Order.Group.MinMax

/-!
# The actual nonserial C/C signed native boundary representative


Locked arXiv:2408.07818v3, Definition 7.3/(7.6) and Proposition 9.3(2),
Case 3, printed pages 81--82, (9.23), (9.44)--(9.45). The signed function
is the difference of the genuine positive and negative original weighted
ALL-fixed RN derivatives, multiplied by the original epsilon factor.

Both weighted marginals are dominated by finite multiples of native
boundary volume. Their sigma-finiteness and absolute continuity are
derived, not assumed. Consequently the whole marginals, rather than only
their absolutely continuous parts, give the exact pairing against every
measurable native-L1 real boundary test. All L1 facts needed before
subtraction are derived even when the original Q is not globally L1 and
the original source or either weighted marginal has infinite total mass.

The same threshold as the absolute marginal bound precedes epsilon,
all geometry, Cstar and Q. The essential bound has coefficient one and
the literal exponent 4*Cstar+1. This is an actual weak native boundary
representative, not an every-fixed physical-fiber or Delta identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCActualSignedRNPairing

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

private theorem sigmaFinite_and_absolutelyContinuous_of_domination
    {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [SigmaFinite ν]
    (c g : ℝ≥0∞) (hc0 : c ≠ 0) (hcTop : c ≠ ∞) (hgTop : g ≠ ∞)
    (domination : c • μ ≤ g • ν) : SigmaFinite μ ∧ μ ≪ ν := by
  have unscaled : μ ≤ (c⁻¹ * g) • ν := by
    intro s
    change μ s ≤ (c⁻¹ * g) * ν s
    have atSet := domination s
    change c * μ s ≤ g * ν s at atSet
    calc
      μ s = c⁻¹ * (c * μ s) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hcTop, one_mul]
      _ ≤ c⁻¹ * (g * ν s) := mul_le_mul_right atSet c⁻¹
      _ = (c⁻¹ * g) * ν s := (mul_assoc _ _ _).symm
  have coefficientFinite : c⁻¹ * g ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0) hgTop
  let K : NNReal := (c⁻¹ * g).toNNReal
  have coefficient : (K : ℝ≥0∞) = c⁻¹ * g := ENNReal.coe_toNNReal coefficientFinite
  have bounded : μ ≤ K • ν := by
    rw [← Measure.coe_nnreal_smul, coefficient]
    exact unscaled
  exact ⟨Measure.sigmaFinite_of_le (K • ν) bounded,
    Measure.absolutelyContinuous_of_le_smul unscaled⟩

theorem positive_weight_pairing
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν]
    (reader : α → β) (hreader : Measurable reader)
    (q : α → ℝ) (hq : Measurable q) (factor gain : ℝ) (positive : 0 < factor)
    (domination : ENNReal.ofReal factor •
      ((μ.withDensity (fun x => ENNReal.ofReal (q x))).map reader) ≤
        ENNReal.ofReal gain • ν)
    (phi : β → ℝ) (hphi : Measurable phi) (phiL1 : Integrable phi ν) :
    let target := (μ.withDensity (fun x => ENNReal.ofReal (q x))).map reader
    Integrable (fun b => phi b * (target.rnDeriv ν b).toReal) ν ∧
      Integrable (fun x => max (q x) 0 * phi (reader x)) μ ∧
      (∫ b, phi b * (target.rnDeriv ν b).toReal ∂ν) =
        ∫ x, max (q x) 0 * phi (reader x) ∂μ := by
  let weighted := μ.withDensity (fun x => ENNReal.ofReal (q x))
  let target := weighted.map reader
  have regularity := sigmaFinite_and_absolutelyContinuous_of_domination
    target ν (ENNReal.ofReal factor) (ENNReal.ofReal gain)
    (ENNReal.ofReal_ne_zero_iff.mpr positive) ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top domination
  letI : SigmaFinite target := regularity.1
  have targetAC : target ≪ ν := regularity.2
  have scaledL1 : Integrable phi (ENNReal.ofReal factor • target) :=
    (phiL1.smul_measure ENNReal.ofReal_ne_top).mono_measure domination
  have targetL1 : Integrable phi target :=
    (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr positive)
      ENNReal.ofReal_ne_top).mp scaledL1
  have pulledL1 : Integrable (fun x => phi (reader x)) weighted :=
    targetL1.comp_measurable hreader
  have sourceL1 : Integrable (fun x => max (q x) 0 * phi (reader x)) μ := by
    have converted := (integrable_withDensity_iff_integrable_smul' hq.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp pulledL1
    simpa only [ENNReal.toReal_ofReal', smul_eq_mul] using converted
  have derivativeL1 : Integrable (fun b => (target.rnDeriv ν b).toReal * phi b) ν :=
    (integrable_toReal_rnDeriv_mul_iff targetAC).mpr targetL1
  have boundaryL1 : Integrable (fun b => phi b * (target.rnDeriv ν b).toReal) ν := by
    simpa only [mul_comm] using derivativeL1
  refine ⟨boundaryL1, sourceL1, ?_⟩
  calc
    _ = ∫ b, (target.rnDeriv ν b).toReal * phi b ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun b => mul_comm _ _
    _ = ∫ b, phi b ∂target := integral_toReal_rnDeriv_mul targetAC
    _ = ∫ x, phi (reader x) ∂weighted :=
      integral_map hreader.aemeasurable hphi.aestronglyMeasurable
    _ = ∫ x, max (q x) 0 * phi (reader x) ∂μ := by
      change (∫ x, phi (reader x) ∂μ.withDensity (fun x => ENNReal.ofReal (q x))) = _
      simpa only [ENNReal.toReal_ofReal', smul_eq_mul] using
        integral_withDensity_eq_integral_toReal_smul hq.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
          (fun x => phi (reader x))

/-- The actual signed native RN function has the coefficient-one essential
bound and represents the SAME original source on every native-L1 test. -/
theorem exists_positive_scale_measurable_eLpNorm_and_pairing
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (data : MoleculeData) (_wellFormed : data.WellFormed)
        (F G : data.incidence.Atom) (_different : F ≠ G)
        (_exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
        (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
        (bond : data.incidence.Edge)
        (_bondForm : data.incidence.edgeForm bond = .bond)
        (_uniqueBond : ∀ edge : data.incidence.Edge,
          data.incidence.edgeForm edge = .bond → edge = bond)
        (_firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
        (_secondBond : (presentations G).topEdgeAtSlot 0 = bond)
        (_fixed_shape : ∀ edge : data.incidence.Edge,
          edge ∈ data.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
            edge = (presentations G).bottomEdgeAtSlot 1)
        (_noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
        (schedule : data.incidence.Definition73AtomLinearization)
        (_hCF : data.incidence.atomKind F = .C) (_hCG : data.incidence.atomKind G = .C)
        (Cstar : ℝ)
        (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
        (_hQ : Measurable Q) (_bound : ∀ originalState, |Q originalState| ≤ 1)
        (_support : ∀ originalState, Q originalState ≠ 0 →
          originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          (∀ edge : data.incidence.Edge,
            ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          epsilon ^ RawIncidence.upsilon d ≤ |originalState.2 F - originalState.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ RawIncidence.upsilon d ≤
              ‖(originalState.1 edge).2 - (originalState.1 edge').2‖)),
        let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
        let nativeVolume :=
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
        let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          definition73RestrictFixedPhase d data.incidence state.1
        let plus := (source.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
        let minus := (source.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
        let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
        let RQ := fun fixed => factor *
          ((plus.rnDeriv nativeVolume fixed).toReal - (minus.rnDeriv nativeVolume fixed).toReal)
        Measurable RQ ∧
          eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
            |Real.log epsilon| ^ (4 * Cstar + 1)) ∧
          ∀ phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ,
            Measurable phi → Integrable phi nativeVolume →
            Integrable (fun state => Q state * phi (reader state)) source ∧
              Integrable (fun fixed => phi fixed * RQ fixed) nativeVolume ∧
              (∫ fixed, phi fixed * RQ fixed ∂nativeVolume) =
                factor * ∫ state, Q state * phi (reader state) ∂source := by
  obtain ⟨epsilon0, positive, atMostOne, marginalGain⟩ :=
    OriginalNonserialCCActualLogMarginalGain.exists_positive_scale_normalized_rnDeriv_le_and_marginal_le_log
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG
    Cstar Q hQ bound support
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let nativeVolume : Measure Boundary := volume
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let plus := (source.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
  let minus := (source.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let difference := fun fixed : Boundary =>
    (plus.rnDeriv nativeVolume fixed).toReal - (minus.rnDeriv nativeVolume fixed).toReal
  let RQ := fun fixed : Boundary => factor * difference fixed
  let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)
  let positiveTest : Original → ℝ := fun state => max (Q state) 0
  let negativeTest : Original → ℝ := fun state => max (-Q state) 0
  have measurablePositive : Measurable positiveTest := hQ.max measurable_const
  have measurableNegative : Measurable negativeTest := hQ.neg.max measurable_const
  have positiveBound (state : Original) : |positiveTest state| ≤ 1 := by
    change |max (Q state) 0| ≤ 1
    rw [abs_of_nonneg (le_max_right (Q state) 0)]
    exact max_le ((le_abs_self (Q state)).trans (bound state)) (by norm_num)
  have negativeBound (state : Original) : |negativeTest state| ≤ 1 := by
    change |max (-Q state) 0| ≤ 1
    rw [abs_of_nonneg (le_max_right (-Q state) 0)]
    exact max_le ((neg_le_abs (Q state)).trans (bound state)) (by norm_num)
  have positiveSupport (state : Original) (nonzero : positiveTest state ≠ 0) :=
    support state (by
      intro zero
      exact nonzero (by simp only [positiveTest, zero, max_self]))
  have negativeSupport (state : Original) (nonzero : negativeTest state ≠ 0) :=
    support state (by
      intro zero
      exact nonzero (by simp only [negativeTest, zero, neg_zero, max_self]))
  have positiveWeight : (fun state => ENNReal.ofReal |positiveTest state|) =
      (fun state : Original => ENNReal.ofReal (Q state)) := by
    funext state
    change ENNReal.ofReal |max (Q state) 0| = ENNReal.ofReal (Q state)
    rw [abs_of_nonneg (le_max_right (Q state) 0), ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_zero]
  have negativeWeight : (fun state => ENNReal.ofReal |negativeTest state|) =
      (fun state : Original => ENNReal.ofReal (-Q state)) := by
    funext state
    change ENNReal.ofReal |max (-Q state) 0| = ENNReal.ofReal (-Q state)
    rw [abs_of_nonneg (le_max_right (-Q state) 0), ENNReal.ofReal_max,
      ENNReal.ofReal_zero, max_zero]
  have positiveGain := marginalGain epsilon he small data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
    schedule hCF hCG Cstar positiveTest measurablePositive positiveBound positiveSupport
  have negativeGain := marginalGain epsilon he small data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
    schedule hCF hCG Cstar negativeTest measurableNegative negativeBound negativeSupport
  rw [positiveWeight] at positiveGain
  rw [negativeWeight] at negativeGain
  change (∀ᵐ fixed ∂nativeVolume,
    ENNReal.ofReal factor * plus.rnDeriv nativeVolume fixed ≤ ENNReal.ofReal gain) ∧
    ENNReal.ofReal factor • plus ≤ ENNReal.ofReal gain • nativeVolume at positiveGain
  change (∀ᵐ fixed ∂nativeVolume,
    ENNReal.ofReal factor * minus.rnDeriv nativeVolume fixed ≤ ENNReal.ofReal gain) ∧
    ENNReal.ofReal factor • minus ≤ ENNReal.ofReal gain • nativeVolume at negativeGain
  have factorPositive : 0 < factor :=
    zpow_pos he (definition73AssociatedEpsilonExponent d data.incidence)
  have gainNonnegative : 0 ≤ gain :=
    mul_nonneg (Real.rpow_nonneg he.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  have measurableRQ : Measurable RQ :=
    measurable_const.mul
      ((ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv plus nativeVolume)).sub
        (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv minus nativeVolume)))
  have essentialBound : eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal gain := by
    rw [eLpNorm_exponent_top measurableRQ.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [positiveGain.1, negativeGain.1] with fixed positiveAt negativeAt
    have positiveReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top positiveAt
    have negativeReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top negativeAt
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal factorPositive.le,
      ENNReal.toReal_ofReal gainNonnegative] at positiveReal negativeReal
    have positiveNonnegative : 0 ≤ factor * (plus.rnDeriv nativeVolume fixed).toReal :=
      mul_nonneg factorPositive.le ENNReal.toReal_nonneg
    have negativeNonnegative : 0 ≤ factor * (minus.rnDeriv nativeVolume fixed).toReal :=
      mul_nonneg factorPositive.le ENNReal.toReal_nonneg
    change ‖factor * ((plus.rnDeriv nativeVolume fixed).toReal -
      (minus.rnDeriv nativeVolume fixed).toReal)‖ ≤ gain
    rw [Real.norm_eq_abs, mul_sub, abs_le]
    constructor <;> linarith only [positiveReal, negativeReal, positiveNonnegative, negativeNonnegative]
  change Measurable RQ ∧ eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal gain ∧ _
  refine ⟨measurableRQ, essentialBound, ?_⟩
  intro phi hphi phiL1
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite nativeVolume := by
    change SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have readerMeasurable : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  obtain ⟨positiveL1, sourcePositiveL1, positivePairing⟩ :=
    positive_weight_pairing source nativeVolume reader readerMeasurable Q hQ
      factor gain factorPositive positiveGain.2 phi hphi phiL1
  obtain ⟨negativeL1, sourceNegativeL1, negativePairing⟩ :=
    positive_weight_pairing source nativeVolume reader readerMeasurable (fun state => -Q state)
      hQ.neg factor gain factorPositive negativeGain.2 phi hphi phiL1
  have pointwise (state : Original) :
      max (Q state) 0 * phi (reader state) - max (-Q state) 0 * phi (reader state) =
        Q state * phi (reader state) := by
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have sourceL1 : Integrable (fun state => Q state * phi (reader state)) source :=
    (sourcePositiveL1.sub sourceNegativeL1).congr (Filter.Eventually.of_forall pointwise)
  have differenceL1 : Integrable (fun fixed => phi fixed * difference fixed) nativeVolume :=
    (positiveL1.sub negativeL1).congr (Filter.Eventually.of_forall fun fixed =>
      (mul_sub (phi fixed) _ _).symm)
  have differencePairing : (∫ fixed, phi fixed * difference fixed ∂nativeVolume) =
      ∫ state, Q state * phi (reader state) ∂source := by
    calc
      _ = ∫ fixed, phi fixed * (plus.rnDeriv nativeVolume fixed).toReal -
          phi fixed * (minus.rnDeriv nativeVolume fixed).toReal ∂nativeVolume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun fixed => mul_sub (phi fixed) _ _
      _ = (∫ fixed, phi fixed * (plus.rnDeriv nativeVolume fixed).toReal ∂nativeVolume) -
          (∫ fixed, phi fixed * (minus.rnDeriv nativeVolume fixed).toReal ∂nativeVolume) :=
        integral_sub positiveL1 negativeL1
      _ = (∫ state, max (Q state) 0 * phi (reader state) ∂source) -
          (∫ state, max (-Q state) 0 * phi (reader state) ∂source) := by
        rw [positivePairing, negativePairing]
      _ = ∫ state, max (Q state) 0 * phi (reader state) -
          max (-Q state) 0 * phi (reader state) ∂source :=
        (integral_sub sourcePositiveL1 sourceNegativeL1).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall pointwise)
  refine ⟨sourceL1, ?_, ?_⟩
  · exact (differenceL1.const_mul factor).congr (Filter.Eventually.of_forall fun fixed => by
      change factor * (phi fixed * difference fixed) = phi fixed * (factor * difference fixed)
      ring)
  · calc
      _ = ∫ fixed, factor * (phi fixed * difference fixed) ∂nativeVolume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun fixed => by
          change phi fixed * (factor * difference fixed) = factor * (phi fixed * difference fixed)
          ring
      _ = factor * (∫ fixed, phi fixed * difference fixed ∂nativeVolume) :=
        integral_const_mul factor _
      _ = factor * ∫ state, Q state * phi (reader state) ∂source := by rw [differencePairing]

end

end Boltzmann.Molecule.OriginalNonserialCCActualSignedRNPairing
