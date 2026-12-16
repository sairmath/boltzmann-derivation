module

public import Boltzmann.Estimates.OriginalFreeUpsilonActualLogMarginalGain
public import Boltzmann.Estimates.OriginalNonserialCCActualSignedRNPairing

/-!
# The actual signed native boundary pairing at every printed exponent


Locked Definition7.3/(7.6), Proposition9.3(2), printed78--82, Case3,
(9.23),(9.44)--(9.45). The SAME original positive and negative weighted
ALL-fixed marginals define the signed RN representative. The free real
exponent satisfies 0 < upsilon < 1/(6*d); the threshold is chosen before
upsilon, original geometry, real Cstar and Q. The literal logarithmic
exponent is 4*Cstar+1, with coefficient one.

Actual measure domination comes from C1429, not a supplied law. The
existing positive_weight_pairing theorem derives absolute continuity,
sigma-finiteness and both L1 facts from that domination. Thus every
measurable native-L1 real boundary test pairs with the SAME original
signed source, without a global source/Q integrability assumption.
The conclusion is an essential bound and exact weak native pairing,
not an every-fixed physical trace, unrestricted Delta or full P9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalFreeUpsilonActualSignedRNPairing

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

/-- The actual signed native RN function has the coefficient-one essential
bound and represents the SAME original source on every native-L1 test. -/
theorem exists_positive_scale_measurable_eLpNorm_and_pairing
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (upsilon : ℝ), 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)) →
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
          epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ upsilon ≤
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
          eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal (epsilon ^ upsilon *
            |Real.log epsilon| ^ (4 * Cstar + 1)) ∧
          ∀ phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ,
            Measurable phi → Integrable phi nativeVolume →
            Integrable (fun state => Q state * phi (reader state)) source ∧
              Integrable (fun fixed => phi fixed * RQ fixed) nativeVolume ∧
              (∫ fixed, phi fixed * RQ fixed ∂nativeVolume) =
                factor * ∫ state, Q state * phi (reader state) ∂source := by
  obtain ⟨epsilon0, positive, atMostOne, marginalGain⟩ :=
    OriginalFreeUpsilonActualLogMarginalGain.exists_positive_scale_normalized_rnDeriv_le_and_marginal_le_log
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small upsilon hupsilon data wellFormed F G different exhaustive presentations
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
  let gain := epsilon ^ upsilon * |Real.log epsilon| ^ (4 * Cstar + 1)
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
  have positiveGain := marginalGain epsilon he small upsilon hupsilon data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
    schedule hCF hCG Cstar positiveTest measurablePositive positiveBound positiveSupport
  have negativeGain := marginalGain epsilon he small upsilon hupsilon data wellFormed F G different exhaustive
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
    OriginalNonserialCCActualSignedRNPairing.positive_weight_pairing source nativeVolume reader readerMeasurable Q hQ
      factor gain factorPositive positiveGain.2 phi hphi phiL1
  obtain ⟨negativeL1, sourceNegativeL1, negativePairing⟩ :=
    OriginalNonserialCCActualSignedRNPairing.positive_weight_pairing source nativeVolume reader readerMeasurable (fun state => -Q state)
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

end Boltzmann.Molecule.OriginalFreeUpsilonActualSignedRNPairing
