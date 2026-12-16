module

public import Boltzmann.Estimates.OriginalNonserialCCLogNativeDensity
public import Boltzmann.Estimates.OriginalNonserialCCActualSignedRNPairing
public import Boltzmann.Estimates.OriginalNonserialCCCompactProfileGain

/-!
# The explicit signed native density represents the original profile distribution


Locked arXiv:2408.07818v3, Definition 7.3 and Remark 7.4, printed64--65,
and Proposition 9.3(2), Case 3, printed81--82, (9.23),(9.41)--(9.45).
The positive and negative representatives are obtained from the actual
normalized four-inverse marginal construction. Their real difference
represents the SAME original signed source, and hence the literal common
compact-profile distribution. The coefficient-one bound uses the fact
that both real parts lie in [0,gain], not their sum.

The three independently obtained thresholds are intersected before the
original geometry, cutoff exponent and tests. No equality of existential
scale witnesses, global source finiteness or Q-integrability is assumed.
The essential norm is native-volume L-infinity. This does not assert
profile convergence at every prescribed fixed tuple, extend the compact
profile limit to arbitrary discontinuous physical indicators, or replace
the actual paper exponent by an arbitrary upsilon.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCExplicitSignedProfileOutput

open MeasureTheory Filter HardSphere
open scoped ENNReal Topology

noncomputable section

private theorem normalized_density_toReal_ae
    {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [SigmaFinite ν]
    (factor : ℝ) (positive : 0 < factor) (rho : α → ℝ≥0∞) (hrho : Measurable rho)
    (law : ENNReal.ofReal factor • μ = ν.withDensity rho) :
    (fun x => (rho x).toReal) =ᵐ[ν]
      fun x => factor * (μ.rnDeriv ν x).toReal := by
  have unscaled : μ = ν.withDensity ((ENNReal.ofReal factor)⁻¹ • rho) := by
    calc
      μ = (ENNReal.ofReal factor)⁻¹ • (ENNReal.ofReal factor • μ) := by
        rw [smul_smul, ENNReal.inv_mul_cancel
          (ENNReal.ofReal_ne_zero_iff.mpr positive) ENNReal.ofReal_ne_top, one_smul]
      _ = (ENNReal.ofReal factor)⁻¹ • ν.withDensity rho := by rw [law]
      _ = ν.withDensity ((ENNReal.ofReal factor)⁻¹ • rho) :=
        (withDensity_smul _ hrho).symm
  have derivative : μ.rnDeriv ν =ᵐ[ν] (ENNReal.ofReal factor)⁻¹ • rho := by
    rw [unscaled]
    exact Measure.rnDeriv_withDensity ν (hrho.const_smul _)
  filter_upwards [derivative] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal positive.le, ← mul_assoc, mul_inv_cancel₀ positive.ne', one_mul]

/-- The original compact-profile distribution has an explicit signed native
representative, exact L1-test pairing and coefficient-one logarithmic bound. -/
theorem exists_positive_scale_explicit_signed_profile_output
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
        (_continuousQ : Continuous Q) (_compactQ : HasCompactSupport Q)
        (_bound : ∀ state, |Q state| ≤ 1)
        (_support : ∀ state, Q state ≠ 0 →
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖)),
        let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
        let nativeVolume :=
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
        let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          definition73RestrictFixedPhase d data.incidence state.1
        let plus := (source.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
        let minus := (source.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
        let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
        let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)
        ∃ rhoPlus rhoMinus : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞,
          Measurable rhoPlus ∧ Measurable rhoMinus ∧
          ENNReal.ofReal factor • plus = nativeVolume.withDensity rhoPlus ∧
          ENNReal.ofReal factor • minus = nativeVolume.withDensity rhoMinus ∧
          let representative := fun fixed => (rhoPlus fixed).toReal - (rhoMinus fixed).toReal
          Measurable representative ∧ (∀ fixed, |representative fixed| ≤ gain) ∧
          eLpNorm representative ∞ nativeVolume ≤ ENNReal.ofReal gain ∧
          (∀ phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ,
            Measurable phi → Integrable phi nativeVolume →
            Integrable (fun state => Q state * phi (reader state)) source ∧
              Integrable (fun fixed => phi fixed * representative fixed) nativeVolume ∧
              (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
                factor * ∫ state, Q state * phi (reader state) ∂source) ∧
          (∀ phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ,
            Continuous phi → HasCompactSupport phi →
            Tendsto (fun scale : ℝ => factor *
              ∫ input : Definition73RealAssociatedVariables d data.incidence ×
                  Definition73FixedPhaseConfiguration d data.incidence,
                (Q (definition73GlueFixedPhase d data.incidence input.2 input.1.1,
                    input.1.2) * phi input.2) *
                  (definition73AllEdgeProfileFluxProduct presentations epsilon
                    (definition73ScaledLocalResidualProfiles
                      (fun _ => definition73CanonicalLocalResidualProfile d) scale)
                    (definition73GlueFixedPhase d data.incidence input.2 input.1.1,
                      input.1.2)).toReal
                ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod nativeVolume))
              atTop (𝓝 (∫ fixed, phi fixed * representative fixed ∂nativeVolume))) := by
  obtain ⟨densityScale, densityPositive, densityAtMostOne, density⟩ :=
    OriginalNonserialCCLogNativeDensity.exists_positive_scale_log_native_density d hd n0 tau
  obtain ⟨pairingScale, pairingPositive, _pairingAtMostOne, rnPairing⟩ :=
    OriginalNonserialCCActualSignedRNPairing.exists_positive_scale_measurable_eLpNorm_and_pairing
      d hd n0 tau
  obtain ⟨profileScale, profilePositive, _profileAtMostOne, profile⟩ :=
    OriginalNonserialCCCompactProfileGain.exists_positive_scale_tendsto_profile_and_abs_boundary_test_le_log
      d hd n0 tau
  refine ⟨min densityScale (min pairingScale profileScale),
    lt_min densityPositive (lt_min pairingPositive profilePositive),
    (min_le_left _ _).trans densityAtMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations bond bondForm
    uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG Cstar Q continuousQ
    compactQ bound support
  have densitySmall := small.trans (min_le_left densityScale (min pairingScale profileScale))
  have pairingSmall := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have profileSmall := (small.trans (min_le_right _ _)).trans (min_le_right _ _)
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let nativeVolume : Measure Boundary := volume
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let plus := (source.withDensity (fun state => ENNReal.ofReal (Q state))).map reader
  let minus := (source.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)
  have positiveBound (state : Original) : ENNReal.ofReal (Q state) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal ((le_abs_self (Q state)).trans (bound state))
  have negativeBound (state : Original) : ENNReal.ofReal (-Q state) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal ((neg_le_abs (Q state)).trans (bound state))
  have positiveSupport (state : Original) (nonzero : ENNReal.ofReal (Q state) ≠ 0) :=
    support state (by intro zero; exact nonzero (by rw [zero, ENNReal.ofReal_zero]))
  have negativeSupport (state : Original) (nonzero : ENNReal.ofReal (-Q state) ≠ 0) :=
    support state (by intro zero; exact nonzero (by rw [zero, neg_zero, ENNReal.ofReal_zero]))
  obtain ⟨rhoPlus, plusMeasurable, plusLaw, _plusRN, plusBound⟩ := density epsilon he densitySmall
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
    secondBond fixed_shape noEmpty schedule hCF hCG Cstar (fun state => ENNReal.ofReal (Q state))
    continuousQ.measurable.ennreal_ofReal positiveBound positiveSupport
  obtain ⟨rhoMinus, minusMeasurable, minusLaw, _minusRN, minusBound⟩ := density epsilon he densitySmall
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
    secondBond fixed_shape noEmpty schedule hCF hCG Cstar (fun state => ENNReal.ofReal (-Q state))
    continuousQ.measurable.neg.ennreal_ofReal negativeBound negativeSupport
  change ENNReal.ofReal factor • plus = nativeVolume.withDensity rhoPlus at plusLaw
  change ENNReal.ofReal factor • minus = nativeVolume.withDensity rhoMinus at minusLaw
  let representative := fun fixed : Boundary => (rhoPlus fixed).toReal - (rhoMinus fixed).toReal
  let RQ := fun fixed : Boundary => factor *
    ((plus.rnDeriv nativeVolume fixed).toReal - (minus.rnDeriv nativeVolume fixed).toReal)
  have factorPositive : 0 < factor :=
    zpow_pos he (definition73AssociatedEpsilonExponent d data.incidence)
  have gainNonnegative : 0 ≤ gain :=
    mul_nonneg (Real.rpow_nonneg he.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite nativeVolume := by
    change SigmaFinite (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have positiveAE := normalized_density_toReal_ae plus nativeVolume factor factorPositive
    rhoPlus plusMeasurable plusLaw
  have negativeAE := normalized_density_toReal_ae minus nativeVolume factor factorPositive
    rhoMinus minusMeasurable minusLaw
  have sameRN : representative =ᵐ[nativeVolume] RQ := by
    filter_upwards [positiveAE, negativeAE] with fixed hp hm
    change (rhoPlus fixed).toReal - (rhoMinus fixed).toReal = _
    rw [hp, hm]
    exact (mul_sub factor _ _).symm
  have measurableRepresentative : Measurable representative :=
    (ENNReal.measurable_toReal.comp plusMeasurable).sub
      (ENNReal.measurable_toReal.comp minusMeasurable)
  have pointwise (fixed : Boundary) : |representative fixed| ≤ gain := by
    have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top (plusBound fixed)
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (minusBound fixed)
    rw [ENNReal.toReal_ofReal gainNonnegative] at hp hm
    change |(rhoPlus fixed).toReal - (rhoMinus fixed).toReal| ≤ gain
    rw [abs_le]
    constructor <;> linarith only [hp, hm,
      ENNReal.toReal_nonneg (a := rhoPlus fixed), ENNReal.toReal_nonneg (a := rhoMinus fixed)]
  have rnFacts := rnPairing epsilon he pairingSmall data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule
    hCF hCG Cstar Q continuousQ.measurable bound support
  change Measurable RQ ∧ eLpNorm RQ ∞ nativeVolume ≤ ENNReal.ofReal gain ∧ _ at rnFacts
  have essentialBound : eLpNorm representative ∞ nativeVolume ≤ ENNReal.ofReal gain := by
    rw [eLpNorm_congr_ae sameRN]
    exact rnFacts.2.1
  have pairing (phi : Boundary → ℝ) (hphi : Measurable phi) (phiL1 : Integrable phi nativeVolume) :
      Integrable (fun state => Q state * phi (reader state)) source ∧
        Integrable (fun fixed => phi fixed * representative fixed) nativeVolume ∧
        (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
          factor * ∫ state, Q state * phi (reader state) ∂source := by
    have facts := rnFacts.2.2 phi hphi phiL1
    have sameIntegrand : (fun fixed => phi fixed * representative fixed) =ᵐ[nativeVolume]
        fun fixed => phi fixed * RQ fixed := sameRN.mono fun fixed equality => congrArg (phi fixed * ·) equality
    exact ⟨facts.1, facts.2.1.congr sameIntegrand.symm,
      (integral_congr_ae sameIntegrand).trans facts.2.2⟩
  refine ⟨rhoPlus, rhoMinus, plusMeasurable, minusMeasurable, plusLaw, minusLaw,
    measurableRepresentative, pointwise, essentialBound, pairing, ?_⟩
  intro phi continuousPhi compactPhi
  have convergence := (profile epsilon he profileSmall data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG
    Cstar Q continuousQ compactQ bound support phi continuousPhi compactPhi).1
  have phiL1 : Integrable phi nativeVolume :=
    continuousPhi.integrable_of_hasCompactSupport compactPhi
  have target := (pairing phi continuousPhi.measurable phiL1).2.2
  change Tendsto _ atTop
    (𝓝 (factor * ∫ state, Q state * phi (reader state) ∂source)) at convergence
  rw [← target] at convergence
  exact convergence

end

end Boltzmann.Molecule.OriginalNonserialCCExplicitSignedProfileOutput
