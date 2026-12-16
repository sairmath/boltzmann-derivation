module

public import Boltzmann.Estimates.OriginalNonserialCCSharpUnitProfileOutput
public import Boltzmann.Molecule.OriginalSharpRawAmbientNorm

/-!
# Original sharp-time profile output with its own ambient input norm


Locked Definition7.3/Remark7.4, printed64--65, and Proposition9.3(2),
Case3, printed78--82. Continuity and compact support apply to the original
base test; the SAME literal sharp-time indicator test is not assumed
continuous. The open-domain/chart theorem bounds it at every raw point
by its OWN ordinary ambient essential norm. No ambient almost-everywhere
assertion is restricted to a singular source.

Dividing the base test by that norm preserves continuity and compactness,
and dividing its sharp test preserves all original nonzero support. At
norm zero, the sharp test vanishes at every point. A single scaling identity
then transports the actual positive/negative densities, source-product L1,
all native-L1 pairings and arbitrary valid common-profile limits. The
coefficient remains one, and the unit theorem's threshold is unchanged.

This proves a bounded representative for the same sharp-time distribution,
not an arbitrary discontinuous physical-input profile limit, an every-fixed
conditional trace, or an unrestricted Delta identity. All original fixed
labels, signed clocks and actual upsilon remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCSharpNormProfileOutput

open Classical MeasureTheory Filter HardSphere Set
open scoped ENNReal Topology

noncomputable section

private theorem scale_normalized_density
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (source : Measure A) (base : Measure B) (reader : A → B) (c b : ℝ≥0∞)
    (q : A → ℝ≥0∞) (rho : B → ℝ≥0∞) (hq : Measurable q) (hrho : Measurable rho)
    (hreader : Measurable reader)
    (law : c • (source.withDensity q).map reader = base.withDensity rho) :
    c • (source.withDensity (fun x => b * q x)).map reader =
      base.withDensity (fun x => b * rho x) := by
  change c • (source.withDensity (b • q)).map reader = base.withDensity (b • rho)
  rw [withDensity_smul b hq, Measure.map_smul _ hreader.aemeasurable,
    smul_comm c b, law, withDensity_smul b hrho]

/-- The original sharp-time test has explicit signed output bounded by its
own ambient norm, with the same native-L1 and common-profile pairings. -/
theorem exists_positive_scale_sharp_norm_profile_output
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
        (baseQ : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
        (_continuousQ : Continuous baseQ) (_compactQ : HasCompactSupport baseQ)
        (_support : ∀ state,
          ({state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
            state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator baseQ) state ≠ 0 →
          (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
          epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
          (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
            edge ≠ edge' →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
            (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
            epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖)),
        let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator baseQ
        let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
        let nativeVolume :=
          (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
        let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d data.incidence)).prod
          (volume : Measure (Definition73RealAtomTimes data.incidence))
        let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          definition73RestrictFixedPhase d data.incidence state.1
        let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
        let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)
        MemLp sharpQ ∞ rawAmbient ∧
        ∃ rhoPlus rhoMinus : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞,
          Measurable rhoPlus ∧ Measurable rhoMinus ∧
          ENNReal.ofReal factor •
            (source.withDensity (fun state => ENNReal.ofReal (sharpQ state))).map reader =
              nativeVolume.withDensity rhoPlus ∧
          ENNReal.ofReal factor •
            (source.withDensity (fun state => ENNReal.ofReal (-sharpQ state))).map reader =
              nativeVolume.withDensity rhoMinus ∧
          let representative := fun fixed => (rhoPlus fixed).toReal - (rhoMinus fixed).toReal
          Measurable representative ∧
          (∀ fixed, |representative fixed| ≤ gain * lpNorm sharpQ ∞ rawAmbient) ∧
          eLpNorm representative ∞ nativeVolume ≤
            ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient ∧
          (∀ phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ,
            Measurable phi → Integrable phi nativeVolume →
            Integrable (fun state => sharpQ state * phi (reader state)) source ∧
              Integrable (fun fixed => phi fixed * representative fixed) nativeVolume ∧
              (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
                factor * ∫ state, sharpQ state * phi (reader state) ∂source) ∧
          (∀ phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ,
            Continuous phi → HasCompactSupport phi →
            ∀ profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ,
              (∀ atom point, 0 ≤ profiles atom point) →
              (∀ atom, HasCompactSupport (profiles atom)) →
              (∀ atom, ∫ point, profiles atom point = 1) →
            Tendsto (fun scale : ℝ => factor *
              ∫ input : Definition73RealAssociatedVariables d data.incidence ×
                  Definition73FixedPhaseConfiguration d data.incidence,
                (sharpQ (definition73GlueFixedPhase d data.incidence input.2 input.1.1,
                    input.1.2) * phi input.2) *
                  (definition73AllEdgeProfileFluxProduct presentations epsilon
                    (definition73ScaledLocalResidualProfiles profiles scale)
                    (definition73GlueFixedPhase d data.incidence input.2 input.1.1,
                      input.1.2)).toReal
                ∂((definition73RealAssociatedLebesgueVolume d data.incidence).prod nativeVolume))
              atTop (𝓝 (∫ fixed, phi fixed * representative fixed ∂nativeVolume))) := by
  obtain ⟨epsilon0, positive, atMostOne, output⟩ :=
    OriginalNonserialCCSharpUnitProfileOutput.exists_positive_scale_sharp_unit_profile_output
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations bond bondForm
    uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG Cstar baseQ continuousQ
    compactQ support
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let rawEvent : Set Original := {state |
    state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
  let sharpQ : Original → ℝ := rawEvent.indicator baseQ
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let nativeVolume : Measure Boundary := volume
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d data.incidence)).prod
    (volume : Measure (Definition73RealAtomTimes data.incidence))
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)
  have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
    d data.incidence data.layers tau baseQ continuousQ compactQ
  change MemLp sharpQ ∞ rawAmbient ∧
    (∀ state, |sharpQ state| ≤ lpNorm sharpQ ∞ rawAmbient) at ambientFacts
  let B := lpNorm sharpQ ∞ rawAmbient
  have nonnegativeB : 0 ≤ B := lpNorm_nonneg
  let unitBase : Original → ℝ := fun state => baseQ state / B
  let unitSharp : Original → ℝ := rawEvent.indicator unitBase
  have unitContinuous : Continuous unitBase := continuousQ.div_const B
  have unitCompact : HasCompactSupport unitBase :=
    compactQ.comp_left (g := fun value : ℝ => value / B) (by simp)
  have eventMeasurable : MeasurableSet rawEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd
  have unitMeasurable : Measurable unitSharp :=
    unitContinuous.measurable.indicator eventMeasurable
  have unitSharpEq (state : Original) : unitSharp state = sharpQ state / B := by
    by_cases member : state ∈ rawEvent
    · simp only [unitSharp, sharpQ, Set.indicator_of_mem member, unitBase]
    · simp only [unitSharp, sharpQ, Set.indicator_of_notMem member, zero_div]
  have unitBound (state : Original) : |unitSharp state| ≤ 1 := by
    rw [unitSharpEq]
    by_cases zero : B = 0
    · simp only [zero, div_zero, abs_zero, zero_le_one]
    · have positiveB : 0 < B := lt_of_le_of_ne nonnegativeB (Ne.symm zero)
      rw [abs_div, abs_of_pos positiveB]
      exact (div_le_one positiveB).mpr (ambientFacts.2 state)
  have testScaling (state : Original) : sharpQ state = B * unitSharp state := by
    rw [unitSharpEq]
    by_cases zero : B = 0
    · have valueBound : |sharpQ state| ≤ B := ambientFacts.2 state
      rw [zero] at valueBound
      have valueZero : sharpQ state = 0 :=
        abs_eq_zero.mp (le_antisymm valueBound (abs_nonneg _))
      simp only [zero, zero_mul, valueZero]
    · exact (div_mul_cancel₀ (sharpQ state) zero).symm.trans (mul_comm _ _)
  have unitSupport (state : Original) (nonzero : unitSharp state ≠ 0) :=
    support state (by
      intro zero
      change sharpQ state = 0 at zero
      exact nonzero (by rw [unitSharpEq, zero, zero_div]))
  obtain ⟨rhoP, rhoM, measurableP, measurableM, lawP, lawM, _unitRepresentativeMeasurable,
      unitPointwise, _unitEssential, unitPairing, unitProfile⟩ := output epsilon he small data
    wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule hCF hCG Cstar unitBase unitContinuous unitCompact unitBound unitSupport
  let unitRepresentative := fun fixed : Boundary => (rhoP fixed).toReal - (rhoM fixed).toReal
  let rhoPlus := fun fixed => ENNReal.ofReal B * rhoP fixed
  let rhoMinus := fun fixed => ENNReal.ofReal B * rhoM fixed
  let representative := fun fixed : Boundary => (rhoPlus fixed).toReal - (rhoMinus fixed).toReal
  have representativeScaling (fixed : Boundary) :
      representative fixed = B * unitRepresentative fixed := by
    dsimp only [representative, rhoPlus, rhoMinus, unitRepresentative]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal nonnegativeB]
    ring
  have positiveWeight : (fun state => ENNReal.ofReal (sharpQ state)) =
      (fun state => ENNReal.ofReal B * ENNReal.ofReal (unitSharp state)) := by
    funext state
    rw [testScaling state, ENNReal.ofReal_mul nonnegativeB]
  have negativeWeight : (fun state => ENNReal.ofReal (-sharpQ state)) =
      (fun state => ENNReal.ofReal B * ENNReal.ofReal (-unitSharp state)) := by
    funext state
    rw [testScaling state, ← mul_neg, ENNReal.ofReal_mul nonnegativeB]
  have plusLaw := scale_normalized_density source nativeVolume reader (ENNReal.ofReal factor)
    (ENNReal.ofReal B) (fun state => ENNReal.ofReal (unitSharp state)) rhoP
    unitMeasurable.ennreal_ofReal measurableP
    ((measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst) lawP
  have minusLaw := scale_normalized_density source nativeVolume reader (ENNReal.ofReal factor)
    (ENNReal.ofReal B) (fun state => ENNReal.ofReal (-unitSharp state)) rhoM
    unitMeasurable.neg.ennreal_ofReal measurableM
    ((measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst) lawM
  rw [← positiveWeight] at plusLaw
  rw [← negativeWeight] at minusLaw
  have measurablePlus : Measurable rhoPlus := measurable_const.mul measurableP
  have measurableMinus : Measurable rhoMinus := measurable_const.mul measurableM
  have representativeMeasurable : Measurable representative :=
    (ENNReal.measurable_toReal.comp measurablePlus).sub
      (ENNReal.measurable_toReal.comp measurableMinus)
  have pointwise (fixed : Boundary) : |representative fixed| ≤ gain * B := by
    rw [representativeScaling, abs_mul, abs_of_nonneg nonnegativeB, mul_comm gain B]
    exact mul_le_mul_of_nonneg_left (unitPointwise fixed) nonnegativeB
  have essential : eLpNorm representative ∞ nativeVolume ≤
      ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
    have realBound : eLpNorm representative ∞ nativeVolume ≤ ENNReal.ofReal (gain * B) := by
      rw [eLpNorm_exponent_top representativeMeasurable.aestronglyMeasurable]
      apply eLpNormEssSup_le_of_ae_bound
      exact Filter.Eventually.of_forall fun fixed => by
        simpa only [Real.norm_eq_abs] using pointwise fixed
    have scalar : ENNReal.ofReal (gain * B) =
        ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
      rw [mul_comm gain B, ENNReal.ofReal_mul nonnegativeB]
      change ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient) * ENNReal.ofReal gain = _
      rw [ofReal_lpNorm ambientFacts.1, mul_comm]
    exact realBound.trans_eq scalar
  have pairing (phi : Boundary → ℝ) (hphi : Measurable phi) (phiL1 : Integrable phi nativeVolume) :
      Integrable (fun state => sharpQ state * phi (reader state)) source ∧
        Integrable (fun fixed => phi fixed * representative fixed) nativeVolume ∧
        (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
          factor * ∫ state, sharpQ state * phi (reader state) ∂source := by
    have facts := unitPairing phi hphi phiL1
    have sourceEq : (fun state => sharpQ state * phi (reader state)) =
        (fun state => B * (unitSharp state * phi (reader state))) := by
      funext state
      rw [testScaling state]
      ring
    have boundaryEq : (fun fixed => phi fixed * representative fixed) =
        (fun fixed => B * (phi fixed * unitRepresentative fixed)) := by
      funext fixed
      rw [representativeScaling]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [sourceEq]
      exact facts.1.const_mul B
    · rw [boundaryEq]
      exact facts.2.1.const_mul B
    · rw [sourceEq, boundaryEq, integral_const_mul, integral_const_mul, facts.2.2]
      ring
  refine ⟨ambientFacts.1, rhoPlus, rhoMinus, measurablePlus, measurableMinus, plusLaw, minusLaw,
    representativeMeasurable, pointwise, essential, pairing, ?_⟩
  intro phi continuousPhi compactPhi profiles nonnegative compactProfiles unitMass
  let X := Definition73RealAssociatedVariables d data.incidence × Boundary
  let jointVolume := (definition73RealAssociatedLebesgueVolume d data.incidence).prod nativeVolume
  let decoded := fun input : X =>
    (definition73GlueFixedPhase d data.incidence input.2 input.1.1, input.1.2)
  let weight := fun (scale : ℝ) (input : X) =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (definition73ScaledLocalResidualProfiles profiles scale) (decoded input)).toReal
  have convergence := unitProfile phi continuousPhi compactPhi profiles nonnegative compactProfiles unitMass
  change Tendsto (fun scale : ℝ => factor *
    ∫ input : X, (unitSharp (decoded input) * phi input.2) * weight scale input ∂jointVolume)
    atTop (𝓝 (∫ fixed, phi fixed * unitRepresentative fixed ∂nativeVolume)) at convergence
  change Tendsto (fun scale : ℝ => factor *
    ∫ input : X, (sharpQ (decoded input) * phi input.2) * weight scale input ∂jointVolume)
    atTop (𝓝 (∫ fixed, phi fixed * representative fixed ∂nativeVolume))
  have approximantScaling (scale : ℝ) :
      factor * (∫ input : X, (sharpQ (decoded input) * phi input.2) * weight scale input ∂jointVolume) =
      B * (factor * ∫ input : X,
        (unitSharp (decoded input) * phi input.2) * weight scale input ∂jointVolume) := by
    calc
      _ = factor * ∫ input : X,
          B * ((unitSharp (decoded input) * phi input.2) * weight scale input) ∂jointVolume := by
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun input => by
          dsimp only
          rw [testScaling]
          ring
      _ = _ := by rw [integral_const_mul]; ring
  have targetScaling : (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
      B * ∫ fixed, phi fixed * unitRepresentative fixed ∂nativeVolume := by
    calc
      _ = ∫ fixed, B * (phi fixed * unitRepresentative fixed) ∂nativeVolume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun fixed => by
          dsimp only
          rw [representativeScaling]
          ring
      _ = _ := integral_const_mul _ _
  simp_rw [approximantScaling]
  rw [targetScaling]
  exact convergence.const_mul B

end

end Boltzmann.Molecule.OriginalNonserialCCSharpNormProfileOutput
