module

public import Boltzmann.Estimates.OriginalNonserialCCExplicitSignedProfileOutput
public import Boltzmann.Molecule.Definition73OriginalSharpDomainAmbientNorm

/-!
# The original compact profile output with its own ambient input norm


Locked Definition 7.3/Remark 7.4, printed64--65, and Proposition 9.3(2),
Case 3, printed78--82, especially the input norm in (9.25).
The original compact continuous Q is bounded POINTWISE by its own ambient
essential norm, using the existing sharp-domain/chart theorem and the
original D support. No ambient AE assertion is restricted to a singular
source. The zero-norm case forces the SAME Q to vanish everywhere.

Normalizing Q by that norm preserves its original nonzero support. Scaling
the actual positive/negative density witnesses back gives their exact
normalized marginal laws, signed pairing and literal common-profile limit.
The coefficient remains one. The threshold is exactly the unit theorem's,
before original geometry, real Cstar and Q. No global source finiteness or
input L1 premise is introduced. This remains the continuous compact,
actual-upsilon, common-profile subclass, not arbitrary discontinuous
physical inputs or every-prescribed-fiber convergence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCAmbientNormProfileOutput

open Classical MeasureTheory Filter HardSphere NonfullFixedCoordinateTransfer
open scoped ENNReal Topology

noncomputable section

private theorem original_pointwise_norm_bound
    (d : ℕ) (M : RawIncidence) (layers : LayerData M) (tau : PositiveLayerWidth)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ)
    (continuousQ : Continuous Q) (compactQ : HasCompactSupport Q)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain layers tau) :
    let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
      (volume : Measure (Definition73RealAtomTimes M))
    MemLp Q ∞ rawAmbient ∧ ∀ state, |Q state| ≤ lpNorm Q ∞ rawAmbient := by
  let chart := nonfullFixedCoordinateMeasurableEquiv (d := d) (M := M)
  let X := Definition73RealAssociatedVariables d M × Definition73FixedPhaseConfiguration d M
  let jointQ : X → ℝ := fun input => Q (chart.symm input)
  let event : Set X := {input | input.1.2 ∈ definition73RealAssociatedTimeDomain layers tau}
  let sharpQ := event.indicator jointQ
  let ambient := (definition73RealAssociatedLebesgueVolume d M).prod
    (volume : Measure (Definition73FixedPhaseConfiguration d M))
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d M)).prod
    (volume : Measure (Definition73RealAtomTimes M))
  have pullbackEq : (fun state => sharpQ (chart state)) = Q := by
    funext state
    by_cases member : state.2 ∈ definition73RealAssociatedTimeDomain layers tau
    · have inside : chart state ∈ event := member
      change event.indicator jointQ (chart state) = Q state
      rw [Set.indicator_of_mem inside]
      exact congrArg Q (chart.symm_apply_apply state)
    · have outside : chart state ∉ event := member
      have zero : Q state = 0 := by
        by_contra nonzero
        exact member (support state nonzero)
      change event.indicator jointQ (chart state) = Q state
      rw [Set.indicator_of_notMem outside, zero]
  have jointContinuous : Continuous jointQ :=
    continuousQ.comp continuous_nonfullFixedCoordinateMeasurableEquiv_symm
  have jointCompact : HasCompactSupport jointQ :=
    compactQ.comp_homeomorph (nonfullFixedCoordinateHomeomorph (d := d) (M := M)).symm
  have bridge := OriginalSharpDomainAmbientNorm.memLp_pointwise_bound_and_raw_norm_eq
    d M layers tau jointQ jointContinuous jointCompact
  change MemLp sharpQ ∞ ambient ∧
    (∀ state, |sharpQ (chart state)| ≤ lpNorm sharpQ ∞ ambient) ∧
    lpNorm (fun state => sharpQ (chart state)) ∞ rawAmbient = lpNorm sharpQ ∞ ambient at bridge
  have rawMem := bridge.1.comp_measurePreserving
    (NonfullFixedJointVolume.measurePreserving_nonfullFixedCoordinateMeasurableEquiv d M)
  change MemLp (fun state => sharpQ (chart state)) ∞ rawAmbient at rawMem
  rw [pullbackEq] at rawMem
  refine ⟨rawMem, ?_⟩
  intro state
  have normEq := bridge.2.2
  rw [pullbackEq] at normEq
  rw [normEq]
  simpa only [congrFun pullbackEq state] using bridge.2.1 state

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

/-- The SAME original compact input has an explicit signed profile output
bounded by its own ordinary ambient L-infinity norm, with no supplied unit bound. -/
theorem exists_positive_scale_ambient_norm_profile_output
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
        let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d data.incidence)).prod
          (volume : Measure (Definition73RealAtomTimes data.incidence))
        let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          definition73RestrictFixedPhase d data.incidence state.1
        let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
        let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)
        MemLp Q ∞ rawAmbient ∧
        ∃ rhoPlus rhoMinus : Definition73FixedPhaseConfiguration d data.incidence → ℝ≥0∞,
          Measurable rhoPlus ∧ Measurable rhoMinus ∧
          ENNReal.ofReal factor •
            (source.withDensity (fun state => ENNReal.ofReal (Q state))).map reader =
              nativeVolume.withDensity rhoPlus ∧
          ENNReal.ofReal factor •
            (source.withDensity (fun state => ENNReal.ofReal (-Q state))).map reader =
              nativeVolume.withDensity rhoMinus ∧
          let representative := fun fixed => (rhoPlus fixed).toReal - (rhoMinus fixed).toReal
          Measurable representative ∧
          (∀ fixed, |representative fixed| ≤ lpNorm Q ∞ rawAmbient * gain) ∧
          eLpNorm representative ∞ nativeVolume ≤ ENNReal.ofReal gain * eLpNorm Q ∞ rawAmbient ∧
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
  obtain ⟨epsilon0, positive, atMostOne, output⟩ :=
    OriginalNonserialCCExplicitSignedProfileOutput.exists_positive_scale_explicit_signed_profile_output
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations bond bondForm
    uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG Cstar Q continuousQ
    compactQ support
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let nativeVolume : Measure Boundary := volume
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d data.incidence)).prod
    (volume : Measure (Definition73RealAtomTimes data.incidence))
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)
  have ambientFacts := original_pointwise_norm_bound d data.incidence data.layers tau Q
    continuousQ compactQ (fun state nonzero => (support state nonzero).1)
  change MemLp Q ∞ rawAmbient ∧ (∀ state, |Q state| ≤ lpNorm Q ∞ rawAmbient) at ambientFacts
  let B := lpNorm Q ∞ rawAmbient
  have nonnegativeB : 0 ≤ B := lpNorm_nonneg
  let unitQ : Original → ℝ := fun state => Q state / B
  have unitContinuous : Continuous unitQ := continuousQ.div_const B
  have unitCompact : HasCompactSupport unitQ :=
    compactQ.comp_left (g := fun value : ℝ => value / B) (by simp)
  have unitBound (state : Original) : |unitQ state| ≤ 1 := by
    by_cases zero : B = 0
    · simp only [unitQ, zero, div_zero, abs_zero, zero_le_one]
    · have positiveB : 0 < B := lt_of_le_of_ne nonnegativeB (Ne.symm zero)
      rw [show unitQ state = Q state / B from rfl, abs_div, abs_of_pos positiveB]
      exact (div_le_one positiveB).mpr (ambientFacts.2 state)
  have testScaling (state : Original) : Q state = B * unitQ state := by
    by_cases zero : B = 0
    · have valueBound : |Q state| ≤ B := ambientFacts.2 state
      rw [zero] at valueBound
      have valueZero : Q state = 0 := abs_eq_zero.mp (le_antisymm valueBound (abs_nonneg _))
      simp only [zero, zero_mul, valueZero]
    · change Q state = B * (Q state / B)
      exact (div_mul_cancel₀ (Q state) zero).symm.trans (mul_comm _ _)
  have unitSupport (state : Original) (nonzero : unitQ state ≠ 0) :=
    support state (by intro zero; exact nonzero (by simp only [unitQ, zero, zero_div]))
  obtain ⟨rhoP, rhoM, measurableP, measurableM, lawP, lawM, _unitMeasurable,
      unitPointwise, _unitEssential, unitPairing, unitProfile⟩ := output epsilon he small data
    wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond secondBond
    fixed_shape noEmpty schedule hCF hCG Cstar unitQ unitContinuous unitCompact unitBound unitSupport
  let unitRepresentative := fun fixed : Boundary => (rhoP fixed).toReal - (rhoM fixed).toReal
  let rhoPlus := fun fixed => ENNReal.ofReal B * rhoP fixed
  let rhoMinus := fun fixed => ENNReal.ofReal B * rhoM fixed
  let representative := fun fixed : Boundary => (rhoPlus fixed).toReal - (rhoMinus fixed).toReal
  have representativeScaling (fixed : Boundary) :
      representative fixed = B * unitRepresentative fixed := by
    dsimp only [representative, rhoPlus, rhoMinus, unitRepresentative]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal nonnegativeB]
    ring
  have positiveWeight : (fun state => ENNReal.ofReal (Q state)) =
      (fun state => ENNReal.ofReal B * ENNReal.ofReal (unitQ state)) := by
    funext state
    rw [testScaling state, ENNReal.ofReal_mul nonnegativeB]
  have negativeWeight : (fun state => ENNReal.ofReal (-Q state)) =
      (fun state => ENNReal.ofReal B * ENNReal.ofReal (-unitQ state)) := by
    funext state
    rw [testScaling state, ← mul_neg, ENNReal.ofReal_mul nonnegativeB]
  have plusLaw := scale_normalized_density source nativeVolume reader (ENNReal.ofReal factor)
    (ENNReal.ofReal B) (fun state => ENNReal.ofReal (unitQ state)) rhoP
    unitContinuous.measurable.ennreal_ofReal measurableP
    ((measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst) lawP
  have minusLaw := scale_normalized_density source nativeVolume reader (ENNReal.ofReal factor)
    (ENNReal.ofReal B) (fun state => ENNReal.ofReal (-unitQ state)) rhoM
    unitContinuous.measurable.neg.ennreal_ofReal measurableM
    ((measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst) lawM
  rw [← positiveWeight] at plusLaw
  rw [← negativeWeight] at minusLaw
  have measurablePlus : Measurable rhoPlus := measurable_const.mul measurableP
  have measurableMinus : Measurable rhoMinus := measurable_const.mul measurableM
  have representativeMeasurable : Measurable representative :=
    (ENNReal.measurable_toReal.comp measurablePlus).sub
      (ENNReal.measurable_toReal.comp measurableMinus)
  have pointwise (fixed : Boundary) : |representative fixed| ≤ B * gain := by
    rw [representativeScaling, abs_mul, abs_of_nonneg nonnegativeB]
    exact mul_le_mul_of_nonneg_left (unitPointwise fixed) nonnegativeB
  have essential : eLpNorm representative ∞ nativeVolume ≤
      ENNReal.ofReal gain * eLpNorm Q ∞ rawAmbient := by
    have realBound : eLpNorm representative ∞ nativeVolume ≤ ENNReal.ofReal (B * gain) := by
      rw [eLpNorm_exponent_top representativeMeasurable.aestronglyMeasurable]
      apply eLpNormEssSup_le_of_ae_bound
      exact Filter.Eventually.of_forall fun fixed => by
        simpa only [Real.norm_eq_abs] using pointwise fixed
    have scalar : ENNReal.ofReal (B * gain) =
        ENNReal.ofReal gain * eLpNorm Q ∞ rawAmbient := by
      rw [ENNReal.ofReal_mul nonnegativeB]
      change ENNReal.ofReal (lpNorm Q ∞ rawAmbient) * ENNReal.ofReal gain = _
      rw [ofReal_lpNorm ambientFacts.1, mul_comm]
    exact realBound.trans_eq scalar
  have pairing (phi : Boundary → ℝ) (hphi : Measurable phi) (phiL1 : Integrable phi nativeVolume) :
      Integrable (fun state => Q state * phi (reader state)) source ∧
        Integrable (fun fixed => phi fixed * representative fixed) nativeVolume ∧
        (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
          factor * ∫ state, Q state * phi (reader state) ∂source := by
    have facts := unitPairing phi hphi phiL1
    have sourceEq : (fun state => Q state * phi (reader state)) =
        (fun state => B * (unitQ state * phi (reader state))) := by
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
  intro phi continuousPhi compactPhi
  let X := Definition73RealAssociatedVariables d data.incidence × Boundary
  let jointVolume := (definition73RealAssociatedLebesgueVolume d data.incidence).prod nativeVolume
  let decoded := fun input : X =>
    (definition73GlueFixedPhase d data.incidence input.2 input.1.1, input.1.2)
  let weight := fun (scale : ℝ) (input : X) =>
    (definition73AllEdgeProfileFluxProduct presentations epsilon
      (definition73ScaledLocalResidualProfiles
        (fun _ => definition73CanonicalLocalResidualProfile d) scale) (decoded input)).toReal
  have convergence := unitProfile phi continuousPhi compactPhi
  change Tendsto (fun scale : ℝ => factor *
    ∫ input : X, (unitQ (decoded input) * phi input.2) * weight scale input ∂jointVolume)
    atTop (𝓝 (∫ fixed, phi fixed * unitRepresentative fixed ∂nativeVolume)) at convergence
  change Tendsto (fun scale : ℝ => factor *
    ∫ input : X, (Q (decoded input) * phi input.2) * weight scale input ∂jointVolume)
    atTop (𝓝 (∫ fixed, phi fixed * representative fixed ∂nativeVolume))
  have approximantScaling (scale : ℝ) :
      factor * (∫ input : X, (Q (decoded input) * phi input.2) * weight scale input ∂jointVolume) =
      B * (factor * ∫ input : X,
        (unitQ (decoded input) * phi input.2) * weight scale input ∂jointVolume) := by
    calc
      _ = factor * ∫ input : X,
          B * ((unitQ (decoded input) * phi input.2) * weight scale input) ∂jointVolume := by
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

end Boltzmann.Molecule.OriginalNonserialCCAmbientNormProfileOutput
