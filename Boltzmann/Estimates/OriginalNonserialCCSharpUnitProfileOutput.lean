module

public import Boltzmann.Estimates.OriginalNonserialCCMeasurableSignedOutput
public import Boltzmann.Molecule.OriginalNonserialCCSharpBoundaryProfileLimit

/-!
# Explicit signed output of the original sharp-time compact profile test


Locked arXiv:2408.07818v3, Definition 7.3/Remark 7.4, printed64--65,
and Proposition 9.3(2), Case3, printed78--82, (9.23),(9.41)--(9.45).
The actual measurable signed-output theorem is applied to the literal
strict-time indicator of a continuous compact ORIGINAL raw base test.
The sharp test is measurable, but is NOT assumed continuous. Its original
D support is derived from the indicator, while the displayed original
velocity/clock separation and unit bound remain explicit assumptions.

The SAME positive/negative normalized marginal densities give all-point
coefficient-one bounds, native-L1 boundary pairing and the common-profile
distribution limit. The latter uses actual unwindowed frontier nullity
through the raw sharp-boundary profile theorem. Profiles may be any
nonnegative compact unit-mass family at one common real scale.

The threshold is exactly the measurable signed-output threshold, before
epsilon, geometry, real Cstar and baseQ. No additional profile scale,
source law, global input L1 or finite-total-source premise is supplied.
Only the strict-time indicator is allowed to be discontinuous here; this
does not claim an arbitrary measurable physical-input profile limit or
an every-prescribed-fiber/Delta identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCSharpUnitProfileOutput

open MeasureTheory Filter HardSphere Set
open scoped ENNReal Topology

noncomputable section

/-- The literal sharp-time test has the SAME explicit signed native output
and common-profile pairing, without continuity of the sharp test. -/
theorem exists_positive_scale_sharp_unit_profile_output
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
        (_bound : ∀ state,
          |({state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
            state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator baseQ) state| ≤ 1)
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
        let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
          definition73RestrictFixedPhase d data.incidence state.1
        let plus := (source.withDensity (fun state => ENNReal.ofReal (sharpQ state))).map reader
        let minus := (source.withDensity (fun state => ENNReal.ofReal (-sharpQ state))).map reader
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
    OriginalNonserialCCMeasurableSignedOutput.exists_positive_scale_explicit_signed_output
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations bond bondForm
    uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG Cstar baseQ
    continuousQ compactQ bound support
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let Boundary := Definition73FixedPhaseConfiguration d data.incidence
  let rawEvent : Set Original := {state |
    state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
  let sharpQ : Original → ℝ := rawEvent.indicator baseQ
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let nativeVolume : Measure Boundary := volume
  let reader := fun state : Original => definition73RestrictFixedPhase d data.incidence state.1
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  have eventMeasurable : MeasurableSet rawEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage measurable_snd
  have measurableSharp : Measurable sharpQ := continuousQ.measurable.indicator eventMeasurable
  have originalSupport (state : Original) (nonzero : sharpQ state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
        (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
        epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
        (∀ (atom : data.incidence.Atom) (edge edge' : data.incidence.Edge),
          edge ≠ edge' →
          (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge) →
          (∃ side, data.incidence.EdgeAtAtomOnSide atom side edge') →
          epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖) := by
    have member : state ∈ rawEvent := by
      by_contra outside
      exact nonzero (by simp only [sharpQ, Set.indicator_of_notMem outside])
    exact ⟨member, support state nonzero⟩
  obtain ⟨rhoPlus, rhoMinus, plusMeasurable, minusMeasurable, plusLaw, minusLaw,
      representativeMeasurable, pointwise, essentialBound, pairing⟩ :=
    output epsilon he small data wellFormed F G different exhaustive presentations bond bondForm
      uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG Cstar
      sharpQ measurableSharp bound originalSupport
  let representative := fun fixed : Boundary => (rhoPlus fixed).toReal - (rhoMinus fixed).toReal
  refine ⟨rhoPlus, rhoMinus, plusMeasurable, minusMeasurable, plusLaw, minusLaw,
    representativeMeasurable, pointwise, essentialBound, pairing, ?_⟩
  intro phi continuousPhi compactPhi profiles nonnegative compactProfiles unitMass
  have phiL1 : Integrable phi nativeVolume :=
    continuousPhi.integrable_of_hasCompactSupport compactPhi
  have target := (pairing phi continuousPhi.measurable phiL1).2.2
  have convergence := OriginalNonserialCCSharpBoundaryProfileLimit.tendsto_sharp_profile_boundary_pairing
    data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
    firstBond secondBond noEmpty schedule tau (lt_of_lt_of_le Nat.zero_lt_two hd) he
    baseQ continuousQ compactQ phi continuousPhi profiles nonnegative compactProfiles unitMass
  change Tendsto _ atTop
    (𝓝 (factor * ∫ state, sharpQ state * phi (reader state) ∂source)) at convergence
  change (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
    factor * ∫ state, sharpQ state * phi (reader state) ∂source at target
  rw [← target] at convergence
  exact convergence

end

end Boltzmann.Molecule.OriginalNonserialCCSharpUnitProfileOutput
