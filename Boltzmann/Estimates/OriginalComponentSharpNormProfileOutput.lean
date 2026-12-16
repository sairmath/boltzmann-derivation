module

public import Boltzmann.Estimates.OriginalComponentAllSerialCasesSignedOutput
public import Boltzmann.Molecule.Definition73OriginalTwoAtomSharpBoundaryProfileLimit
public import Boltzmann.Molecule.OriginalSharpRawAmbientNorm
public import Boltzmann.Molecule.Definition93TwoAtomSevenEdgeNoEmpty

/-!
# Case-free original component sharp-profile output with its own input norm


Locked Definition7.3/(7.6), printed64--65, and Proposition9.3(2),
printed79--82. On the SAME canonical whole {33B}, all-C, seven-edge
component, the intrinsic serial cases are exhausted by the actual unit
signed-output theorem. Its uniform scale precedes the component and its
genuine original presentations precede the schedule and every raw test.

The continuous compact base is cut by the literal original strict-time
indicator. The sharp test is bounded at EVERY raw point by its OWN
ordinary ambient norm; at norm zero it therefore vanishes everywhere.
Unitization preserves its original support, and scaling the actual unit
RN function gives genuine source-product/native-product L1 and exact
pairing for every measurable native-L1 test. The essential estimate keeps
the maximum of the three REAL logarithmic exponents, including Cstar<0.

For every continuous compact fixed-end test and every nonnegative compact
unit-mass profile family, the SAME common-scale profile integral converges
to this representative pairing. Actual unwindowed frontier nullity is
derived using the returned arbitrary bond slots, canonical well-formedness
and the literal seven-edge count. No ambient-AE assertion is restricted to
a singular source; no source, density, nullity, L1 or profile law is an
input. No arbitrary measurable-input profile limit, prescribed physical
fiber equality, unrestricted Delta or full P9.3 claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalComponentSharpNormProfileOutput

open Classical MeasureTheory Filter HardSphere Set
open scoped ENNReal Topology

noncomputable section

/-- The case-free original component sharp test has a measurable signed
native representative controlled by its own ambient input norm, with
exact native-L1 and common-profile pairings. -/
theorem exists_positive_scale_component_sharp_norm_profile_output
    (d : ℕ) (hd : 2 ≤ d) (n0 : CollisionNormal d) (tau : PositiveLayerWidth) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧ epsilon0 ≤ 1 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ epsilon0 →
      ∀ (sourceData : MoleculeData) (wellFormed : sourceData.WellFormed)
        (component : sourceData.incidence.MoleculeComponent)
        (_shape : (componentRestrictionData
          sourceData wellFormed {component}).incidence.PieceIsThirtyThreeB Finset.univ Finset.univ)
        (_allC : (componentRestrictionData sourceData wellFormed {component}).IsCMolecule)
        (_seven : (componentRestrictionData
          sourceData wellFormed {component}).incidence.edgeCount = 7),
      let target := componentRestrictionData sourceData wellFormed {component}
      ∃ F G : target.incidence.Atom, ∃ bond : target.incidence.Edge,
        ∃ presentations : target.incidence.Definition73AtomBranchPresentationFamily,
        ∃ firstSlot secondSlot fixedBottomSlot : Fin 2,
          F ≠ G ∧ (∀ atom : target.incidence.Atom, atom = F ∨ atom = G) ∧
          target.incidence.ParentVia bond F G ∧
          (∀ edge : target.incidence.Edge, target.incidence.edgeForm edge = .bond → edge = bond) ∧
          (presentations F).bottomEdgeAtSlot firstSlot = bond ∧
          (presentations G).topEdgeAtSlot secondSlot = bond ∧
          (∀ edge : target.incidence.Edge, edge ∈ target.incidence.fixedEndEdges ↔
            edge = (presentations F).topEdgeAtSlot 0 ∨
              edge = (presentations G).bottomEdgeAtSlot fixedBottomSlot) ∧
          ∀ (schedule : target.incidence.Definition73AtomLinearization) (Cstar : ℝ)
            (baseQ : Definition73AllEdgeRealAssociatedVariables d target.incidence → ℝ)
            (_continuousQ : Continuous baseQ) (_compactQ : HasCompactSupport baseQ)
            (_support : ∀ state,
              ({state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
                state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator baseQ)
                  state ≠ 0 →
              (∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
              epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
              (∀ (atom : target.incidence.Atom) (edge edge' : target.incidence.Edge),
                edge ≠ edge' →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge) →
                (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge') →
                epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖)),
          let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d target.incidence |
            state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}.indicator baseQ
          let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
          let nativeVolume :=
            (volume : Measure (Definition73FixedPhaseConfiguration d target.incidence))
          let rawAmbient :=
            (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
              (volume : Measure (Definition73RealAtomTimes target.incidence))
          let reader := fun state : Definition73AllEdgeRealAssociatedVariables d target.incidence =>
            definition73RestrictFixedPhase d target.incidence state.1
          let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
          let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^
            (max (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1)
              (max ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1) (4 * Cstar + 1)))
          MemLp sharpQ ∞ rawAmbient ∧
          ∃ representative : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
            Measurable representative ∧
            eLpNorm representative ∞ nativeVolume ≤
              ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient ∧
            (∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Measurable phi → Integrable phi nativeVolume →
              Integrable (fun state => sharpQ state * phi (reader state)) source ∧
                Integrable (fun fixed => phi fixed * representative fixed) nativeVolume ∧
                (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
                  factor * ∫ state, sharpQ state * phi (reader state) ∂source) ∧
            (∀ phi : Definition73FixedPhaseConfiguration d target.incidence → ℝ,
              Continuous phi → HasCompactSupport phi →
              ∀ profiles : target.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ,
                (∀ atom point, 0 ≤ profiles atom point) →
                (∀ atom, HasCompactSupport (profiles atom)) →
                (∀ atom, ∫ point, profiles atom point = 1) →
              Tendsto (fun scale : ℝ => factor *
                ∫ input : Definition73RealAssociatedVariables d target.incidence ×
                    Definition73FixedPhaseConfiguration d target.incidence,
                  (sharpQ (definition73GlueFixedPhase d target.incidence input.2 input.1.1,
                      input.1.2) * phi input.2) *
                    (definition73AllEdgeProfileFluxProduct presentations epsilon
                      (definition73ScaledLocalResidualProfiles profiles scale)
                      (definition73GlueFixedPhase d target.incidence input.2 input.1.1,
                        input.1.2)).toReal
                  ∂((definition73RealAssociatedLebesgueVolume d target.incidence).prod nativeVolume))
                atTop (𝓝 (∫ fixed, phi fixed * representative fixed ∂nativeVolume))) := by
  obtain ⟨epsilon0, positive, atMostOne, output⟩ :=
    OriginalComponentAllSerialCasesSignedOutput.exists_positive_scale_component_signed_output
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small sourceData wellFormed component shape allC seven
  let target := componentRestrictionData sourceData wellFormed {component}
  obtain ⟨F, G, bond, presentations, firstSlot, secondSlot, fixedBottomSlot,
      different, exhaustive, parent, uniqueBond, firstBond, secondBond, fixedCarrier,
      unitOutput⟩ := output epsilon he small sourceData wellFormed component shape allC seven
  have targetWellFormed : target.WellFormed :=
    ComponentRestrictionConstruction.canonicalRestrictionWellFormed wellFormed {component}
  have two : target.incidence.atomCount = 2 :=
    OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
  have noEmpty := TwoAtomSevenEdgeNoEmpty.no_empty_of_two_atoms_seven_edges
    target.incidence targetWellFormed.linePathWellFormed targetWellFormed.atomsHaveTwoTopPorts
    targetWellFormed.atomsHaveTwoBottomPorts two seven bond parent.1 uniqueBond
  refine ⟨F, G, bond, presentations, firstSlot, secondSlot, fixedBottomSlot,
    different, exhaustive, parent, uniqueBond, firstBond, secondBond, fixedCarrier, ?_⟩
  intro schedule Cstar baseQ continuousQ compactQ support
  let Original := Definition73AllEdgeRealAssociatedVariables d target.incidence
  let Boundary := Definition73FixedPhaseConfiguration d target.incidence
  let rawEvent : Set Original := {state |
    state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau}
  let sharpQ : Original → ℝ := rawEvent.indicator baseQ
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let nativeVolume : Measure Boundary := volume
  let rawAmbient := (volume : Measure (Definition73AllEdgePhaseConfiguration d target.incidence)).prod
    (volume : Measure (Definition73RealAtomTimes target.incidence))
  let reader := fun state : Original => definition73RestrictFixedPhase d target.incidence state.1
  let factor := definition73AssociatedEpsilonFactor d target.incidence epsilon
  let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^
    (max (2 * ((d - 1 : ℕ) : ℝ) * Cstar + 1)
      (max ((((d - 1 : ℕ) : ℝ) + 2) * Cstar + 1) (4 * Cstar + 1)))
  have ambientFacts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
    d target.incidence target.layers tau baseQ continuousQ compactQ
  change MemLp sharpQ ∞ rawAmbient ∧
    (∀ state, |sharpQ state| ≤ lpNorm sharpQ ∞ rawAmbient) at ambientFacts
  let B := lpNorm sharpQ ∞ rawAmbient
  have nonnegativeB : 0 ≤ B := lpNorm_nonneg
  have eventMeasurable : MeasurableSet rawEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain target.layers tau).preimage measurable_snd
  have sharpMeasurable : Measurable sharpQ :=
    continuousQ.measurable.indicator eventMeasurable
  let unitSharp : Original → ℝ := fun state => sharpQ state / B
  have unitMeasurable : Measurable unitSharp := sharpMeasurable.div_const B
  have unitBound (state : Original) : |unitSharp state| ≤ 1 := by
    change |sharpQ state / B| ≤ 1
    by_cases zero : B = 0
    · simp only [zero, div_zero, abs_zero, zero_le_one]
    · have positiveB : 0 < B := lt_of_le_of_ne nonnegativeB (Ne.symm zero)
      rw [abs_div, abs_of_pos positiveB]
      exact (div_le_one positiveB).mpr (ambientFacts.2 state)
  have testScaling (state : Original) : sharpQ state = B * unitSharp state := by
    change sharpQ state = B * (sharpQ state / B)
    by_cases zero : B = 0
    · have valueBound : |sharpQ state| ≤ B := ambientFacts.2 state
      rw [zero] at valueBound
      have valueZero : sharpQ state = 0 :=
        abs_eq_zero.mp (le_antisymm valueBound (abs_nonneg _))
      simp only [zero, zero_mul, valueZero]
    · exact (div_mul_cancel₀ (sharpQ state) zero).symm.trans (mul_comm _ _)
  have unitSupport (state : Original) (nonzero : unitSharp state ≠ 0) :
      state.2 ∈ definition73RealAssociatedTimeDomain target.layers tau ∧
      (∀ edge : target.incidence.Edge, ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      epsilon ^ RawIncidence.upsilon d ≤ |state.2 F - state.2 G| ∧
      (∀ (atom : target.incidence.Atom) (edge edge' : target.incidence.Edge),
        edge ≠ edge' →
        (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, target.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖) := by
    have sharpNonzero : sharpQ state ≠ 0 := by
      intro zero
      exact nonzero (by simp only [unitSharp, zero, zero_div])
    have member : state ∈ rawEvent := by
      by_contra outside
      exact sharpNonzero (Set.indicator_of_notMem outside baseQ)
    exact ⟨member, support state sharpNonzero⟩
  let unitPlus := (source.withDensity (fun state => ENNReal.ofReal (unitSharp state))).map reader
  let unitMinus := (source.withDensity (fun state => ENNReal.ofReal (-unitSharp state))).map reader
  let unitRepresentative := fun fixed : Boundary => factor *
    ((unitPlus.rnDeriv nativeVolume fixed).toReal - (unitMinus.rnDeriv nativeVolume fixed).toReal)
  have unitFacts := unitOutput schedule Cstar unitSharp unitMeasurable unitBound unitSupport
  change Measurable unitRepresentative ∧
    eLpNorm unitRepresentative ∞ nativeVolume ≤ ENNReal.ofReal gain ∧
    (∀ phi : Boundary → ℝ, Measurable phi → Integrable phi nativeVolume →
      Integrable (fun state => unitSharp state * phi (reader state)) source ∧
        Integrable (fun fixed => phi fixed * unitRepresentative fixed) nativeVolume ∧
        (∫ fixed, phi fixed * unitRepresentative fixed ∂nativeVolume) =
          factor * ∫ state, unitSharp state * phi (reader state) ∂source) at unitFacts
  let representative := fun fixed : Boundary => B * unitRepresentative fixed
  have representativeMeasurable : Measurable representative :=
    measurable_const.mul unitFacts.1
  have essential : eLpNorm representative ∞ nativeVolume ≤
      ENNReal.ofReal gain * eLpNorm sharpQ ∞ rawAmbient := by
    have normScaling : eLpNorm representative ∞ nativeVolume =
        ENNReal.ofReal B * eLpNorm unitRepresentative ∞ nativeVolume := by
      change eLpNorm (B • unitRepresentative) ∞ nativeVolume = _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal nonnegativeB]
    calc
      _ = ENNReal.ofReal B * eLpNorm unitRepresentative ∞ nativeVolume := normScaling
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal gain := mul_le_mul_right unitFacts.2.1 _
      _ = _ := by
        change ENNReal.ofReal (lpNorm sharpQ ∞ rawAmbient) * ENNReal.ofReal gain = _
        rw [ofReal_lpNorm ambientFacts.1, mul_comm]
  have pairing (phi : Boundary → ℝ) (hphi : Measurable phi) (phiL1 : Integrable phi nativeVolume) :
      Integrable (fun state => sharpQ state * phi (reader state)) source ∧
        Integrable (fun fixed => phi fixed * representative fixed) nativeVolume ∧
        (∫ fixed, phi fixed * representative fixed ∂nativeVolume) =
          factor * ∫ state, sharpQ state * phi (reader state) ∂source := by
    have facts := unitFacts.2.2 phi hphi phiL1
    have sourceEq : (fun state => sharpQ state * phi (reader state)) =
        (fun state => B * (unitSharp state * phi (reader state))) := by
      funext state
      rw [testScaling state]
      ring
    have boundaryEq : (fun fixed => phi fixed * representative fixed) =
        (fun fixed => B * (phi fixed * unitRepresentative fixed)) := by
      funext fixed
      dsimp only [representative]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [sourceEq]
      exact facts.1.const_mul B
    · rw [boundaryEq]
      exact facts.2.1.const_mul B
    · rw [sourceEq, boundaryEq, integral_const_mul, integral_const_mul, facts.2.2]
      ring
  refine ⟨ambientFacts.1, representative, representativeMeasurable, essential, pairing, ?_⟩
  intro phi continuousPhi compactPhi profiles nonnegative compactProfiles unitMass
  have phiL1 : Integrable phi nativeVolume :=
    continuousPhi.integrable_of_hasCompactSupport compactPhi
  have targetPairing := (pairing phi continuousPhi.measurable phiL1).2.2
  have convergence := OriginalTwoAtomSharpBoundaryProfileLimit.tendsto_sharp_profile_boundary_pairing
    target targetWellFormed F G different exhaustive presentations firstSlot secondSlot bond parent.1
    uniqueBond firstBond secondBond noEmpty schedule tau (lt_of_lt_of_le Nat.zero_lt_two hd) he
    baseQ continuousQ compactQ phi continuousPhi profiles nonnegative compactProfiles unitMass
  change Tendsto _ atTop
    (𝓝 (factor * ∫ state, sharpQ state * phi (reader state) ∂source)) at convergence
  rw [← targetPairing] at convergence
  exact convergence

end

end Boltzmann.Molecule.OriginalComponentSharpNormProfileOutput
