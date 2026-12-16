module

public import Boltzmann.Estimates.OriginalNonserialCCActualLogMarginalGain
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Original nonserial C/C signed boundary-test logarithmic gain


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3, printed
pages 78--82, (9.23), (9.44)--(9.45). The actual original absolute-Q
weighted ALL-fixed marginal is dominated before applying the boundary
test. Original F.top0/G.bottom1, the bond F.bottom1/G.top0, the complete
raw test and all signed clocks are retained.

Native boundary L1 implies integrability of the SAME original signed Q
times the boundary test. No global integrability or compact support of Q,
finite source, native density formula or physical fiber law is assumed.
The positive threshold follows d, the fixed native reference and tau,
but precedes epsilon, all geometry, real Cstar, Q and the boundary test.

The gain uses actual RawIncidence.upsilon d and the exact real logarithmic
exponent 4*Cstar+1. This is a signed regular-source boundary-pairing bound,
not unrestricted Delta identification or the full arbitrary-input
physical operator assertion of Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalNonserialCCActualBoundaryTestGain

open MeasureTheory HardSphere
open scoped ENNReal

noncomputable section

/-- At one scale fixed before all geometry and tests, native boundary L1
gives source-product integrability and the coefficient-one signed bound. -/
theorem exists_positive_scale_integrable_and_abs_normalized_boundary_test_le_log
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
              ‖(originalState.1 edge).2 - (originalState.1 edge').2‖))
        (phi : Definition73FixedPhaseConfiguration d data.incidence → ℝ)
        (_hphi : Measurable phi) (_phiL1 : Integrable phi volume),
        let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
        let test := fun state =>
          Q state * phi (definition73RestrictFixedPhase d data.incidence state.1)
        Integrable test source ∧
          |definition73AssociatedEpsilonFactor d data.incidence epsilon *
            ∫ state, test state ∂source| ≤
            (epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)) *
              ∫ fixed : Definition73FixedPhaseConfiguration d data.incidence, |phi fixed| := by
  obtain ⟨epsilon0, positive, atMostOne, marginalGain⟩ :=
    OriginalNonserialCCActualLogMarginalGain.exists_positive_scale_normalized_rnDeriv_le_and_marginal_le_log
      d hd n0 tau
  refine ⟨epsilon0, positive, atMostOne, ?_⟩
  intro epsilon he small data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty schedule hCF hCG
    Cstar Q hQ bound support phi hphi phiL1
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d) presentations epsilon
  let boundaryVolume := (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let gain := epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ (4 * Cstar + 1)
  let weight := fun state => ENNReal.ofReal |Q state|
  let marginal := (source.withDensity weight).map reader
  let test := fun state => Q state * phi (reader state)
  have readerMeasurable : Measurable reader :=
    (measurable_definition73RestrictFixedPhase d data.incidence).comp measurable_fst
  have weightMeasurable : Measurable weight := hQ.abs.ennreal_ofReal
  have factorPositive : 0 < factor :=
    zpow_pos he (definition73AssociatedEpsilonExponent d data.incidence)
  have gainNonnegative : 0 ≤ gain :=
    mul_nonneg (Real.rpow_nonneg he.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  have domination := (marginalGain epsilon he small data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond firstBond secondBond fixed_shape noEmpty
    schedule hCF hCG Cstar Q hQ bound support).2
  change ENNReal.ofReal factor • marginal ≤ ENNReal.ofReal gain • boundaryVolume at domination
  have scaledL1 : Integrable phi (ENNReal.ofReal factor • marginal) :=
    (phiL1.smul_measure ENNReal.ofReal_ne_top).mono_measure domination
  have marginalL1 : Integrable phi marginal :=
    (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr factorPositive)
      ENNReal.ofReal_ne_top).mp scaledL1
  have pulledL1 : Integrable (fun state => phi (reader state)) (source.withDensity weight) :=
    marginalL1.comp_measurable readerMeasurable
  have unsignedL1 : Integrable (fun state => |Q state| * phi (reader state)) source := by
    have converted := (integrable_withDensity_iff_integrable_smul' weightMeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp pulledL1
    simpa only [weight, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] using converted
  have testL1 : Integrable test source := by
    apply unsignedL1.mono (hQ.mul (hphi.comp readerMeasurable)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun state => by
      change |Q state * phi (reader state)| ≤ abs (|Q state| * phi (reader state))
      rw [abs_mul, abs_mul, abs_abs]
  change Integrable test source ∧
    |factor * ∫ state, test state ∂source| ≤ gain * ∫ fixed, |phi fixed| ∂boundaryVolume
  refine ⟨testL1, ?_⟩
  have phiMeasurable : Measurable (fun fixed => ENNReal.ofReal |phi fixed|) :=
    hphi.abs.ennreal_ofReal
  have marginalTest : (∫⁻ fixed, ENNReal.ofReal |phi fixed| ∂marginal) =
      ∫⁻ state, ENNReal.ofReal |test state| ∂source := by
    rw [lintegral_map phiMeasurable readerMeasurable]
    rw [lintegral_withDensity_eq_lintegral_mul source weightMeasurable
      (show Measurable (fun state => ENNReal.ofReal |phi (reader state)|) from
        phiMeasurable.comp readerMeasurable)]
    apply lintegral_congr
    intro state
    change ENNReal.ofReal |Q state| * ENNReal.ofReal |phi (reader state)| =
      ENNReal.ofReal |Q state * phi (reader state)|
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg (Q state))]
  have lowerBound :
      ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |test state| ∂source) ≤
      ENNReal.ofReal gain * (∫⁻ fixed, ENNReal.ofReal |phi fixed| ∂boundaryVolume) := by
    have comparison := lintegral_mono' domination
      (le_refl (fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
        ENNReal.ofReal |phi fixed|))
    rw [lintegral_smul_measure, lintegral_smul_measure] at comparison
    simpa only [smul_eq_mul, marginalTest] using comparison
  apply (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg gainNonnegative (integral_nonneg fun _ => abs_nonneg _))).mp
  calc
    ENNReal.ofReal |factor * ∫ state, test state ∂source| =
        ENNReal.ofReal factor * ENNReal.ofReal |∫ state, test state ∂source| := by
      rw [abs_mul, abs_of_nonneg factorPositive.le, ENNReal.ofReal_mul factorPositive.le]
    _ ≤ ENNReal.ofReal factor * ENNReal.ofReal (∫ state, |test state| ∂source) :=
      mul_le_mul_right (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs) _
    _ = ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |test state| ∂source) := by
      rw [ofReal_integral_eq_lintegral_ofReal testL1.abs
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
    _ ≤ ENNReal.ofReal gain * (∫⁻ fixed, ENNReal.ofReal |phi fixed| ∂boundaryVolume) := lowerBound
    _ = ENNReal.ofReal (gain * ∫ fixed, |phi fixed| ∂boundaryVolume) := by
      rw [ENNReal.ofReal_mul gainNonnegative,
        ofReal_integral_eq_lintegral_ofReal phiL1.abs
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)]

end

end Boltzmann.Molecule.OriginalNonserialCCActualBoundaryTestGain
