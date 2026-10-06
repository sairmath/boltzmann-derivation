module

public import Boltzmann.Molecule.Definition93OutgoingOMixedCAlternativeGain
public import Boltzmann.Molecule.Definition93OutgoingOMixedCDistinctLayerGain
public import Boltzmann.HardSphere.OriginalCOutputLogCoefficient
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Finite bounded mixed-fixed C-slice gain under either paper hypothesis

Locked arXiv:2408.07818v3, Proposition 9.3(1),
complete printed pages 78--79, with the fixed-constant convention on page 14.
The original geometry is F.top(slot)=G.bottom0, F=C, G=O, with ORIGINAL
fixed flags F.bottom0/G.top1. The source is the independently constructed
original raw-bottom/native-second-phase slice, not a retagged fixed-bottom
kernel or a definition by the actual free source.

Either original layer inequality or literal original (9.22) support gives
the exact source gain. The alternative bound is enlarged only by the
nonnegative short coefficient, so both cases share the same explicit
Ktotal threshold. The genuine double logarithm in the C coefficient is
retained: numerical absorption gives exponent (d+1)*max 0 Cstar+3.

For a nonzero original slice integral, the exact signed-source identity
gives a nonzero equality-cutoff profile somewhere. ONE original Q witness
then derives both boundary speeds: the first through the literal cutoff,
the second through the actual O readback at original G.top1. No supplied
endpoint bound or ambient-AE restriction is used. Unit-test L1 is derived
before finite real B scaling; B=0 is treated without division.

The threshold depends only on physical d, original ellHi and tau, before
varying upsilon, the boundary, Cstar, Q or B. The original epsilon factor,
native phase and sphere measures, signed clocks and SAME Q are preserved.
No global fixed-volume L1, every physical mixed fiber, unrestricted Delta
or full Proposition 9.3 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingOMixedCBoundedEitherGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OutgoingOMixedBottomChart
open OutgoingOMixedOriginalMiddleLift OutgoingOMixedCutoffProfile
open OutgoingOMixedSupportTransport OrientedTwoAtomCutCarriers
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Either literal paper case gives genuine original mixed-slice Q L1 and
the uniform finite-B logarithmic C gain for either outgoing slot. The
smallness threshold does not depend on Q, B, boundary or real Cstar. -/
theorem integrable_and_abs_normalizedIntegral_le_bounded_either_case_C_log
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hO : data.incidence.atomKind G = .O)
    (hd2 : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (hsmall :
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
      let kappa : ℝ := 2 * max 1 T
      let q : ℝ := 1 + 1 / Real.log 2
      let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
      let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
      let K_C : ℝ :=
        (2 : ℝ) ^ (d + 1) *
          (D₀ * (tau.1 : ℝ) + 2 * kappa * sigma.toReal +
            32 * D₀ * kappa * q ^ 2 + 8 * D₀ * (tau.1 : ℝ) * q) +
        D₀ * (tau.1 : ℝ) * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
        (3 + T) * (tau.1 : ℝ) * sigma.toReal * (2 : ℝ) ^ d +
        4 * (tau.1 : ℝ) * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
      let Ktotal : ℝ := K_C + sigma.toReal * (2 : ℝ) ^ (d + 1)
      epsilon ≤ Real.exp (-(max 1 Ktotal)))
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / 3)
    (boundary : PhasePoint d × PhasePoint d) (Cstar : ℝ)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B : ℝ) (hB : 0 ≤ B) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(originalState.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (paperCases : data.layers.atomLayer F ≠ data.layers.atomLayer G ∨
      ∀ originalState, Q originalState ≠ 0 →
        (epsilon ^ (1 - upsilon) ≤
          max ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).1 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).1‖
            ‖(originalState.1 ((presentations F).bottomEdgeAtSlot 0)).2 -
              (originalState.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
          epsilon ^ upsilon ≤ |originalState.2 F - originalState.2 G|)) :
    let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty d
    let bottom := fun second : PhasePoint d => chart.symm (boundary.1, (second, boundary.2))
    let originalSlice := schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
      (volume : Measure (PhasePoint d)).map bottom
    Integrable Q originalSlice ∧
      |definition73AssociatedEpsilonFactor d data.incidence epsilon *
          ∫ originalState, Q originalState ∂originalSlice| ≤
        B * epsilon ^ upsilon *
          |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cstar + 3) := by
  let chart := originalBottomTripleChart data wellFormed F G different exhaustive presentations
    bond bondForm uniqueBond secondBond noEmpty d
  let bottom := fun second : PhasePoint d => chart.symm (boundary.1, (second, boundary.2))
  let source := schedule.definition73RawBottomBoundaryKernel presentations epsilon ∘ₘ
    (volume : Measure (PhasePoint d)).map bottom
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let L := |Real.log epsilon|
  let R := L ^ Cstar
  let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let kappa : ℝ := 2 * max 1 T
  let sigma : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ
  let q : ℝ := 1 + 1 / Real.log 2
  let D₀ : ℝ := (d : ℝ) * 2 * (2 : ℝ) ^ (d - 1)
  let K_C : ℝ :=
    (2 : ℝ) ^ (d + 1) *
      (D₀ * (tau.1 : ℝ) + 2 * kappa * sigma.toReal +
        32 * D₀ * kappa * q ^ 2 + 8 * D₀ * (tau.1 : ℝ) * q) +
    D₀ * (tau.1 : ℝ) * (2 : ℝ) ^ (d + 1) * (1 + 16 * q) +
    (3 + T) * (tau.1 : ℝ) * sigma.toReal * (2 : ℝ) ^ d +
    4 * (tau.1 : ℝ) * sigma.toReal * (2 * (3 + T)) ^ (d - 1)
  let Ktotal : ℝ := K_C + sigma.toReal * (2 : ℝ) ^ (d + 1)
  let p : ℝ := ((d : ℝ) + 1) * max 0 Cstar
  change epsilon ≤ Real.exp (-(max 1 Ktotal)) at hsmall
  change Integrable Q source ∧
    |factor * ∫ state, Q state ∂source| ≤ B * epsilon ^ upsilon * L ^ (p + 3)
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 Ktotal))))
  have log_le : Real.log epsilon ≤ -(max 1 Ktotal) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have hLogOne : 1 ≤ |Real.log epsilon| :=
    (le_max_left 1 Ktotal).trans
      ((by linarith : max 1 Ktotal ≤ -Real.log epsilon).trans (neg_le_abs _))
  have hR : 0 ≤ R := Real.rpow_nonneg (abs_nonneg _) Cstar
  by_cases zeroBound : B = 0
  · have zeroTest : Q = fun _ => 0 := by
      funext state
      have absolute : |Q state| ≤ 0 := by simpa only [zeroBound] using bound state
      exact abs_eq_zero.mp (le_antisymm absolute (abs_nonneg _))
    refine ⟨?_, ?_⟩
    · rw [zeroTest]
      exact integrable_zero _ ℝ source
    · simp only [zeroTest, integral_zero, mul_zero, abs_zero, zeroBound, zero_mul, le_refl]
  · have positiveBound : 0 < B := lt_of_le_of_ne hB (Ne.symm zeroBound)
    let unitTest := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      Q state / B
    have measurableUnit : Measurable unitTest := hQ.div_const B
    have unitBound : ∀ state, |unitTest state| ≤ 1 := by
      intro state
      change |Q state / B| ≤ 1
      rw [abs_div, abs_of_pos positiveBound]
      exact (div_le_one positiveBound).mpr (bound state)
    have originalNonzero (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
        (nonzero : unitTest state ≠ 0) : Q state ≠ 0 := by
      intro zero
      exact nonzero (by simp only [unitTest, zero, zero_div])
    have unitSupport (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
        (nonzero : unitTest state ≠ 0) :
        (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ R) ∧
          state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau :=
      support state (originalNonzero state nonzero)
    let z₁ := boundary.1
    let z₇ := boundary.2
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let W : ℝ≥0∞ := sigma * V
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * (2 : ℝ≥0∞) ^ (d - 1)
    let N : ℝ := 1 + L / Real.log 2
    let X : ℝ≥0∞ := D * V
    let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal N * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1))
    let c : ℝ≥0∞ := ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal (1 : ℝ)
    let Khigh : ℝ≥0∞ := c * (X * ENNReal.ofReal (tau.1 : ℝ) +
      2 * ENNReal.ofReal kappa * W + 4 * ENNReal.ofReal N * ENNReal.ofReal kappa * Y +
      Y * ENNReal.ofReal (tau.1 : ℝ))
    let Khalf : ℝ≥0∞ := c * (D * ENNReal.ofReal
      ((2 * R) ^ d + 16 * (1 + upsilon * L / Real.log 2) *
        (R + ‖z₇.2‖) * (2 * R) ^ (d - 1))) * ENNReal.ofReal (tau.1 : ℝ)
    let Kserial : ℝ := (1 : ℝ) * (3 + T) * (tau.1 : ℝ) * sigma.toReal * V.toReal
    let Kcross : ℝ := (1 : ℝ) * (2 * R) * (tau.1 : ℝ) * sigma.toReal * (2 * R) *
      (2 * (3 + T)) ^ (d - 1)
    let Kshort : ℝ := (1 : ℝ) * (2 * R) * sigma.toReal * V.toReal
    have unitExact : Integrable unitTest source ∧
        |factor * ∫ state, unitTest state ∂source| ≤
          epsilon ^ upsilon * (Kshort + Khigh.toReal + Khalf.toReal + Kserial + Kcross) := by
      rcases paperCases with differentLayers | separated
      · exact OutgoingOMixedCDistinctLayerGain.integrable_and_abs_normalizedIntegral_le_distinct_layers_C
          data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule hC hO differentLayers hd2 he heOne tau
          upsilon hupsilon boundary unitTest measurableUnit 1 R zero_le_one hR unitBound unitSupport
      · have gain := OutgoingOMixedCAlternativeGain.integrable_and_abs_normalizedIntegral_le_original_alternative_C
          data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
          firstBond secondBond fixed_shape noEmpty schedule hC hO hd2 he heOne tau upsilon hupsilon
          boundary unitTest measurableUnit 1 R zero_le_one hR unitBound
          (fun state nonzero => ⟨(unitSupport state nonzero).1,
            (unitSupport state nonzero).2, separated state (originalNonzero state nonzero)⟩)
        change Integrable unitTest source ∧
          |factor * ∫ state, unitTest state ∂source| ≤
            epsilon ^ upsilon * (Khigh.toReal + Khalf.toReal + Kserial + Kcross) at gain
        have short_nonneg : 0 ≤ Kshort := by
          dsimp only [Kshort]
          positivity
        have enlargement : Khigh.toReal + Khalf.toReal + Kserial + Kcross ≤
            Kshort + Khigh.toReal + Khalf.toReal + Kserial + Kcross := by linarith
        exact ⟨gain.1, gain.2.trans
          (mul_le_mul_of_nonneg_left enlargement (Real.rpow_nonneg he.le upsilon))⟩
    have unitGain : Integrable unitTest source ∧
        |factor * ∫ state, unitTest state ∂source| ≤ epsilon ^ upsilon * L ^ (p + 3) := by
      refine ⟨unitExact.1, ?_⟩
      by_cases zero : (∫ state, unitTest state ∂source) = 0
      · rw [zero, mul_zero, abs_zero]
        exact mul_nonneg (Real.rpow_nonneg he.le upsilon)
          (Real.rpow_nonneg (abs_nonneg _) (p + 3))
      · let free := (generalCutOutputData data wellFormed {F} true).incidence
        let wholePresentations := generalCutOriginalBranchPresentationFamily
          wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
        let freePresentations := generalCutOutputBranchPresentationFamily
          data wellFormed {F} true wholePresentations
        let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
          (originalRankWholeCutSchedule data wellFormed {F} schedule)
        let one := actual_output_atomCount data wellFormed F G different exhaustive true
        let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
        let freePresentation := freePresentations freeAtom
        let mu := retainedFixedBottomKernel freeSchedule freePresentations epsilon
          (fun _ : FixedBottomEdge free => boundary.1)
        let H : Definition73AllEdgeRealAssociatedVariables d free → ℝ :=
          signedProfile data wellFormed F G different exhaustive presentations bond bondForm
            uniqueBond secondBond noEmpty freePresentation boundary epsilon unitTest
        have transported :=
          OutgoingOMixedSignedSource.integrable_iff_and_integral_eq_actualFree_profile
            data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
            firstBond secondBond fixed_shape noEmpty schedule epsilon boundary unitTest measurableUnit
        have integralH : (∫ state, unitTest state ∂source) = ∫ state, H state ∂mu :=
          transported.2.1
        have nonzeroH : (∫ state, H state ∂mu) ≠ 0 := by
          rw [← integralH]
          exact zero
        obtain ⟨freeState, nonzeroProfile⟩ := exists_ne_zero_of_integral_ne_zero nonzeroH
        obtain ⟨cutoff, _signedNonzero, absoluteNonzero⟩ := signedProfile_ne_zero_support
          data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
          secondBond noEmpty freePresentation boundary epsilon unitTest measurableUnit
          freeState nonzeroProfile
        have absoluteSupport (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
            (nonzero : ENNReal.ofReal |unitTest state| ≠ 0) :
            (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ R) ∧
              state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
          apply unitSupport state
          intro zeroValue
          exact nonzero (by simp only [zeroValue, abs_zero, ENNReal.ofReal_zero])
        obtain ⟨outputG, originalAbsoluteNonzero, _firstInput, _firstOutput, lastRead,
            _firstClock, _secondClock, _domain, firstSpeedRead, _secondSpeed,
            _selectedSpeed, _strictContact, _contactRadius⟩ :=
          exists_original_support_witness data wellFormed F G different exhaustive
            presentations slot bond bondForm uniqueBond firstBond secondBond hO
            noEmpty freeAtom boundary freeState epsilon tau R
            (fun state => ENNReal.ofReal |unitTest state|) measurableUnit.abs.ennreal_ofReal
            absoluteSupport cutoff absoluteNonzero
        let originalState := (presentations G).updateAllEdgePhaseTimeState
          (originalMiddleLift data wellFormed F G different exhaustive presentations bond bondForm
            uniqueBond secondBond noEmpty freePresentation boundary freeState) outputG
        have qNonzero : unitTest originalState ≠ 0 := by
          intro zeroValue
          apply originalAbsoluteNonzero
          change ENNReal.ofReal |unitTest originalState| = 0
          exact (congrArg (fun value : ℝ => ENNReal.ofReal |value|) zeroValue).trans
            (by simp only [abs_zero, ENNReal.ofReal_zero])
        have firstSpeed : ‖z₁.2‖ ≤ R :=
          (congrArg (fun phase : PhasePoint d => ‖phase.2‖ ≤ R) cutoff).mp firstSpeedRead
        have lastRead' : originalState.1 ((presentations G).topEdgeAtSlot 1) = z₇ := lastRead
        have lastSpeed : ‖z₇.2‖ ≤ R :=
          (congrArg (fun phase : PhasePoint d => ‖phase.2‖ ≤ R) lastRead').mp
            ((unitSupport originalState qNonzero).1 ((presentations G).topEdgeAtSlot 1))
        have coefficient :=
          HardSphere.OriginalCOutputLogCoefficient.original_C_output_distinct_layer_coefficient_toReal_le_log
            hd2 he hLogOne data.layers.bounds.ellHi (tau.1 : ℝ) Cstar
            (NNReal.coe_nonneg tau.1) upsilon hupsilon z₁ z₇ firstSpeed lastSpeed
        change Kshort + Khigh.toReal + Khalf.toReal + Kserial + Kcross ≤
          Ktotal * L ^ (p + 2) at coefficient
        have absorbed := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
          (d := 1) (B := epsilon ^ upsilon) (K := Ktotal) (p := p + 2)
          he (Real.rpow_nonneg he.le upsilon) hsmall
        have exponent : p + 2 + 1 = p + 3 := by ring
        have absorption : epsilon ^ upsilon * Ktotal * L ^ (p + 2) ≤
            epsilon ^ upsilon * L ^ (p + 3) := by
          simpa only [Nat.sub_self, pow_zero, inv_one, one_mul, exponent] using absorbed
        calc
          _ ≤ epsilon ^ upsilon * (Kshort + Khigh.toReal + Khalf.toReal + Kserial + Kcross) :=
            unitExact.2
          _ ≤ epsilon ^ upsilon * (Ktotal * L ^ (p + 2)) :=
            mul_le_mul_of_nonneg_left coefficient (Real.rpow_nonneg he.le upsilon)
          _ = epsilon ^ upsilon * Ktotal * L ^ (p + 2) := (mul_assoc _ _ _).symm
          _ ≤ _ := absorption
    have testScaling : Q = fun state => unitTest state * B := by
      funext state
      exact (div_mul_cancel₀ (Q state) zeroBound).symm
    have integralScaling : (∫ state, Q state ∂source) =
        (∫ state, unitTest state ∂source) * B := by
      rw [testScaling]
      exact integral_mul_const B unitTest
    refine ⟨?_, ?_⟩
    · rw [testScaling]
      exact unitGain.1.mul_const B
    · calc
        |factor * ∫ state, Q state ∂source| =
            B * |factor * ∫ state, unitTest state ∂source| := by
          rw [integralScaling]
          have product : factor * ((∫ state, unitTest state ∂source) * B) =
              B * (factor * ∫ state, unitTest state ∂source) := by ring
          rw [product, abs_mul, abs_of_nonneg hB]
        _ ≤ B * (epsilon ^ upsilon * L ^ (p + 3)) :=
          mul_le_mul_of_nonneg_left unitGain.2 hB
        _ = B * epsilon ^ upsilon * L ^ (p + 3) := (mul_assoc _ _ _).symm

end

end Boltzmann.Molecule.OutgoingOMixedCBoundedEitherGain
