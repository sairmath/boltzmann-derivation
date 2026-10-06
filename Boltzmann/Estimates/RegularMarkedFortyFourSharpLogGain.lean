module

public import Boltzmann.Estimates.RegularMarkedFortyFourStrongCloseDispatch
public import Boltzmann.Molecule.OriginalSharpCompactExtension
public import Boltzmann.Molecule.OriginalSharpRawAmbientNorm
public import Boltzmann.Estimates.ActualSupportLogPowers

/-!
# Closed strong-degeneracy selection with the same sharp input norm

Locked arXiv:2408.07818v3, Proposition 9.3(3), printed78--79/83,
equation(9.24), and Definition9.4, printed83--84. The selected original
test has all three CLOSED clock/position/velocity proximity conditions.
Its time-sharp continuous base is supported in the printed phase boxes;
the uncut base itself need not have compact support.

A compact continuous replacement has the SAME strict-time sharp test at
every original state. Its unselected ambient norm therefore bounds that
same sharp test everywhere, including norm zero. This pointwise fact,
not an ambient-AE trace, feeds the actual regular-joint estimate. Source
L1 of the selected test is derived. The fixed geometric coefficient is
absorbed by one logarithmic power at an explicit threshold before the
box centers, real exponent and test are chosen.

Regularity and the whole-{33A} predicate of the EXACT selected-end marking
remain explicit, as in the paper's regular-molecule context. They are not
deduced from a bare marked predicate. Original labels, signed clocks,
independent edge centers and normalization remain unchanged. There is no
complementary-branch gain, physical Delta identification, arbitrary Borel
base extension, or claim of the whole Proposition9.3.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RegularMarkedFortyFourSharpLogGain

open Classical MeasureTheory
open scoped ENNReal

noncomputable section

/-- The literal closed strong-close selection of the SAME original sharp
input is source-integrable and gains epsilon^upsilon with coefficient one,
controlled by the UNSELECTED sharp input's own ambient essential norm. -/
theorem memLp_integrable_and_abs_selected_jointIntegral_le_upsilon_log
    {d : ℕ} (hd : 2 ≤ d) (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (firstSide secondSide : Side) (parentSlot childSlot : Fin 2)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot parentSlot = bond)
    (secondBond : (presentations G).topEdgeAtSlot childSlot = bond)
    (firstFree : data.incidence.edgeForm
      (if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
        else (presentations F).topEdgeAtSlot 0) = .nonemptyEnd .free)
    (secondFree : data.incidence.edgeForm
      (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
        else (presentations G).topEdgeAtSlot 1) = .nonemptyEnd .free)
    (markedRegular : (data.incidence.withFixedEndMarks
      {(if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
          else (presentations F).topEdgeAtSlot 0),
        (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
          else (presentations G).topEdgeAtSlot 1)}).IsRegular)
    (markedShape : (data.incidence.withFixedEndMarks
      {(if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
          else (presentations F).topEdgeAtSlot 0),
        (if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
          else (presentations G).topEdgeAtSlot 1)}).PieceIsThirtyThreeA Finset.univ Finset.univ)
    (schedule : data.incidence.Definition73AtomLinearization)
    (tau : PositiveLayerWidth) {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(max 1
      (2 * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal ^ 5))))
    (centers : data.incidence.Edge → Position d) (Cstar upsilon : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / (4 * (d : ℝ)))
    (baseQ : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (continuousQ : Continuous baseQ)
    (support : ∀ state,
      ({state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
        state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator baseQ)
          state ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ |Real.log epsilon| ^ Cstar) ∧
      (∀ edge : data.incidence.Edge,
        ‖(state.1 edge).2‖ ≤ |Real.log epsilon| ^ Cstar)) :
    let rawAmbient :=
      (volume : Measure (Definition73AllEdgePhaseConfiguration d data.incidence)).prod
        (volume : Measure (Definition73RealAtomTimes data.incidence))
    let sharpQ := {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}.indicator baseQ
    let first := if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
      else (presentations F).topEdgeAtSlot 0
    let second := if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
      else (presentations G).topEdgeAtSlot 1
    let event : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
      {state | |state.2 F - state.2 G| ≤ epsilon ^ upsilon ∧
        ‖(state.1 second).1 - (state.1 first).1‖ ≤ epsilon ^ (1 - upsilon) ∧
        ‖(state.1 second).2 - (state.1 first).2‖ ≤ epsilon ^ (1 - upsilon)}
    let selected := event.indicator sharpQ
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    MemLp sharpQ ∞ rawAmbient ∧ Integrable selected source ∧
      |factor * ∫ state, selected state ∂source| ≤
        epsilon ^ upsilon * lpNorm sharpQ ∞ rawAmbient *
          |Real.log epsilon| ^ ((3 * (d : ℝ) + 1) * Cstar + 1) := by
  let Original := Definition73AllEdgeRealAssociatedVariables d data.incidence
  let rawAmbient :=
    (volume : Measure (Definition73AllEdgePhaseConfiguration d data.incidence)).prod
      (volume : Measure (Definition73RealAtomTimes data.incidence))
  let timeEvent : Set Original := {state |
    state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau}
  let sharpQ : Original → ℝ := timeEvent.indicator baseQ
  let first := if firstSide = .bottom then (presentations F).bottomEdgeAtSlot 0
    else (presentations F).topEdgeAtSlot 0
  let second := if secondSide = .bottom then (presentations G).bottomEdgeAtSlot 1
    else (presentations G).topEdgeAtSlot 1
  let event : Set Original := {state |
    |state.2 F - state.2 G| ≤ epsilon ^ upsilon ∧
      ‖(state.1 second).1 - (state.1 first).1‖ ≤ epsilon ^ (1 - upsilon) ∧
      ‖(state.1 second).2 - (state.1 first).2‖ ≤ epsilon ^ (1 - upsilon)}
  let selected := event.indicator sharpQ
  let source : Measure Original :=
    schedule.definition73ScheduledRegularJointMeasure presentations epsilon
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let K : ℝ := 2 * (tau.1 : ℝ) *
    (HardSphere.collisionSphereMeasure d Set.univ).toReal *
      (Estimates.euclideanBallVolumeConstant d).toReal ^ 5
  let N := lpNorm sharpQ ∞ rawAmbient
  let L := |Real.log epsilon|
  change MemLp sharpQ ∞ rawAmbient ∧ Integrable selected source ∧
    |factor * ∫ state, selected state ∂source| ≤
      epsilon ^ upsilon * N * L ^ ((3 * (d : ℝ) + 1) * Cstar + 1)
  have logarithm : Real.log epsilon ≤ -(max 1 K) :=
    (Real.log_le_iff_le_exp he).mpr hsmall
  have maxLeLog : max 1 K ≤ L :=
    (by linarith : max 1 K ≤ -Real.log epsilon).trans (neg_le_abs _)
  have logPositive : 0 < L :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 K).trans maxLeLog)
  have heOne : epsilon ≤ 1 := hsmall.trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans (le_max_left 1 K))))
  obtain ⟨compactBase, continuousBase, compactBaseSupport, sharpEq⟩ :=
    OriginalSharpCompactExtension.exists_compact_continuous_extension_of_original_phase_box
      d data.incidence data.layers tau centers (L ^ Cstar) baseQ continuousQ support
  have ambientFacts : MemLp sharpQ ∞ rawAmbient ∧
      ∀ state, |sharpQ state| ≤ N := by
    have facts := OriginalSharpRawAmbientNorm.memLp_and_pointwise_bound
      d data.incidence data.layers tau compactBase continuousBase compactBaseSupport
    dsimp only at facts
    rw [sharpEq] at facts
    exact facts
  have timeMeasurable : MeasurableSet timeEvent :=
    (measurableSet_definition73RealAssociatedTimeDomain data.layers tau).preimage
      measurable_snd
  have clockMeasurable : Measurable (fun state : Original => |state.2 F - state.2 G|) := by
    dsimp only [Original]
    fun_prop
  have positionMeasurable : Measurable (fun state : Original =>
      ‖(state.1 second).1 - (state.1 first).1‖) := by
    dsimp only [Original]
    fun_prop
  have velocityMeasurable : Measurable (fun state : Original =>
      ‖(state.1 second).2 - (state.1 first).2‖) := by
    dsimp only [Original]
    fun_prop
  have eventMeasurable : MeasurableSet event :=
    (measurableSet_le clockMeasurable measurable_const).inter
      ((measurableSet_le positionMeasurable measurable_const).inter
        (measurableSet_le velocityMeasurable measurable_const))
  have selectedMeasurable : Measurable selected :=
    (continuousQ.measurable.indicator timeMeasurable).indicator eventMeasurable
  have selectedBound : ∀ state, |selected state| ≤ N := by
    intro state
    by_cases member : state ∈ event
    · simpa only [selected, Set.indicator_of_mem member] using ambientFacts.2 state
    · simp only [selected, Set.indicator_of_notMem member, abs_zero]
      exact lpNorm_nonneg
  have selectedNonzero : ∀ state, selected state ≠ 0 →
      state ∈ event ∧ sharpQ state ≠ 0 := by
    intro state nonzero
    have member : state ∈ event := by
      by_contra outside
      exact nonzero (Set.indicator_of_notMem outside sharpQ)
    exact ⟨member, by simpa only [selected, Set.indicator_of_mem member] using nonzero⟩
  have selectedSupport : ∀ state, selected state ≠ 0 →
      (∀ edge : data.incidence.Edge,
        ‖(state.1 edge).1 - centers edge‖ ≤ L ^ Cstar ∧
        ‖(state.1 edge).2‖ ≤ L ^ Cstar) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau := by
    intro state nonzero
    have sharpNonzero := (selectedNonzero state nonzero).2
    have inside : state ∈ timeEvent := by
      by_contra outside
      exact sharpNonzero (Set.indicator_of_notMem outside baseQ)
    have boxes := support state sharpNonzero
    exact ⟨fun edge => ⟨boxes.1 edge, boxes.2 edge⟩, inside⟩
  have selectedClose : ∀ state, selected state ≠ 0 →
      ‖(state.1 second).1 - (state.1 first).1‖ ≤ epsilon ^ (1 - upsilon) ∧
      ‖(state.1 second).2 - (state.1 first).2‖ ≤ epsilon ^ (1 - upsilon) := by
    intro state nonzero
    exact (selectedNonzero state nonzero).1.2
  have actual :=
    RegularMarkedFortyFourStrongCloseDispatch.integrable_and_abs_original_jointIntegral_le_upsilon
      hd data wellFormed shape F G different exhaustive seven presentations
      firstSide secondSide parentSlot childSlot bond bondForm uniqueBond firstBond secondBond
      firstFree secondFree markedRegular markedShape schedule he heOne logPositive
      tau centers Cstar upsilon N hupsilon selected selectedMeasurable selectedBound
      selectedSupport selectedClose
  have absorb := ActualSupportLogPowers.same_epsilon_factor_log_coefficient_absorption
    (d := 1) (epsilon := epsilon) (B := epsilon ^ upsilon * N)
    (K := K) (p := (3 * (d : ℝ) + 1) * Cstar)
    he (mul_nonneg (Real.rpow_nonneg he.le _) lpNorm_nonneg) hsmall
  simp only [Nat.sub_self, pow_zero, inv_one, one_mul] at absorb
  refine ⟨ambientFacts.1, actual.1, actual.2.trans ?_⟩
  calc
    (2 * N * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
        L ^ ((3 * (d : ℝ) + 1) * Cstar) * epsilon ^ upsilon =
      (epsilon ^ upsilon * N) * K * L ^ ((3 * (d : ℝ) + 1) * Cstar) := by
        dsimp only [K]
        ring
    _ ≤ epsilon ^ upsilon * N * L ^ ((3 * (d : ℝ) + 1) * Cstar + 1) := absorb

end

end Boltzmann.Molecule.RegularMarkedFortyFourSharpLogGain
