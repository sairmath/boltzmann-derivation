module

public import Boltzmann.Molecule.Definition93ActualOContactSourceTransfer
public import Boltzmann.Molecule.Definition93ActualIncomingScaledHighSpeedWeightedSource
public import Boltzmann.Molecule.Definition93ActualIncomingHalfAxisWeightedSource

/-!
# Actual O second-output bounds at exact comparison thresholds

Locked arXiv:2408.07818v3,
Proposition 9.3(1), the legal O j=4 branches of (9.26)--(9.29),
complete printed pages 78--79.

Both bounds concern the SAME original nonnegative measurable test and
supplied original fixed tuple. Its contact and speed support refer to
literal top slot one. The proved actual-source full-phase identity permits
a measurable equality-set cutoff; only on that cutoff's nonzero support
is the output phase replaced by literal bottom slot one. The cutoff has
the SAME original source integral, so the incoming bounds apply with
their exact coefficients, without splitting tests or multiplying constants.

The high-relative-speed bound retains positive kappa and a finite real B; its incoming
time-volume coefficient scales only the near/shell terms. The half-axis bound permits arbitrary
ENNReal B and reads the axis only on original Q support, using original
bottom slot zero and its signed clock, at epsilon^(1-upsilon)/2. The transverse
radius coefficient is eight. No contact-event measurability,
ambient-AE transfer, source law, integrability, extra fixed-speed bound or
global half-axis premise is assumed. The forbidden O j=3 gain, mixed-fixed
two-atom cutting identity (9.26) and full Proposition 9.3 remain separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOOutputExactThresholdWeightedSource

open Classical MeasureTheory
open RetainedFixedBottomDisintegration
open scoped ENNReal

noncomputable section

/-- The literal O second-output contact condition has the SAME high-speed
source coefficient as the incoming condition, with no additional factor. -/
theorem lintegral_retainedFixedBottomKernel_O_output_scaled_high_speed_le
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1)
    (kappa : ℝ) (hkappa : 0 < kappa)
    (fixed : FixedBottomPhase d M) (z₇ : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q)
    (B a b R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (speed_lower :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let first : FixedBottomEdge M :=
        ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
          (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
      epsilon ^ (1 - upsilon) ≤ kappa * ‖(fixed first).2 - z₇.2‖)
    (bound : ∀ state, Q state ≤ ENNReal.ofReal B)
    (support :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let presentation := presentations atom
      ∀ state, Q state ≠ 0 →
        state.2 atom ∈ Set.Icc a b ∧
        ‖(state.1 (presentation.topEdgeAtSlot 1)).2‖ ≤ R ∧
        ∃ t₂ : ℝ,
          ‖(state.1 (presentation.topEdgeAtSlot 1)).1 - z₇.1 +
            t₂ • ((state.1 (presentation.topEdgeAtSlot 1)).2 - z₇.2)‖ ≤ epsilon) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let first : FixedBottomEdge M :=
      ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
        (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
    let z₁ := fixed first
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let C : ℝ≥0∞ := 4 * ENNReal.ofReal (R + ‖z₇.2‖) *
      ENNReal.ofReal (2 * R) ^ (d - 1)
    let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, Q state
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤
      (ENNReal.ofReal (‖z₁.2‖ + R) * ENNReal.ofReal B) *
        (ENNReal.ofReal (epsilon ^ upsilon) *
          (2 * ENNReal.ofReal kappa * V + 4 * ENNReal.ofReal L * ENNReal.ofReal kappa * C +
            C * volume (Set.Icc a b))) *
        HardSphere.collisionSphereMeasure d Set.univ := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let equalPhases : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | state.1 (presentation.topEdgeAtSlot 1) =
      state.1 (presentation.bottomEdgeAtSlot 1)}
  let cutoff := equalPhases.indicator Q
  have transport := ActualOContactSourceTransfer.measurable_cutoff_and_lintegral_O_second_phase_eq
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape hO he fixed Q hQ
  have hcutoff : Measurable cutoff := transport.1
  have cutoff_bound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      cutoff state ≤ ENNReal.ofReal B := by
    by_cases member : state ∈ equalPhases
    · simpa only [cutoff, Set.indicator_of_mem member] using bound state
    · simp only [cutoff, Set.indicator_of_notMem member]
      exact bot_le
  have cutoff_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) :
      state.2 atom ∈ Set.Icc a b ∧
      ‖(state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ R ∧
      ∃ t₂ : ℝ, ‖(state.1 (presentation.bottomEdgeAtSlot 1)).1 - z₇.1 +
        t₂ • ((state.1 (presentation.bottomEdgeAtSlot 1)).2 - z₇.2)‖ ≤ epsilon := by
    obtain ⟨original_nonzero, phases⟩ := transport.2.1 state nonzero
    have phase_eq : state.1 (presentation.topEdgeAtSlot 1) =
        state.1 (presentation.bottomEdgeAtSlot 1) := phases
    have original := support state original_nonzero
    change state.2 atom ∈ Set.Icc a b ∧
      ‖(state.1 (presentation.topEdgeAtSlot 1)).2‖ ≤ R ∧
      (∃ t₂ : ℝ, ‖(state.1 (presentation.topEdgeAtSlot 1)).1 - z₇.1 +
        t₂ • ((state.1 (presentation.topEdgeAtSlot 1)).2 - z₇.2)‖ ≤ epsilon) at original
    simpa only [phase_eq] using original
  have integral_eq :
      (∫⁻ state, cutoff state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
        ∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed :=
    transport.2.2.2
  calc
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, cutoff state
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) :=
      congrArg (fun value : ℝ≥0∞ =>
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) * value) integral_eq.symm
    _ ≤ _ := ActualIncomingScaledHighSpeedWeightedSource.lintegral_retainedFixedBottomKernel_incoming_high_speed_le
      hd schedule hpath presentations one bottom_shape fixed_shape he heOne upsilon hupsilon kappa hkappa
      fixed z₇ cutoff hcutoff B a b R hB hR speed_lower cutoff_bound cutoff_support

/-- Literal O second-output support at a half-threshold original axis has the
incoming source coefficient, even for an infinite ENNReal pointwise bound. -/
theorem lintegral_retainedFixedBottomKernel_O_output_half_axis_le
    {M : RawIncidence} {d : ℕ} (hd : 2 ≤ d)
    (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (one : M.atomCount = 1)
    (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
    (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
      edge = (presentations (schedule.atomAt
        (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0)
    (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1)
    (fixed : FixedBottomPhase d M) (z₇ : PhasePoint d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) (hQ : Measurable Q)
    (B : ℝ≥0∞) (a b R : ℝ) (hR : 0 ≤ R)
    (bound : ∀ state, Q state ≤ B)
    (support :
      let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
      let presentation := presentations atom
      ∀ state, Q state ≠ 0 →
        state.2 atom ∈ Set.Icc a b ∧
        epsilon ^ (1 - upsilon) / 2 ≤
          ‖(state.1 (presentation.bottomEdgeAtSlot 0)).1 - z₇.1 +
            state.2 atom • ((state.1 (presentation.bottomEdgeAtSlot 0)).2 - z₇.2)‖ ∧
        ‖(state.1 (presentation.topEdgeAtSlot 1)).2‖ ≤ R ∧
        ∃ t₂ : ℝ,
          ‖(state.1 (presentation.topEdgeAtSlot 1)).1 - z₇.1 +
            t₂ • ((state.1 (presentation.topEdgeAtSlot 1)).2 - z₇.2)‖ ≤ epsilon) :
    let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
    let first : FixedBottomEdge M :=
      ⟨⟨(presentations atom).bottomEdgeAtSlot 0,
        (bottom_shape _).mpr (Or.inl rfl)⟩, (fixed_shape _).mpr rfl⟩
    let z₁ := fixed first
    let H : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon *
      ((2 * R) * (8 * (R + ‖z₇.2‖)) ^ (d - 1)))
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, Q state
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) ≤
      (ENNReal.ofReal (‖z₁.2‖ + R) * B) * H * volume (Set.Icc a b) *
        HardSphere.collisionSphereMeasure d Set.univ := by
  let atom := schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let presentation := presentations atom
  let equalPhases : Set (Definition73AllEdgeRealAssociatedVariables d M) :=
    {state | state.1 (presentation.topEdgeAtSlot 1) =
      state.1 (presentation.bottomEdgeAtSlot 1)}
  let cutoff := equalPhases.indicator Q
  have transport := ActualOContactSourceTransfer.measurable_cutoff_and_lintegral_O_second_phase_eq
    (by omega : 0 < d) schedule hpath presentations one bottom_shape fixed_shape hO he fixed Q hQ
  have hcutoff : Measurable cutoff := transport.1
  have cutoff_bound (state : Definition73AllEdgeRealAssociatedVariables d M) :
      cutoff state ≤ B := by
    by_cases member : state ∈ equalPhases
    · simpa only [cutoff, Set.indicator_of_mem member] using bound state
    · simp only [cutoff, Set.indicator_of_notMem member]
      exact bot_le
  have cutoff_support (state : Definition73AllEdgeRealAssociatedVariables d M)
      (nonzero : cutoff state ≠ 0) :
      state.2 atom ∈ Set.Icc a b ∧
      epsilon ^ (1 - upsilon) / 2 ≤
        ‖(state.1 (presentation.bottomEdgeAtSlot 0)).1 - z₇.1 +
          state.2 atom • ((state.1 (presentation.bottomEdgeAtSlot 0)).2 - z₇.2)‖ ∧
      ‖(state.1 (presentation.bottomEdgeAtSlot 1)).2‖ ≤ R ∧
      ∃ t₂ : ℝ, ‖(state.1 (presentation.bottomEdgeAtSlot 1)).1 - z₇.1 +
        t₂ • ((state.1 (presentation.bottomEdgeAtSlot 1)).2 - z₇.2)‖ ≤ epsilon := by
    obtain ⟨original_nonzero, phases⟩ := transport.2.1 state nonzero
    have phase_eq : state.1 (presentation.topEdgeAtSlot 1) =
        state.1 (presentation.bottomEdgeAtSlot 1) := phases
    have original := support state original_nonzero
    change state.2 atom ∈ Set.Icc a b ∧
      epsilon ^ (1 - upsilon) / 2 ≤
        ‖(state.1 (presentation.bottomEdgeAtSlot 0)).1 - z₇.1 +
          state.2 atom • ((state.1 (presentation.bottomEdgeAtSlot 0)).2 - z₇.2)‖ ∧
      ‖(state.1 (presentation.topEdgeAtSlot 1)).2‖ ≤ R ∧
      (∃ t₂ : ℝ, ‖(state.1 (presentation.topEdgeAtSlot 1)).1 - z₇.1 +
        t₂ • ((state.1 (presentation.topEdgeAtSlot 1)).2 - z₇.2)‖ ≤ epsilon) at original
    simpa only [phase_eq] using original
  have integral_eq :
      (∫⁻ state, cutoff state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
        ∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed :=
    transport.2.2.2
  calc
    _ = ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) *
        (∫⁻ state, cutoff state
          ∂retainedFixedBottomKernel schedule presentations epsilon fixed) :=
      congrArg (fun value : ℝ≥0∞ =>
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d M epsilon) * value) integral_eq.symm
    _ ≤ _ := ActualIncomingHalfAxisWeightedSource.lintegral_retainedFixedBottomKernel_incoming_half_axis_le
      hd schedule hpath presentations one bottom_shape fixed_shape he heOne upsilon hupsilon
      fixed z₇ cutoff hcutoff B a b R hR cutoff_bound cutoff_support

end

end Boltzmann.Molecule.ActualOOutputExactThresholdWeightedSource
