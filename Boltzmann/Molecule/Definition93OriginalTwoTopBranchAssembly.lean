module

public import Boltzmann.Molecule.Definition93OriginalTwoTopHalfAxisGain
public import Boltzmann.Molecule.Definition93OriginalTwoTopScaledHighSpeedGain
public import Boltzmann.Molecule.Definition93OriginalTwoTopSmallAxisGain

/-!
# Original two-fixed-top branch assembly

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the original alternative (9.22).

The original fixed flags are F.top0/G.top1 and the bond is F.bottom1 =
G.top0, with F=C and G of either kind. The SAME original nonnegative test
is integrated against the SAME actual retained-top source. The only
support conditions are original D, the two original velocity boxes and
the literal original alternative. No speed-case or axis-case premise is
added to the public theorem.

The fixed endpoint speed is split globally at kappa=2*max(1,T).
In the low-speed branch, a measurable ORIGINAL raw-state half-axis set
and its complement partition Q exactly. The proved half-axis and
small-axis source bounds therefore add with no factor two, equality
cutoff, ambient-AE transfer or measurable selection.

All native sphere, ball, time, flux and layer-dependent constants are
displayed without alteration. The bound is a conservative sum of the
three original coefficients, with one common epsilon^upsilon factor.
No L1, source identity, unrestricted Delta or every-physical-fiber
premise or conclusion is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopBranchAssembly

open Classical MeasureTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume
open scoped ENNReal

noncomputable section

/-- The SAME original retained-top source satisfies the common explicit
bound under the original alternative alone: the global speed split and
the measurable raw-axis partition are proved internally. -/
theorem lintegral_retainedFixedTopKernel_original_alternative_le
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon ≤ 1 / 3)
    (tau : PositiveLayerWidth) (fixed : FixedTopPhase d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (bound : ∀ state, Q state ≤ ENNReal.ofReal B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ R ∧
      ‖(state.1 ((presentations F).bottomEdgeAtSlot 1)).2‖ ≤ R ∧
      (epsilon ^ (1 - upsilon) ≤
          max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
              (state.1 ((presentations G).topEdgeAtSlot 1)).1‖
            ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
              (state.1 ((presentations G).topEdgeAtSlot 1)).2‖ ∨
        epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) :
    let fixedF : FixedTopEdge data.incidence :=
      ⟨⟨(presentations F).topEdgeAtSlot 0,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let fixedG : FixedTopEdge data.incidence :=
      ⟨⟨(presentations G).topEdgeAtSlot 1,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
    let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    let kappa : ℝ := 2 * max 1 T
    let sigma := HardSphere.collisionSphereMeasure d
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let W : ℝ≥0∞ := sigma Set.univ * V
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * 2 ^ (d - 1)
    let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
    let X : ℝ≥0∞ := D * V
    let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal L *
      ENNReal.ofReal (R + ‖(fixed fixedG).2‖) * ENNReal.ofReal (2 * R) ^ (d - 1))
    let c : ℝ≥0∞ := ENNReal.ofReal (‖(fixed fixedF).2‖ + R) * ENNReal.ofReal B
    let g : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
    let Khigh : ℝ≥0∞ := c *
      (X * ENNReal.ofReal (tau.1 : ℝ) + 2 * ENNReal.ofReal kappa * W +
        4 * ENNReal.ofReal L * ENNReal.ofReal kappa * Y +
        Y * ENNReal.ofReal (tau.1 : ℝ))
    let half : ℝ := (2 * R) ^ d +
      16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
        (R + ‖(fixed fixedG).2‖) * (2 * R) ^ (d - 1)
    let Khalf : ℝ≥0∞ := c * D * ENNReal.ofReal half * ENNReal.ofReal (tau.1 : ℝ)
    let Ksmall : ℝ≥0∞ := c * sigma Set.univ * ENNReal.ofReal (2 * R) *
      ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) * ENNReal.ofReal (tau.1 : ℝ)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, Q state ∂retainedFixedTopKernel schedule
        wellFormed.linePathWellFormed presentations epsilon fixed) ≤
      g * (Khigh + Khalf + Ksmall) := by
  let fixedF : FixedTopEdge data.incidence :=
    ⟨⟨(presentations F).topEdgeAtSlot 0,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let kappa : ℝ := 2 * max 1 T
  let sigma := HardSphere.collisionSphereMeasure d
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let W : ℝ≥0∞ := sigma Set.univ * V
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * 2 ^ (d - 1)
  let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
  let X : ℝ≥0∞ := D * V
  let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal L *
    ENNReal.ofReal (R + ‖(fixed fixedG).2‖) * ENNReal.ofReal (2 * R) ^ (d - 1))
  let c : ℝ≥0∞ := ENNReal.ofReal (‖(fixed fixedF).2‖ + R) * ENNReal.ofReal B
  let g : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
  let Khigh : ℝ≥0∞ := c *
    (X * ENNReal.ofReal (tau.1 : ℝ) + 2 * ENNReal.ofReal kappa * W +
      4 * ENNReal.ofReal L * ENNReal.ofReal kappa * Y +
      Y * ENNReal.ofReal (tau.1 : ℝ))
  let half : ℝ := (2 * R) ^ d +
    16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
      (R + ‖(fixed fixedG).2‖) * (2 * R) ^ (d - 1)
  let Khalf : ℝ≥0∞ := c * D * ENNReal.ofReal half * ENNReal.ofReal (tau.1 : ℝ)
  let Ksmall : ℝ≥0∞ := c * sigma Set.univ * ENNReal.ofReal (2 * R) *
    ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) * ENNReal.ofReal (tau.1 : ℝ)
  let mu := retainedFixedTopKernel schedule
    wellFormed.linePathWellFormed presentations epsilon fixed
  let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
  have upsilon_one : 0 < upsilon ∧ upsilon < 1 :=
    ⟨hupsilon.1, lt_of_le_of_lt hupsilon.2 (by norm_num : (1 : ℝ) / 3 < 1)⟩
  have hkappa : 0 < kappa :=
    mul_pos (by norm_num : (0 : ℝ) < 2)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have gain_nonnegative : 0 ≤ epsilon ^ upsilon := (Real.rpow_pos_of_pos he _).le
  change factor * (∫⁻ state, Q state ∂mu) ≤ g * (Khigh + Khalf + Ksmall)
  by_cases speed_high :
      epsilon ^ (1 - upsilon) ≤ kappa * ‖(fixed fixedF).2 - (fixed fixedG).2‖
  · have high :=
      OriginalTwoTopScaledHighSpeedGain.lintegral_retainedFixedTopKernel_scaled_high_speed_le
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hC hd he heOne
        upsilon kappa upsilon_one hkappa tau fixed Q hQ B R hB hR speed_high bound
        (fun state nonzero => by
          obtain ⟨domain, firstSpeed, secondSpeed, _alternative⟩ := support state nonzero
          exact ⟨domain, firstSpeed, secondSpeed⟩)
    have high_normalized : factor * (∫⁻ state, Q state ∂mu) ≤ g * Khigh := by
      calc
        _ ≤ c * (g *
            (X * ENNReal.ofReal (tau.1 : ℝ) + 2 * ENNReal.ofReal kappa * W +
              4 * ENNReal.ofReal L * ENNReal.ofReal kappa * Y +
              Y * ENNReal.ofReal (tau.1 : ℝ))) := high
        _ = _ := by dsimp only [Khigh]; ac_rfl
    have coefficient_le : Khigh ≤ Khigh + Khalf + Ksmall :=
      (le_add_of_nonneg_right (show 0 ≤ Khalf from bot_le)).trans
        (le_add_of_nonneg_right (show 0 ≤ Ksmall from bot_le))
    exact high_normalized.trans (mul_le_mul_right coefficient_le g)
  · have speed_low :
        (2 * max 1 T) * ‖(fixed fixedF).2 - (fixed fixedG).2‖ <
          epsilon ^ (1 - upsilon) :=
      lt_of_not_ge speed_high
    let axis : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ :=
      fun state =>
        ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
            (state.1 ((presentations G).topEdgeAtSlot 1)).1 +
          state.2 F • ((state.1 ((presentations F).topEdgeAtSlot 0)).2 -
            (state.1 ((presentations G).topEdgeAtSlot 1)).2)‖
    have axis_measurable : Measurable axis := by
      dsimp only [axis]
      fun_prop
    let large : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
      {state | epsilon ^ (1 - upsilon) / 2 ≤ axis state}
    have large_measurable : MeasurableSet large :=
      measurableSet_le measurable_const axis_measurable
    let Qhalf := large.indicator Q
    let Qsmall := largeᶜ.indicator Q
    have half_measurable : Measurable Qhalf := hQ.indicator large_measurable
    have small_measurable : Measurable Qsmall := hQ.indicator large_measurable.compl
    have cutoff_bound (s : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
        (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
        s.indicator Q state ≤ ENNReal.ofReal B := by
      by_cases member : state ∈ s
      · simpa only [Set.indicator_of_mem member] using bound state
      · simp only [Set.indicator_of_notMem member]
        exact bot_le
    have cutoff_support
        (s : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
        (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
        (nonzero : s.indicator Q state ≠ 0) :
        Q state ≠ 0 ∧ state ∈ s := by
      have member : state ∈ s := by
        by_contra outside
        exact nonzero (Set.indicator_of_notMem outside Q)
      exact ⟨by simpa only [Set.indicator_of_mem member] using nonzero, member⟩
    have half_bound :=
      OriginalTwoTopHalfAxisGain.lintegral_retainedFixedTopKernel_half_axis_le
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hC hd he heOne upsilon upsilon_one
        tau fixed Qhalf half_measurable (ENNReal.ofReal B) R hR (cutoff_bound large)
        (fun state nonzero => by
          obtain ⟨original, member⟩ := cutoff_support large state nonzero
          obtain ⟨domain, firstSpeed, secondSpeed, _alternative⟩ := support state original
          exact ⟨domain, firstSpeed, secondSpeed, member⟩)
    have half_normalized : factor * (∫⁻ state, Qhalf state ∂mu) ≤ g * Khalf := by
      calc
        _ ≤ (c * (D * ENNReal.ofReal (epsilon ^ upsilon * half))) *
            ENNReal.ofReal (tau.1 : ℝ) := half_bound
        _ = _ := by
          rw [ENNReal.ofReal_mul gain_nonnegative]
          dsimp only [g, Khalf]
          ac_rfl
    have small_bound :=
      OriginalTwoTopSmallAxisGain.lintegral_retainedFixedTopKernel_small_axis_le
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hC hd he heOne upsilon
        ⟨hupsilon.1.le, hupsilon.2⟩ tau fixed Qsmall small_measurable
        (ENNReal.ofReal B) R hR speed_low (cutoff_bound largeᶜ)
        (fun state nonzero => by
          obtain ⟨original, outside⟩ := cutoff_support largeᶜ state nonzero
          obtain ⟨domain, firstSpeed, _secondSpeed, alternative⟩ := support state original
          refine ⟨domain, firstSpeed, ?_, alternative⟩
          exact lt_of_not_ge outside)
    have small_normalized : factor * (∫⁻ state, Qsmall state ∂mu) ≤ g * Ksmall := by
      calc
        _ ≤ c * g * sigma Set.univ * ENNReal.ofReal (2 * R) *
            ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) *
            ENNReal.ofReal (tau.1 : ℝ) := small_bound
        _ = _ := by dsimp only [Ksmall]; ac_rfl
    have splitQ : Qhalf + Qsmall = Q := Set.indicator_self_add_compl large Q
    have integral_split :
        (∫⁻ state, Q state ∂mu) =
          (∫⁻ state, Qhalf state ∂mu) + ∫⁻ state, Qsmall state ∂mu := by
      calc
        _ = ∫⁻ state, Qhalf state + Qsmall state ∂mu := by
          apply lintegral_congr
          intro state
          exact congrFun splitQ.symm state
        _ = _ := lintegral_add_left half_measurable Qsmall
    have coefficient_le : Khalf + Ksmall ≤ Khigh + Khalf + Ksmall :=
      add_le_add (le_add_of_nonneg_left (show 0 ≤ Khigh from bot_le)) le_rfl
    calc
      _ = factor * ((∫⁻ state, Qhalf state ∂mu) + ∫⁻ state, Qsmall state ∂mu) := by
        rw [integral_split]
      _ = factor * (∫⁻ state, Qhalf state ∂mu) +
          factor * (∫⁻ state, Qsmall state ∂mu) := mul_add _ _ _
      _ ≤ g * Khalf + g * Ksmall := add_le_add half_normalized small_normalized
      _ = g * (Khalf + Ksmall) := (mul_add _ _ _).symm
      _ ≤ _ := mul_le_mul_right coefficient_le g

end

end Boltzmann.Molecule.OriginalTwoTopBranchAssembly
