module

public import Boltzmann.Molecule.Definition93IncomingOMixedHalfAxisGain
public import Boltzmann.Molecule.Definition93IncomingOMixedScaledHighSpeedGain
public import Boltzmann.Molecule.Definition93IncomingOMixedSmallAxisGain

/-!
# Original incoming mixed-O branch assembly



Locked arXiv:2408.07818v3, Proposition 9.3(1), complete printed pages
78--79, case (ii) and the alternatives following (9.28)--(9.29).

The ORIGINAL fixed labels remain F.top0/G.bottom1, with F=C, G=O and
either literal F bottom bond slot. The SAME measurable nonnegative Q is
integrated against the SAME native free-phase/backward density, with
unchanged original D, both original speed cutoffs and literal (9.22).

The fixed-end relative-speed split at kappa=2*max(1,T) and complementary
measurable ORIGINAL raw-axis cutoffs are proved internally. Slot zero
retains the normal-flux small-axis coefficient; slot one retains the
transverse-cylinder coefficient. They are not identified or multiplied
by a case-union factor. The actual backward-kernel profile measurability
justifies the nested lower-integral sum, including arbitrary ENNReal B.

No branch-case, contact, source law, profile measurability, AE, L1 or
individual fixed-speed premise is supplied. This is a nonnegative native
source bound, not a signed, every-physical-fiber or full P9.3 assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedBranchAssembly

open Classical MeasureTheory ProbabilityTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume RegularJointBackwardAssembly
open scoped ENNReal

noncomputable section

/-- The SAME original native mixed density satisfies the common explicit
bound under the original alternative alone. The speed/axis splits are
internal, and the small-axis coefficient retains its literal slot. -/
theorem lintegral_backward_density_original_alternative_le
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hO : data.incidence.atomKind G = .O)
    (hd : 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon ≤ 1 / 3)
    (tau : PositiveLayerWidth) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) (B : ℝ≥0∞) (R : ℝ) (hR : 0 ≤ R)
    (bound : ∀ state, Q state ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ R ∧
      ‖(state.1 ((presentations F).bottomEdgeAtSlot slot)).2‖ ≤ R ∧
      (epsilon ^ (1 - upsilon) ≤
          max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
              (state.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
            ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
              (state.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
        epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) :
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedPair := (fixedPairChart data wellFormed F G presentations fixed_shape d) fixed
    let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    let kappa : ℝ := 2 * max 1 T
    let sigma := HardSphere.collisionSphereMeasure d
    let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
    let W : ℝ≥0∞ := sigma Set.univ * V
    let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * 2 ^ (d - 1)
    let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
    let X : ℝ≥0∞ := D * V
    let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal L *
      ENNReal.ofReal (R + ‖fixedPair.2.2‖) * ENNReal.ofReal (2 * R) ^ (d - 1))
    let c : ℝ≥0∞ := ENNReal.ofReal (‖fixedPair.1.2‖ + R) * B
    let g : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
    let Khigh : ℝ≥0∞ := c *
      (X * ENNReal.ofReal (tau.1 : ℝ) + 2 * ENNReal.ofReal kappa * W +
        4 * ENNReal.ofReal L * ENNReal.ofReal kappa * Y +
        Y * ENNReal.ofReal (tau.1 : ℝ))
    let half : ℝ := (2 * R) ^ d +
      16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
        (R + ‖fixedPair.2.2‖) * (2 * R) ^ (d - 1)
    let Khalf : ℝ≥0∞ := c * D * ENNReal.ofReal half * ENNReal.ofReal (tau.1 : ℝ)
    let Ksmall : ℝ≥0∞ := if slot = 0 then
      ENNReal.ofReal (3 + T) * B * W * ENNReal.ofReal (tau.1 : ℝ)
    else
      c * sigma Set.univ * ENNReal.ofReal (2 * R) *
        ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) * ENNReal.ofReal (tau.1 : ℝ)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ free : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed presentations epsilon
          (topChart.symm (fixedPair.1, (free, fixedPair.2)))
        ∂(volume : Measure (PhasePoint d))) ≤
      g * (Khigh + Khalf + Ksmall) := by
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedPair := (fixedPairChart data wellFormed F G presentations fixed_shape d) fixed
  let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let kappa : ℝ := 2 * max 1 T
  let sigma := HardSphere.collisionSphereMeasure d
  let V : ℝ≥0∞ := volume (Metric.closedBall (0 : Velocity d) R)
  let W : ℝ≥0∞ := sigma Set.univ * V
  let D : ℝ≥0∞ := (d : ℝ≥0∞) * 2 * 2 ^ (d - 1)
  let L : ℝ := 1 + |Real.log epsilon| / Real.log 2
  let X : ℝ≥0∞ := D * V
  let Y : ℝ≥0∞ := D * (8 * ENNReal.ofReal L *
    ENNReal.ofReal (R + ‖fixedPair.2.2‖) * ENNReal.ofReal (2 * R) ^ (d - 1))
  let c : ℝ≥0∞ := ENNReal.ofReal (‖fixedPair.1.2‖ + R) * B
  let g : ℝ≥0∞ := ENNReal.ofReal (epsilon ^ upsilon)
  let Khigh : ℝ≥0∞ := c *
    (X * ENNReal.ofReal (tau.1 : ℝ) + 2 * ENNReal.ofReal kappa * W +
      4 * ENNReal.ofReal L * ENNReal.ofReal kappa * Y +
      Y * ENNReal.ofReal (tau.1 : ℝ))
  let half : ℝ := (2 * R) ^ d +
    16 * (1 + upsilon * |Real.log epsilon| / Real.log 2) *
      (R + ‖fixedPair.2.2‖) * (2 * R) ^ (d - 1)
  let Khalf : ℝ≥0∞ := c * D * ENNReal.ofReal half * ENNReal.ofReal (tau.1 : ℝ)
  let Ksmall : ℝ≥0∞ := if slot = 0 then
    ENNReal.ofReal (3 + T) * B * W * ENNReal.ofReal (tau.1 : ℝ)
  else
    c * sigma Set.univ * ENNReal.ofReal (2 * R) *
      ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) * ENNReal.ofReal (tau.1 : ℝ)
  let backward := backwardRegularStateKernel (d := d) schedule
    wellFormed.linePathWellFormed presentations epsilon
  let mu := fun free : PhasePoint d =>
    backward (topChart.symm (fixedPair.1, (free, fixedPair.2)))
  let integral := fun P : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ =>
    ∫⁻ free : PhasePoint d, ∫⁻ state, P state ∂mu free ∂(volume : Measure (PhasePoint d))
  let factor := ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon)
  have upsilon_one : 0 < upsilon ∧ upsilon < 1 :=
    ⟨hupsilon.1, lt_of_le_of_lt hupsilon.2 (by norm_num : (1 : ℝ) / 3 < 1)⟩
  have hkappa : 0 < kappa :=
    mul_pos (by norm_num : (0 : ℝ) < 2)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have gain_nonnegative : 0 ≤ epsilon ^ upsilon := (Real.rpow_pos_of_pos he _).le
  change factor * integral Q ≤ g * (Khigh + Khalf + Ksmall)
  by_cases speed_high :
      epsilon ^ (1 - upsilon) ≤ kappa * ‖fixedPair.1.2 - fixedPair.2.2‖
  · have high :=
      IncomingOMixedScaledHighSpeedGain.lintegral_backward_density_scaled_high_speed_le
        data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hC hO hd he heOne
        upsilon kappa upsilon_one hkappa tau fixed Q hQ B R hR speed_high bound
        (fun state nonzero => by
          obtain ⟨domain, firstSpeed, secondSpeed, _alternative⟩ := support state nonzero
          exact ⟨domain, firstSpeed, secondSpeed⟩)
    have high_normalized : factor * integral Q ≤ g * Khigh := by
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
        (2 * max 1 T) * ‖fixedPair.1.2 - fixedPair.2.2‖ <
          epsilon ^ (1 - upsilon) :=
      lt_of_not_ge speed_high
    let axis : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ :=
      fun state =>
        ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
            (state.1 ((presentations G).bottomEdgeAtSlot 1)).1 +
          state.2 F • ((state.1 ((presentations F).topEdgeAtSlot 0)).2 -
            (state.1 ((presentations G).bottomEdgeAtSlot 1)).2)‖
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
        s.indicator Q state ≤ B := by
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
      IncomingOMixedHalfAxisGain.lintegral_backward_density_half_axis_le
        data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hC hO hd he heOne upsilon upsilon_one
        tau fixed Qhalf half_measurable (B) R hR (cutoff_bound large)
        (fun state nonzero => by
          obtain ⟨original, member⟩ := cutoff_support large state nonzero
          obtain ⟨domain, firstSpeed, secondSpeed, _alternative⟩ := support state original
          exact ⟨domain, firstSpeed, secondSpeed, member⟩)
    have half_normalized : factor * integral Qhalf ≤ g * Khalf := by
      calc
        _ ≤ (c * (D * ENNReal.ofReal (epsilon ^ upsilon * half))) *
            ENNReal.ofReal (tau.1 : ℝ) := half_bound
        _ = _ := by
          rw [ENNReal.ofReal_mul gain_nonnegative]
          dsimp only [g, Khalf]
          ac_rfl
    have small_bound :=
      IncomingOMixedSmallAxisGain.lintegral_backward_density_small_axis_le
        data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hC hO
        (lt_of_lt_of_le (by decide : 0 < 2) hd) (fun _ => hd) he heOne upsilon
        ⟨hupsilon.1.le, hupsilon.2⟩ tau fixed Qsmall small_measurable
        (B) R hR speed_low (cutoff_bound largeᶜ)
        (fun state nonzero => by
          obtain ⟨original, outside⟩ := cutoff_support largeᶜ state nonzero
          obtain ⟨domain, firstSpeed, _secondSpeed, alternative⟩ := support state original
          refine ⟨domain, firstSpeed, ?_, alternative⟩
          exact lt_of_not_ge outside)
    have small_normalized : factor * integral Qsmall ≤ g * Ksmall := by
      calc
        _ ≤ if slot = 0 then
              g * ENNReal.ofReal (3 + T) * B * W * ENNReal.ofReal (tau.1 : ℝ)
            else
              c * g * sigma Set.univ * ENNReal.ofReal (2 * R) *
                ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) *
                ENNReal.ofReal (tau.1 : ℝ) := small_bound
        _ = _ := by
          by_cases firstSlot : slot = 0
          · simp only [Ksmall, ite_eq_left firstSlot]
            ac_rfl
          · simp only [Ksmall, ite_eq_right firstSlot]
            ac_rfl
    have splitQ : Qhalf + Qsmall = Q := Set.indicator_self_add_compl large Q
    letI : IsSFiniteKernel backward := isSFiniteKernel_backwardRegularStateKernel
      schedule wellFormed.linePathWellFormed presentations epsilon
    have coordinatesMeasurable : Measurable (fun free : PhasePoint d =>
        (fixedPair.1, (free, fixedPair.2))) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have topInputMeasurable := topChart.symm.measurable.comp coordinatesMeasurable
    have halfRawMeasurable : Measurable
        (fun top : Definition73LinePhaseConfiguration d data.incidence =>
          ∫⁻ state, Qhalf state ∂backward top) :=
      half_measurable.lintegral_kernel
    have halfProfileMeasurable := halfRawMeasurable.comp topInputMeasurable
    change Measurable (fun free : PhasePoint d => ∫⁻ state, Qhalf state ∂mu free)
      at halfProfileMeasurable
    have integral_split : integral Q = integral Qhalf + integral Qsmall := by
      calc
        _ = ∫⁻ free : PhasePoint d, ∫⁻ state, Qhalf state + Qsmall state
              ∂mu free ∂(volume : Measure (PhasePoint d)) := by
          apply lintegral_congr
          intro free
          apply lintegral_congr
          intro state
          exact congrFun splitQ.symm state
        _ = ∫⁻ free : PhasePoint d,
              ((∫⁻ state, Qhalf state ∂mu free) + ∫⁻ state, Qsmall state ∂mu free)
              ∂(volume : Measure (PhasePoint d)) := by
          apply lintegral_congr
          intro free
          exact lintegral_add_left half_measurable Qsmall
        _ = _ := lintegral_add_left halfProfileMeasurable
          (fun free : PhasePoint d => ∫⁻ state, Qsmall state ∂mu free)
    have coefficient_le : Khalf + Ksmall ≤ Khigh + Khalf + Ksmall :=
      add_le_add (le_add_of_nonneg_left (show 0 ≤ Khigh from bot_le)) le_rfl
    calc
      _ = factor * (integral Qhalf + integral Qsmall) := by
        rw [integral_split]
      _ = factor * integral Qhalf +
          factor * integral Qsmall := mul_add _ _ _
      _ ≤ g * Khalf + g * Ksmall := add_le_add half_normalized small_normalized
      _ = g * (Khalf + Ksmall) := (mul_add _ _ _).symm
      _ ≤ _ := mul_le_mul_right coefficient_le g

end

end Boltzmann.Molecule.IncomingOMixedBranchAssembly
