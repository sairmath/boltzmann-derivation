module

public import Boltzmann.Estimates.ActualSupportLogPowers
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Native volume of two strongly close phase points

Locked source: arXiv:2408.07818v3, Proposition 9.3(3), equation (9.24),
printed pages 78--79, and the first sentence of its proof on printed page 83.
The first phase lies in the original position/velocity boxes. Both the
position and velocity differences of the second phase have the stated
closed-ball radius. A measure-preserving shear gives the exact FOUR native
ball volumes, with scalar one, before any source disintegration is used.

The volume and supported-test statements allow every natural dimension and
all real radii, including empty or degenerate boxes. The real-power formula
requires only positive dimension and positive power bases. It exposes the
paper's epsilon exponent without asserting a two-atom source identity,
time-gap restriction, fixed-end normalization, or the complete {44} gain.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.StrongClosePhasePairVolume

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The literal simultaneous position AND velocity proximity region. -/
def pairRegion (d : ℕ) (center : Position d) (R r : ℝ) :
    Set (PhasePoint d × PhasePoint d) :=
  {pair | ‖pair.1.1 - center‖ ≤ R ∧ ‖pair.1.2‖ ≤ R ∧
    ‖pair.2.1 - pair.1.1‖ ≤ r ∧ ‖pair.2.2 - pair.1.2‖ ≤ r}

/-- The original closed inequalities define a measurable phase-pair set. -/
theorem measurableSet_pairRegion (d : ℕ) (center : Position d) (R r : ℝ) :
    MeasurableSet (pairRegion d center R r) := by
  have firstPosition : Measurable
      (fun pair : PhasePoint d × PhasePoint d => ‖pair.1.1 - center‖) := by fun_prop
  have firstVelocity : Measurable
      (fun pair : PhasePoint d × PhasePoint d => ‖pair.1.2‖) := by fun_prop
  have positionGap : Measurable
      (fun pair : PhasePoint d × PhasePoint d => ‖pair.2.1 - pair.1.1‖) := by fun_prop
  have velocityGap : Measurable
      (fun pair : PhasePoint d × PhasePoint d => ‖pair.2.2 - pair.1.2‖) := by fun_prop
  exact (measurableSet_le firstPosition measurable_const).inter
    ((measurableSet_le firstVelocity measurable_const).inter
      ((measurableSet_le positionGap measurable_const).inter
        (measurableSet_le velocityGap measurable_const)))

/-- Scalar-one native product volume: the second phase is translated by
the first, not treated as an independently centered support box. -/
theorem volume_pairRegion (d : ℕ) (center : Position d) (R r : ℝ) :
    (volume : Measure (PhasePoint d × PhasePoint d)) (pairRegion d center R r) =
      ((volume : Measure (Position d)) (Metric.closedBall center R) *
        (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) R)) *
      ((volume : Measure (Position d)) (Metric.closedBall (0 : Position d) r) *
        (volume : Measure (Velocity d)) (Metric.closedBall (0 : Velocity d) r)) := by
  let box : Set (PhasePoint d × PhasePoint d) :=
    (Metric.closedBall center R ×ˢ Metric.closedBall (0 : Velocity d) R) ×ˢ
      (Metric.closedBall (0 : Position d) r ×ˢ
        Metric.closedBall (0 : Velocity d) r)
  have boxMeasurable : MeasurableSet box :=
    (measurableSet_closedBall.prod measurableSet_closedBall).prod
      (measurableSet_closedBall.prod measurableSet_closedBall)
  letI : (volume : Measure (PhasePoint d)).IsAddRightInvariant := by
    change ((volume : Measure (Position d)).prod
      (volume : Measure (Velocity d))).IsAddRightInvariant
    infer_instance
  have shearPreserving : MeasurePreserving
      (fun pair : PhasePoint d × PhasePoint d => (pair.1, pair.2 - pair.1))
      (volume : Measure (PhasePoint d × PhasePoint d)) volume :=
    measurePreserving_prod_sub (volume : Measure (PhasePoint d)) volume
  have regionEq : pairRegion d center R r =
      (fun pair : PhasePoint d × PhasePoint d => (pair.1, pair.2 - pair.1)) ⁻¹' box := by
    ext pair
    simp [pairRegion, box, Metric.mem_closedBall, dist_eq_norm, and_assoc]
  rw [regionEq, shearPreserving.measure_preimage boxMeasurable.nullMeasurableSet]
  change ((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d)))
    ((Metric.closedBall center R ×ˢ Metric.closedBall (0 : Velocity d) R) ×ˢ
      (Metric.closedBall (0 : Position d) r ×ˢ
        Metric.closedBall (0 : Velocity d) r)) = _
  rw [Measure.prod_prod, phasePoint_volume_eq_prod, Measure.prod_prod, Measure.prod_prod]

/-- Every real choice of radii gives finite native volume, including in
dimension zero; no positivity convention is hidden in the exact formula. -/
theorem volume_pairRegion_ne_top (d : ℕ) (center : Position d) (R r : ℝ) :
    (volume : Measure (PhasePoint d × PhasePoint d)) (pairRegion d center R r) ≠ ∞ := by
  rw [volume_pairRegion]
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne)
    (ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne)

/-- The native finite-volume bound proves L1 of the SAME signed test.
There is no supplied integrability or non-native source measure premise. -/
theorem integrable_and_abs_integral_le
    {d : ℕ} (center : Position d) (R r B : ℝ) (hB : 0 ≤ B)
    {Q : PhasePoint d × PhasePoint d → ℝ} (hQ : Measurable Q)
    (bound : ∀ pair, |Q pair| ≤ B)
    (support : ∀ pair, Q pair ≠ 0 → pair ∈ pairRegion d center R r) :
    Integrable Q (volume : Measure (PhasePoint d × PhasePoint d)) ∧
      |∫ pair, Q pair ∂volume| ≤
        B * ((volume : Measure (PhasePoint d × PhasePoint d))
          (pairRegion d center R r)).toReal := by
  have pointwise (pair : PhasePoint d × PhasePoint d) :
      ENNReal.ofReal |Q pair| ≤
        (pairRegion d center R r).indicator (fun _ => ENNReal.ofReal B) pair := by
    by_cases inside : pair ∈ pairRegion d center R r
    · rw [Set.indicator_of_mem inside]
      exact ENNReal.ofReal_le_ofReal (bound pair)
    · have vanishes : Q pair = 0 := by
        by_contra nonzero
        exact inside (support pair nonzero)
      rw [vanishes, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
  have normBound : (∫⁻ pair, ENNReal.ofReal |Q pair| ∂volume) ≤
      ENNReal.ofReal B *
        (volume : Measure (PhasePoint d × PhasePoint d)) (pairRegion d center R r) := by
    calc
      _ ≤ ∫⁻ pair, (pairRegion d center R r).indicator
          (fun _ => ENNReal.ofReal B) pair ∂volume := lintegral_mono pointwise
      _ = _ := lintegral_indicator_const (measurableSet_pairRegion d center R r) _
  have boundFinite : ENNReal.ofReal B *
      (volume : Measure (PhasePoint d × PhasePoint d)) (pairRegion d center R r) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_pairRegion_ne_top d center R r)
  have finiteNorm : (∫⁻ pair, ENNReal.ofReal |Q pair| ∂volume) < ∞ :=
    normBound.trans_lt (lt_top_iff_ne_top.mpr boundFinite)
  have integrable : Integrable Q (volume : Measure (PhasePoint d × PhasePoint d)) := by
    refine ⟨hQ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Q).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using finiteNorm
  have realBound : (∫ pair, |Q pair| ∂volume) ≤
      B * ((volume : Measure (PhasePoint d × PhasePoint d))
        (pairRegion d center R r)).toReal := by
    have converted := ENNReal.toReal_mono boundFinite normBound
    have normIntegral := ofReal_integral_eq_lintegral_ofReal integrable.abs
      (Filter.Eventually.of_forall (fun pair => abs_nonneg (Q pair)))
    rw [← normIntegral, ENNReal.toReal_ofReal
      (integral_nonneg (fun pair => abs_nonneg (Q pair))),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at converted
    exact converted
  exact ⟨integrable, abs_integral_le_integral_abs.trans realBound⟩

/-- The paper's ordinary phase-pair volume has the exact epsilon power
`2*d*(1-upsilon)` and logarithmic power `2*d*Cstar`. No small-epsilon or
upsilon restriction is needed for this volume identity itself. -/
theorem volume_pairRegion_real_powers
    {d : ℕ} (hd : 0 < d) {L epsilon : ℝ} (hL : 0 < L) (he : 0 < epsilon)
    (center : Position d) (Cstar upsilon : ℝ) :
    ((volume : Measure (PhasePoint d × PhasePoint d))
      (pairRegion d center (L ^ Cstar) (epsilon ^ (1 - upsilon)))).toReal =
      (Estimates.euclideanBallVolumeConstant d).toReal ^ 4 *
        L ^ (2 * (d : ℝ) * Cstar) *
        epsilon ^ (2 * (d : ℝ) * (1 - upsilon)) := by
  have outer := ActualSupportLogPowers.empty_support_factor_eq_log_power
    hd hL 1 1 Cstar Cstar center
  have inner := ActualSupportLogPowers.empty_support_factor_eq_log_power
    hd he 1 1 (1 - upsilon) (1 - upsilon) (0 : Position d)
  simp only [one_pow, inv_one, one_mul] at outer inner
  rw [volume_pairRegion, ENNReal.toReal_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, outer, inner]
  rw [show (d : ℝ) * (Cstar + Cstar) = 2 * (d : ℝ) * Cstar by ring,
    show (d : ℝ) * ((1 - upsilon) + (1 - upsilon)) =
      2 * (d : ℝ) * (1 - upsilon) by ring]
  ring

end

end Boltzmann.Molecule.StrongClosePhasePairVolume
