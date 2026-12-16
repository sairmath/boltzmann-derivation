module

public import Boltzmann.Estimates.BolToL1
public import Boltzmann.Estimates.PageSixtyTwoStepFiveLogRate
public import Boltzmann.Main.ConcreteModel

/-!
# Conditional initial close-union bound for the Proposition-5.18 route

Equation (1.17) bounds the initial datum in `Bol_(2 beta)`.  Under the
explicit `LatticeBallsCover d` premise, its first `Bol`-norm consequence gives
an almost-everywhere spatial-density bound.  This module uses that bound to
control the mass in a finite union of closed position balls by the corrected
auxiliary quantity

```text
C(B0, beta, d) * card(H) * epsilon^d,
```

and absorbs a fixed polylogarithmic cardinality bound below one uniform
positive epsilon threshold.  The closed balls retain the non-strict contact
condition used in the route to equation (5.81).

This is a conservative auxiliary theorem, not a proof or silent correction of
the inequality printed as equation (5.81).  It is conditional on
`LatticeBallsCover d` and makes no all-dimensional claim: for the current
Euclidean unit-lattice-ball representation that cover holds exactly through
dimension four and fails from dimension five onward.  The abstract gradient
conjunct of `concreteMainStatementModel.initialDataAssumptions` is not consumed
by this local estimate.  Moreover, the existing zero-time and closed-time
capstones do not yet carry an `initialDataAssumptions` premise.

For the full Proposition-5.18 range, a separate bridge from the paper's
`A0` cap to a fixed power of `|log epsilon|` is still required.  This module
accepts that fixed logarithmic power and the resulting cardinality comparison
explicitly.  It proves neither Proposition 5.18 nor a cumulant, forest,
zero-time correlation, or `ZeroTimeCorrelationBound` estimate.
-/

@[expose] public section

namespace Boltzmann.Main

open MeasureTheory Metric Boltzmann.Kinetic Boltzmann.Estimates
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

variable {d : ℕ}

private theorem volume_position_closedBall
    (hd : 0 < d) (x : Boltzmann.Position d) (r : ℝ) :
    volume (closedBall x r) =
      (ENNReal.ofReal r) ^ d * euclideanBallVolumeConstant d := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [EuclideanSpace.volume_closedBall (Fin d) x r, Fintype.card_fin]
  rfl

private theorem nearbyClosedSet_eq_prod
    (x₀ : Boltzmann.Position d) (epsilon : ℝ) :
    {z : Boltzmann.PhasePoint d | dist z.1 x₀ ≤ epsilon} =
      closedBall x₀ epsilon ×ˢ
        (Set.univ : Set (Boltzmann.Velocity d)) := by
  ext z
  simp [Metric.mem_closedBall]

private theorem lintegral_nearbyClosed_le
    {f : Boltzmann.PhasePoint d → ℝ≥0∞}
    (hf : Measurable f) {rho : ℝ≥0∞} (hrho : AESpatialDensityBound f rho)
    (hd : 0 < d) (x₀ : Boltzmann.Position d) (epsilon : ℝ) :
    (∫⁻ z in {z : Boltzmann.PhasePoint d | dist z.1 x₀ ≤ epsilon},
      f z ∂volume) ≤
      rho * ((ENNReal.ofReal epsilon) ^ d *
        euclideanBallVolumeConstant d) := by
  rw [nearbyClosedSet_eq_prod, Boltzmann.phasePoint_volume_eq_prod,
    ← Measure.restrict_prod_eq_prod_univ, lintegral_prod _ hf.aemeasurable]
  calc
    (∫⁻ x in closedBall x₀ epsilon,
        ∫⁻ v, f (x, v) ∂volume ∂volume) ≤
        ∫⁻ _x in closedBall x₀ epsilon, rho ∂volume :=
      lintegral_mono_ae (ae_restrict_of_ae hrho)
    _ = rho * volume (closedBall x₀ epsilon) := by
      rw [setLIntegral_const, mul_comm]
    _ = rho * ((ENNReal.ofReal epsilon) ^ d *
        euclideanBallVolumeConstant d) := by
      rw [volume_position_closedBall hd]

private theorem maxwellian_mul_le_bolNorm_of_latticeBallsCover
    {beta : ℝ} (hcov : LatticeBallsCover d)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞) (z : Boltzmann.PhasePoint d) :
    maxwellianWeight beta z * f z ≤ bolNorm beta f := by
  obtain ⟨k, hk⟩ := hcov z.1
  calc
    maxwellianWeight beta z * f z ≤ bolLocalSup beta f k :=
      le_iSup
        (fun w : {w : Boltzmann.PhasePoint d //
          ‖w.1 - Boltzmann.Kinetic.latticePosition k‖ ≤ Real.sqrt (d : ℝ)} ↦
            bolIntegrand beta f w.1)
        ⟨z, hk⟩
    _ ≤ bolNorm beta f := ENNReal.le_tsum k

/-- A finite `Bol_beta` bound gives the almost-everywhere spatial-density
bound needed by the close-pair estimates, conditional on the explicit
Euclidean lattice-ball cover. -/
theorem aeSpatialDensityBound_of_bolNormBounded
    {beta B0 : ℝ} (_hcov : LatticeBallsCover d)
    {f0 : Boltzmann.PhasePoint d → ℝ≥0∞}
    (hB0 : BolNormBounded beta f0 B0) :
    AESpatialDensityBound f0
      (ENNReal.ofReal B0 * gaussianMass beta d) := by
  have hmaxwellian : ∀ z : Boltzmann.PhasePoint d,
      maxwellianWeight beta z * f0 z ≤ ENNReal.ofReal B0 := by
    intro z
    exact
      (maxwellian_mul_le_bolNorm_of_latticeBallsCover _hcov f0 z).trans hB0
  exact (spatialDensityBound_of_maxwellian hmaxwellian).ae

/-- The first conjunct of the current concrete Main initial-data premise gives
the same spatial-density bound at weight `2 * beta`.  The abstract gradient
conjunct is retained by the premise but is not used here. -/
theorem aeSpatialDensityBound_of_concreteMainInitialDataAssumptions
    {beta B0 : ℝ} (_hcov : LatticeBallsCover d)
    (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
    (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d)
    (hinitial :
      (concreteMainStatementModel gradientBound)
        |>.initialDataAssumptions beta B0 (fun z ↦ f0 z)) :
    AESpatialDensityBound (fun z ↦ f0 z)
      (ENNReal.ofReal B0 * gaussianMass (2 * beta) d) := by
  exact aeSpatialDensityBound_of_bolNormBounded _hcov hinitial.1

/-- The `B0`-controlled mass of a finite union of closed epsilon-neighborhoods.
This is the explicit `C * card(H) * epsilon^d` auxiliary; it is not the
inequality printed as equation (5.81). -/
theorem lintegral_initialCloseUnion_le_of_bolNormBounded
    {iota : Type*} [DecidableEq iota]
    (hcov : LatticeBallsCover d)
    {beta B0 : ℝ} {f0 : Boltzmann.PhasePoint d → ℝ≥0∞}
    (hf0 : Measurable f0) (hB0 : BolNormBounded beta f0 B0)
    (hd : 0 < d) (H : Finset iota)
    (anchor : iota → Boltzmann.Position d) (epsilon : ℝ) :
    (∫⁻ z in ⋃ i : {i // i ∈ H},
        {z : Boltzmann.PhasePoint d |
          dist z.1 (anchor i.1) ≤ epsilon}, f0 z ∂volume) ≤
      (H.card : ℝ≥0∞) *
        ((ENNReal.ofReal B0 * gaussianMass beta d) *
          ((ENNReal.ofReal epsilon) ^ d * euclideanBallVolumeConstant d)) := by
  have hrho := aeSpatialDensityBound_of_bolNormBounded hcov hB0
  calc
    (∫⁻ z in ⋃ i : {i // i ∈ H},
        {z : Boltzmann.PhasePoint d |
          dist z.1 (anchor i.1) ≤ epsilon}, f0 z ∂volume) ≤
        ∑' i : {i // i ∈ H},
          ∫⁻ z in {z : Boltzmann.PhasePoint d |
              dist z.1 (anchor i.1) ≤ epsilon}, f0 z ∂volume := by
      exact lintegral_iUnion_le _ _
    _ ≤ ∑' _i : {i // i ∈ H},
        (ENNReal.ofReal B0 * gaussianMass beta d) *
          ((ENNReal.ofReal epsilon) ^ d *
            euclideanBallVolumeConstant d) := by
      apply ENNReal.tsum_le_tsum
      intro i
      exact lintegral_nearbyClosed_le hf0 hrho hd (anchor i.1) epsilon
    _ = (H.card : ℝ≥0∞) *
        ((ENNReal.ofReal B0 * gaussianMass beta d) *
          ((ENNReal.ofReal epsilon) ^ d *
            euclideanBallVolumeConstant d)) := by
      rw [tsum_fintype]
      simp [nsmul_eq_mul]

/-- Fixing `B0` and the polylogarithmic cardinality exponent before
`epsilon0` gives one threshold for every later probability density satisfying
the concrete Main initial-data premise, every finite anchor family, and every
smaller positive epsilon.  This preserves the source-facing allowed-dependency
order while retaining the lattice-cover condition explicitly. -/
theorem exists_pos_initialCloseUnion_lintegral_le_rpow_of_mainInitialData
    (d : ℕ) (beta B0 cardLogPower : ℝ)
    (hd : 2 ≤ d) (hbeta : 0 < beta) (_hB0_nonneg : 0 ≤ B0) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ {iota : Type*} [DecidableEq iota]
        (gradientBound : ℝ → ℝ → NonnegativePhaseDensity d → Prop)
        (_hcov : LatticeBallsCover d)
        (f0 : Boltzmann.Statistical.OneParticleProbabilityDensity d),
        (concreteMainStatementModel gradientBound)
            |>.initialDataAssumptions beta B0 (fun z ↦ f0 z) →
        ∀ (H : Finset iota) (anchor : iota → Boltzmann.Position d)
          (epsilon : ℝ),
          0 < epsilon → epsilon ≤ epsilon0 →
          (H.card : ℝ) ≤ |Real.log epsilon| ^ cardLogPower →
          (∫⁻ z in ⋃ i : {i // i ∈ H},
              {z : Boltzmann.PhasePoint d |
                dist z.1 (anchor i.1) ≤ epsilon}, f0 z ∂volume) ≤
            ENNReal.ofReal
              (epsilon ^ ((d : ℝ) - (1 : ℝ) / 2)) := by
  let constant : ℝ≥0∞ :=
    (ENNReal.ofReal B0 * gaussianMass (2 * beta) d) *
      euclideanBallVolumeConstant d
  have htwoBeta : 0 < 2 * beta := mul_pos (by norm_num) hbeta
  have hconstant : constant ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (gaussianMass_ne_top htwoBeta d)
    · exact ENNReal.ofReal_ne_top
  have hrate : (d : ℝ) - (1 : ℝ) / 2 < (d : ℝ) := by
    linarith
  obtain ⟨epsilon0, hepsilon0, hscalar⟩ :=
    exists_pos_ennreal_const_mul_absLog_rpow_mul_rpow_le_rpow
      constant hconstant cardLogPower (d : ℝ)
        ((d : ℝ) - (1 : ℝ) / 2) hrate
  refine ⟨epsilon0, hepsilon0, ?_⟩
  intro iota inst gradientBound hcov f0 hinitial H anchor epsilon
    hepsilon hepsilon_le hcard
  letI : DecidableEq iota := inst
  have hdpos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hunion := lintegral_initialCloseUnion_le_of_bolNormBounded
    hcov f0.measurable_toFun hinitial.1 hdpos H anchor epsilon
  have hcard_ennreal : (H.card : ℝ≥0∞) ≤
      ENNReal.ofReal (|Real.log epsilon| ^ cardLogPower) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcard
  calc
    (∫⁻ z in ⋃ i : {i // i ∈ H},
        {z : Boltzmann.PhasePoint d |
          dist z.1 (anchor i.1) ≤ epsilon}, f0 z ∂volume) ≤
        (H.card : ℝ≥0∞) *
          ((ENNReal.ofReal B0 * gaussianMass (2 * beta) d) *
            ((ENNReal.ofReal epsilon) ^ d *
              euclideanBallVolumeConstant d)) := hunion
    _ ≤ ENNReal.ofReal (|Real.log epsilon| ^ cardLogPower) *
          ((ENNReal.ofReal B0 * gaussianMass (2 * beta) d) *
            ((ENNReal.ofReal epsilon) ^ d *
              euclideanBallVolumeConstant d)) :=
      mul_le_mul' hcard_ennreal le_rfl
    _ = constant * ENNReal.ofReal (|Real.log epsilon| ^ cardLogPower) *
          ENNReal.ofReal (epsilon ^ (d : ℝ)) := by
      rw [Real.rpow_natCast, ENNReal.ofReal_pow hepsilon.le]
      ring
    _ ≤ ENNReal.ofReal
          (epsilon ^ ((d : ℝ) - (1 : ℝ) / 2)) :=
      hscalar epsilon hepsilon hepsilon_le

end

end Boltzmann.Main
