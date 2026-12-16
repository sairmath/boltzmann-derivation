module

public import Boltzmann.Molecule.Definition73RadialIncomingDisintegrationAggregate
public import Boltzmann.Molecule.Definition73RadiusExtractionScalar
public import Boltzmann.Molecule.Definition73RadialSpatialDilation
public import Boltzmann.Molecule.Definition73RadialContactTimeDilation

/-!
# Definition 7.3: fixed-positive-radius incoming disintegration

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and the radial/time calculation in Proposition 7.5, printed page 66.

The actual spatial/radial-time and incoming surface/time integrals have the
same positive-dilation exponent d. Apply their proved radius-integrated
identity to the radius-rescaled test supported on the literal interval
(1,2). At every radius in that interval, each rescaled integral is its
fixed-epsilon counterpart times the same weight (rho/epsilon)^d. Integrating
the weight gives the actual finite positive extraction scalar, which can be
cancelled even when the compared integrals are infinite.

Thus the conclusion holds at each fixed positive epsilon. It is not an
inference of pointwise equality from aggregate equality, nor an extraction
of an unspecified almost-everywhere radius. Every reparametrization is the
explicit reciprocal scaling of the existing position and time readers.

The only geometric premises are positive dimension and positive radius;
relative velocity may be zero. The contact sphere retains its original
unnormalized surface coefficient, and the radial-time measure retains its
actual inverse-flux singular fiber. No global associated Delta product,
outgoing-vector kernel identity, chronology, or complete Proposition 7.5
is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Reciprocal rescaling of the actual spatial/radial-time test at a
positive comparison radius produces the exact fixed-epsilon integral and
the determinant weight. This follows from dilation, not disintegration. -/
theorem lintegral_definition73RadialTimeMeasure_position_radius_rescaling
    {d : ℕ} {epsilon rho : ℝ} (he : 0 < epsilon) (hrho : 0 < rho)
    (u : Velocity d) {F : Velocity d × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ t, F ((epsilon / rho) • x, (epsilon / rho) * t)
        ∂definition73RadialTimeMeasure x u rho =
      ENNReal.ofReal ((rho / epsilon) ^ d) *
        ∫⁻ x, ∫⁻ t, F (x, t) ∂definition73RadialTimeMeasure x u epsilon := by
  have ha : 0 < rho / epsilon := div_pos hrho he
  have hradius : (rho / epsilon) * epsilon = rho := div_mul_cancel₀ rho he.ne'
  have hreciprocal : (epsilon / rho) * (rho / epsilon) = 1 := by
    field_simp [he.ne', hrho.ne']
  have htest : Measurable (fun p : Velocity d × ℝ ↦
      F ((epsilon / rho) • p.1, (epsilon / rho) * p.2)) :=
    hF.comp (by fun_prop)
  have h := lintegral_definition73RadialTimeMeasure_position_dilation
    (F := fun p : Velocity d × ℝ ↦ F ((epsilon / rho) • p.1, (epsilon / rho) * p.2))
    ha u epsilon htest
  rw [hradius] at h
  simpa only [smul_smul, ← mul_assoc, hreciprocal, one_smul, one_mul] using h

/-- The incoming surface/time integral has exactly the same reciprocal
radius-test law, using the actual surface and ordinary-time dilation. -/
theorem lintegral_definition73RadialContactMeasure_incoming_time_radius_rescaling
    {d : ℕ} (hd : 0 < d) {epsilon rho : ℝ} (he : 0 < epsilon) (hrho : 0 < rho)
    (u : Velocity d) {F : Velocity d × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
        F ((epsilon / rho) • (r - t • u), (epsilon / rho) * t)
          ∂definition73RadialContactMeasure d rho =
      ENNReal.ofReal ((rho / epsilon) ^ d) *
        ∫⁻ t, ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
          F (r - t • u, t) ∂definition73RadialContactMeasure d epsilon := by
  have ha : 0 < rho / epsilon := div_pos hrho he
  have hradius : (rho / epsilon) * epsilon = rho := div_mul_cancel₀ rho he.ne'
  have hreciprocal : (epsilon / rho) * (rho / epsilon) = 1 := by
    field_simp [he.ne', hrho.ne']
  have htest : Measurable (fun p : Velocity d × ℝ ↦
      F ((epsilon / rho) • p.1, (epsilon / rho) * p.2)) :=
    hF.comp (by fun_prop)
  have h := lintegral_definition73RadialContactMeasure_incoming_time_dilation
    (F := fun p : Velocity d × ℝ ↦ F ((epsilon / rho) • p.1, (epsilon / rho) * p.2))
    hd ha u epsilon htest
  rw [hradius] at h
  simpa only [smul_smul, ← mul_assoc, hreciprocal, one_smul, one_mul] using h

/-- Genuine incoming disintegration at every fixed positive radius. The
aggregate theorem is applied to a reciprocal-radius test, both sides give
the same explicitly integrated finite positive scalar, and only that
scalar is cancelled. No finiteness of either displayed integral is needed. -/
theorem lintegral_definition73RadialIncomingDisintegration
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (u : Velocity d) {F : Velocity d × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ t, F (x, t) ∂definition73RadialTimeMeasure x u epsilon =
      ∫⁻ t, ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
        F (r - t • u, t) ∂definition73RadialContactMeasure d epsilon := by
  let A : ℝ≥0∞ :=
    ∫⁻ x, ∫⁻ t, F (x, t) ∂definition73RadialTimeMeasure x u epsilon
  let B : ℝ≥0∞ :=
    ∫⁻ t, ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
      F (r - t • u, t) ∂definition73RadialContactMeasure d epsilon
  let interval : Set ℝ := Ioo 1 2
  let weight : ℝ → ℝ≥0∞ := fun rho ↦ ENNReal.ofReal ((rho / epsilon) ^ d)
  let rescaledTest : ℝ × (Velocity d × ℝ) → ℝ≥0∞ := fun p ↦
    F ((epsilon / p.1) • p.2.1, (epsilon / p.1) * p.2.2)
  let G : ℝ × (Velocity d × ℝ) → ℝ≥0∞ :=
    (Prod.fst ⁻¹' interval).indicator rescaledTest
  have hinterval : MeasurableSet interval := measurableSet_Ioo
  have hinterval_positive : interval ⊆ Ioi (0 : ℝ) := by
    intro rho hrho
    exact lt_trans zero_lt_one hrho.1
  have hweight : Measurable weight := by
    dsimp only [weight]
    fun_prop
  have hrescaledTest : Measurable rescaledTest := by
    dsimp only [rescaledTest]
    exact hF.comp (by fun_prop)
  have hG : Measurable G := hrescaledTest.indicator (measurable_fst hinterval)
  have hleft (rho : ℝ) :
      (∫⁻ x, ∫⁻ t, G (rho, (x, t)) ∂definition73RadialTimeMeasure x u rho) =
        interval.indicator (fun rho ↦ weight rho * A) rho := by
    by_cases hrho : rho ∈ interval
    · have hpositive : 0 < rho := hinterval_positive hrho
      simpa only [G, Set.indicator_apply, Set.mem_preimage, hrho, ↓reduceIte,
        rescaledTest, weight, A] using
        lintegral_definition73RadialTimeMeasure_position_radius_rescaling he hpositive u hF
    · simp only [G, Set.indicator_apply, Set.mem_preimage, hrho, ↓reduceIte, lintegral_zero]
  have hright (rho : ℝ) :
      (∫⁻ t, ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
        G (rho, (r - t • u, t)) ∂definition73RadialContactMeasure d rho) =
        interval.indicator (fun rho ↦ weight rho * B) rho := by
    by_cases hrho : rho ∈ interval
    · have hpositive : 0 < rho := hinterval_positive hrho
      simpa only [G, Set.indicator_apply, Set.mem_preimage, hrho, ↓reduceIte,
        rescaledTest, weight, B] using
        lintegral_definition73RadialContactMeasure_incoming_time_radius_rescaling
          hd he hpositive u hF
    · simp only [G, Set.indicator_apply, Set.mem_preimage, hrho, ↓reduceIte, lintegral_zero]
  have hscalar (C : ℝ≥0∞) :
      (∫⁻ rho in Ioi (0 : ℝ), interval.indicator (fun rho ↦ weight rho * C) rho) =
        definition73RadiusExtractionScalar d epsilon * C := by
    rw [lintegral_indicator hinterval,
      Measure.restrict_restrict_of_subset hinterval_positive, lintegral_mul_const C hweight]
    rfl
  have hleft_total :
      (∫⁻ rho in Ioi (0 : ℝ), ∫⁻ x,
        ∫⁻ t, G (rho, (x, t)) ∂definition73RadialTimeMeasure x u rho) =
        definition73RadiusExtractionScalar d epsilon * A := by
    calc
      _ = ∫⁻ rho in Ioi (0 : ℝ),
          interval.indicator (fun rho ↦ weight rho * A) rho := lintegral_congr hleft
      _ = _ := hscalar A
  have hright_total :
      (∫⁻ rho in Ioi (0 : ℝ), ∫⁻ t,
        ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
          G (rho, (r - t • u, t)) ∂definition73RadialContactMeasure d rho) =
        definition73RadiusExtractionScalar d epsilon * B := by
    calc
      _ = ∫⁻ rho in Ioi (0 : ℝ),
          interval.indicator (fun rho ↦ weight rho * B) rho := lintegral_congr hright
      _ = _ := hscalar B
  change A = B
  apply definition73RadiusExtractionScalar_mul_cancel d he
  exact hleft_total.symm.trans
    ((lintegral_definition73RadialIncomingDisintegration_aggregate hd u hG).trans hright_total)

end

end Boltzmann.Molecule
