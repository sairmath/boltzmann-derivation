module

public import Boltzmann.Estimates.PairFactorization

/-!
# Where `eps^d` comes from

The excluded-overlap estimate now rests on a two-particle bound: the integral of
`f(z_1) f(z_2)` over the region where the two positions are within `eps` should
be at most a constant times `eps^d`.  This file proves that, from a bound on the
spatial density.

The mechanism is the one the source has in mind.  Integrating out the second
particle's velocity turns `f` into a spatial density; if that density is
bounded, the second particle's contribution is at most the bound times the
volume of the ball of radius `eps` around the first particle's position, and
that volume is a constant times `eps^d`.  The first particle then contributes
the total mass.

So the `eps^d` is not assumed: it is the volume of a `d`-dimensional Euclidean
ball, and the constant is the explicit one Mathlib computes,
`sqrt(pi)^d / Gamma(d/2 + 1)`.

What stays a hypothesis *here* is the bound on the spatial density, and it is
taken in its almost-everywhere form.  That is deliberate: an essential supremum
controls a density only almost everywhere, so assuming more would put this file
above what equation (1.16) provides.  The pointwise form implies it, so a caller
holding the stronger bound loses nothing.

It is derived one file further on.  `MaxwellianDensity.lean` obtains it from the
`L^infinity` Maxwellian bound by integrating a Gaussian in velocity, which is
the step (1.29) exists to supply.

Positive dimension is needed and is a hypothesis.  The ball-volume formula is
stated for a nonempty index type, and in dimension zero the whole space is a
point, so nothing of the form `eps^d` could hold.  The source works in `d >= 2`
throughout.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory Metric
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-! ## The volume of a ball in position space -/

/-- The explicit constant in the volume of a `d`-dimensional Euclidean ball. -/
def euclideanBallVolumeConstant (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))

/-- The volume of a ball in position space is a constant times `r^d`.

This is Mathlib's computation, read at the paper's position space.  It needs a
positive dimension: for `d = 0` the index type is empty and the formula does not
apply. -/
theorem volume_position_ball (hd : 0 < d) (x : Boltzmann.Position d) (r : ℝ) :
    volume (ball x r) =
      (ENNReal.ofReal r) ^ d * euclideanBallVolumeConstant d := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [EuclideanSpace.volume_ball (Fin d) x r, Fintype.card_fin]
  rfl

/-! ## The spatial density bound -/

/-- A uniform bound on the spatial density of `f`.

Integrating a phase density in velocity gives the density in position; this
says that density is bounded.  It is what the standing bound (1.29) is meant to
supply, and it is taken directly here rather than derived from it, which is the
weaker of the two assumptions. -/
def SpatialDensityBound (f : Boltzmann.PhasePoint d → ℝ≥0∞) (rho : ℝ≥0∞) :
    Prop :=
  ∀ x : Boltzmann.Position d,
    (∫⁻ v : Boltzmann.Velocity d, f (x, v) ∂volume) ≤ rho

/-- The almost-everywhere form of the spatial density bound.

This is what equation (1.16) yields, since an essential supremum controls the
density only almost everywhere.  Every estimate below is stated against this
weaker hypothesis; the pointwise form implies it. -/
def AESpatialDensityBound (f : Boltzmann.PhasePoint d → ℝ≥0∞) (rho : ℝ≥0∞) :
    Prop :=
  ∀ᵐ x : Boltzmann.Position d ∂volume,
    (∫⁻ v : Boltzmann.Velocity d, f (x, v) ∂volume) ≤ rho

theorem SpatialDensityBound.ae {f : Boltzmann.PhasePoint d → ℝ≥0∞}
    {rho : ℝ≥0∞} (h : SpatialDensityBound f rho) :
    AESpatialDensityBound f rho :=
  Filter.Eventually.of_forall h

/-- The set of phase points whose position is within `eps` of a given point is
a ball crossed with all velocities. -/
theorem nearbySet_eq_prod (x₀ : Boltzmann.Position d) (ε : ℝ) :
    {z : Boltzmann.PhasePoint d | dist z.1 x₀ < ε} =
      ball x₀ ε ×ˢ (Set.univ : Set (Boltzmann.Velocity d)) := by
  ext z
  simp [Metric.mem_ball]

/-- **The local mass bound.**

The mass of `f` within `eps` of a fixed position is at most the spatial-density
bound times the volume of the ball, hence a constant times `eps^d`. -/
theorem lintegral_nearby_le {f : Boltzmann.PhasePoint d → ℝ≥0∞}
    (hf : Measurable f) {rho : ℝ≥0∞} (hrho : AESpatialDensityBound f rho)
    (hd : 0 < d) (x₀ : Boltzmann.Position d) (ε : ℝ) :
    (∫⁻ z in {z : Boltzmann.PhasePoint d | dist z.1 x₀ < ε}, f z ∂volume) ≤
      rho * ((ENNReal.ofReal ε) ^ d * euclideanBallVolumeConstant d) := by
  rw [nearbySet_eq_prod, Boltzmann.phasePoint_volume_eq_prod,
    ← Measure.restrict_prod_eq_prod_univ, lintegral_prod _ hf.aemeasurable]
  calc (∫⁻ x in ball x₀ ε, ∫⁻ v, f (x, v) ∂volume ∂volume)
      ≤ ∫⁻ _x in ball x₀ ε, rho ∂volume :=
        lintegral_mono_ae (ae_restrict_of_ae hrho)
    _ = rho * volume (ball x₀ ε) := by
        rw [setLIntegral_const, mul_comm]
    _ = rho * ((ENNReal.ofReal ε) ^ d * euclideanBallVolumeConstant d) := by
        rw [volume_position_ball hd]

/-! ## The two-particle bound on a pair of phase points -/

/-- The pairs of phase points whose positions are within `eps`. -/
def closePairPhaseSet (d : ℕ) (ε : ℝ) :
    Set (Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) :=
  {w | dist w.1.1 w.2.1 < ε}

theorem measurableSet_closePairPhaseSet (d : ℕ) (ε : ℝ) :
    MeasurableSet (closePairPhaseSet d ε) := by
  unfold closePairPhaseSet
  measurability

/-- **The two-particle estimate.**

Under a spatial-density bound and a bound on the total mass, the two-particle
integral over the close-pair region is at most a constant times `eps^d`.

This is the analytic content of the excluded-overlap error.  Both hypotheses are
about `f` alone; the `eps^d` is the ball volume, and the constant is explicit
given `rho` and the mass bound. -/
theorem lintegral_closePairPhaseSet_le {f : Boltzmann.PhasePoint d → ℝ≥0∞}
    (hf : Measurable f) {rho mass : ℝ≥0∞}
    (hrho : AESpatialDensityBound f rho)
    (hmass : (∫⁻ z : Boltzmann.PhasePoint d, f z ∂volume) ≤ mass)
    (hd : 0 < d) (ε : ℝ) :
    (∫⁻ w in closePairPhaseSet d ε, f w.1 * f w.2 ∂volume) ≤
      mass * (rho * ((ENNReal.ofReal ε) ^ d * euclideanBallVolumeConstant d)) := by
  have hprod : Measurable fun w : Boltzmann.PhasePoint d ×
      Boltzmann.PhasePoint d ↦ f w.1 * f w.2 :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hinner : ∀ z₁ : Boltzmann.PhasePoint d,
      (∫⁻ z₂, (closePairPhaseSet d ε).indicator
          (fun w : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d ↦
            f w.1 * f w.2) (z₁, z₂) ∂volume) ≤
        f z₁ * (rho * ((ENNReal.ofReal ε) ^ d *
          euclideanBallVolumeConstant d)) := by
    intro z₁
    have hpt : ∀ z₂ : Boltzmann.PhasePoint d,
        (closePairPhaseSet d ε).indicator
            (fun w : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d ↦
              f w.1 * f w.2) (z₁, z₂) =
          {z : Boltzmann.PhasePoint d | dist z.1 z₁.1 < ε}.indicator
            (fun z ↦ f z₁ * f z) z₂ := by
      intro z₂
      by_cases hz : dist z₂.1 z₁.1 < ε
      · have h1 : (z₁, z₂) ∈ closePairPhaseSet d ε := by
          simpa [closePairPhaseSet, dist_comm] using hz
        have h2 : z₂ ∈ {z : Boltzmann.PhasePoint d | dist z.1 z₁.1 < ε} := hz
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : (z₁, z₂) ∉ closePairPhaseSet d ε := by
          simpa [closePairPhaseSet, dist_comm] using hz
        have h2 : z₂ ∉ {z : Boltzmann.PhasePoint d | dist z.1 z₁.1 < ε} := hz
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    simp only [hpt]
    rw [lintegral_indicator
      (measurableSet_lt (by measurability) measurable_const) _,
      lintegral_const_mul _ hf]
    exact mul_le_mul' le_rfl (lintegral_nearby_le hf hrho hd z₁.1 ε)
  calc (∫⁻ w in closePairPhaseSet d ε, f w.1 * f w.2 ∂volume)
      = ∫⁻ w, (closePairPhaseSet d ε).indicator
          (fun w ↦ f w.1 * f w.2) w ∂volume :=
        (lintegral_indicator (measurableSet_closePairPhaseSet d ε) _).symm
    _ = ∫⁻ z₁, ∫⁻ z₂, (closePairPhaseSet d ε).indicator
          (fun w ↦ f w.1 * f w.2) (z₁, z₂) ∂volume ∂volume := by
        rw [Boltzmann.phasePoint_volume_eq_prod (d := d)] at *
        exact lintegral_prod _
          (hprod.indicator (measurableSet_closePairPhaseSet d ε)).aemeasurable
    _ ≤ ∫⁻ z₁, f z₁ * (rho * ((ENNReal.ofReal ε) ^ d *
          euclideanBallVolumeConstant d)) ∂volume :=
        lintegral_mono hinner
    _ ≤ mass * (rho * ((ENNReal.ofReal ε) ^ d *
          euclideanBallVolumeConstant d)) := by
        rw [lintegral_mul_const _ hf]
        exact mul_le_mul' hmass le_rfl

/-! ## Transporting the bound to the two-label index -/

/-- The two distinguished labels, enumerated in order. -/
def distinguishedIndexEquiv {s : ℕ} {i j : Fin s} (hij : i ≠ j) :
    Fin 2 ≃ Subtype (IsDistinguished i j) where
  toFun := ![firstDistinguished i j, secondDistinguished i j]
  invFun k := if (k : Fin s) = i then 0 else 1
  left_inv := by
    rw [Function.leftInverse_iff_comp]
    funext n
    fin_cases n
    · simp [firstDistinguished]
    · simp [secondDistinguished, Ne.symm hij]
  right_inv := by
    intro k
    by_cases hk : (k : Fin s) = i
    · simp only [hk]
      exact Subtype.ext (by simp [firstDistinguished, hk])
    · have hkj : (k : Fin s) = j := k.2.resolve_left hk
      simp only [hk]
      exact Subtype.ext (by simp [secondDistinguished, hkj])

/-- Reading a two-label configuration as an ordered pair of phase points. -/
def pairPhaseEquiv {s : ℕ} {i j : Fin s} (hij : i ≠ j) :
    (Subtype (IsDistinguished i j) → Boltzmann.PhasePoint d) ≃ᵐ
      (Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) :=
  (MeasurableEquiv.arrowCongr' (distinguishedIndexEquiv hij)
      (MeasurableEquiv.refl (Boltzmann.PhasePoint d))).symm.trans
    MeasurableEquiv.finTwoArrow

theorem pairPhaseEquiv_apply {s : ℕ} {i j : Fin s} (hij : i ≠ j)
    (y : Subtype (IsDistinguished i j) → Boltzmann.PhasePoint d) :
    pairPhaseEquiv hij y =
      (y (firstDistinguished i j), y (secondDistinguished i j)) := rfl

theorem measurePreserving_pairPhaseEquiv {s : ℕ} {i j : Fin s} (hij : i ≠ j) :
    MeasurePreserving (pairPhaseEquiv (d := d) hij) volume volume :=
  (volume_preserving_finTwoArrow (Boltzmann.PhasePoint d)).comp
    ((volume_preserving_arrowCongr' (distinguishedIndexEquiv hij)
      (MeasurableEquiv.refl (Boltzmann.PhasePoint d))
      (MeasurePreserving.id _)).symm _)

/-- The two-label constraint is the preimage of the pair constraint. -/
theorem closePairConstraint_eq_preimage {s : ℕ} {i j : Fin s} (hij : i ≠ j)
    (ε : ℝ) :
    closePairConstraint d ε i j = pairPhaseEquiv hij ⁻¹' closePairPhaseSet d ε :=
  rfl

/-- The product over the two distinguished labels is the product of the two
values. -/
theorem prod_distinguished {s : ℕ} {i j : Fin s} (hij : i ≠ j)
    (f : Boltzmann.PhasePoint d → ℝ≥0∞)
    (y : Subtype (IsDistinguished i j) → Boltzmann.PhasePoint d) :
    (∏ k, f (y k)) =
      f (y (firstDistinguished i j)) * f (y (secondDistinguished i j)) := by
  rw [← Equiv.prod_comp (distinguishedIndexEquiv hij) fun k ↦ f (y k),
    Fin.prod_univ_two]
  rfl

/-- **The two-particle bound, read at the two distinguished labels.** -/
theorem lintegral_closePairConstraint_eq {s : ℕ}
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f)
    {i j : Fin s} (hij : i ≠ j) (ε : ℝ) :
    (∫⁻ y in closePairConstraint d ε i j, ∏ k, f (y k) ∂volume) =
      ∫⁻ w in closePairPhaseSet d ε, f w.1 * f w.2 ∂volume := by
  have hB := measurableSet_closePairPhaseSet d ε
  have hprod : Measurable fun w : Boltzmann.PhasePoint d ×
      Boltzmann.PhasePoint d ↦ f w.1 * f w.2 :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hA : MeasurableSet (closePairConstraint d ε i j) := by
    rw [closePairConstraint_eq_preimage hij]
    exact (pairPhaseEquiv hij).measurable hB
  calc (∫⁻ y in closePairConstraint d ε i j, ∏ k, f (y k) ∂volume)
      = ∫⁻ y, (closePairConstraint d ε i j).indicator
          (fun y ↦ ∏ k, f (y k)) y ∂volume := (lintegral_indicator hA _).symm
    _ = ∫⁻ y, (closePairPhaseSet d ε).indicator
          (fun w ↦ f w.1 * f w.2) (pairPhaseEquiv hij y) ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ closePairConstraint d ε i j
        · have hy' : pairPhaseEquiv hij y ∈ closePairPhaseSet d ε := hy
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
          exact prod_distinguished hij f y
        · have hy' : pairPhaseEquiv hij y ∉ closePairPhaseSet d ε := hy
          rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    _ = ∫⁻ w, (closePairPhaseSet d ε).indicator
          (fun w ↦ f w.1 * f w.2) w ∂volume :=
        (measurePreserving_pairPhaseEquiv hij).lintegral_comp (hprod.indicator hB)
    _ = ∫⁻ w in closePairPhaseSet d ε, f w.1 * f w.2 ∂volume :=
        lintegral_indicator hB _

/-- **The excluded-overlap close-pair hypothesis, discharged.**

A spatial-density bound and unit mass give the `s`-particle close-pair bound of
the excluded-overlap estimate, with the constant `rho` times the ball-volume
constant and the factor `eps^d` explicit.

Nothing is assumed about `s` particles any more.  What is assumed is a bound on
the spatial density of `f`, which is the primitive form of what the standing
bound (1.29) provides. -/
theorem closePairBound_of_spatialDensity {s : ℕ}
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f) {rho : ℝ≥0∞}
    (hrho : AESpatialDensityBound f rho)
    (hmass : (∫⁻ z : Boltzmann.PhasePoint d, f z ∂volume) = 1)
    (hd : 0 < d) (ε : ℝ) :
    ClosePairBound d s ε (Statistical.productDensity f)
      (rho * ((ENNReal.ofReal ε) ^ d * euclideanBallVolumeConstant d)) := by
  refine closePairBound_of_pairConstraint hf hmass fun i j hij ↦ ?_
  rw [lintegral_closePairConstraint_eq hf hij]
  simpa using lintegral_closePairPhaseSet_le hf hrho hmass.le hd ε

/-- **The excluded-overlap estimate of page 62, with no remaining hypothesis
about the geometry.**

For a phase density of unit mass with bounded spatial density, in positive
dimension, the mass of the tensor product outside the non-overlap domain is at
most `s^2` times the density bound times the volume of an `eps`-ball.

This is the source's `C s^2 eps^d`, with `C` now an explicit expression in the
spatial-density bound and the dimension rather than an unspecified constant.
The remaining hypotheses are exactly the two properties of `f` the source uses:
unit mass, which is conservation of mass for the Boltzmann equation, and a
bounded spatial density, which is what the standing bound (1.29) provides. -/
theorem lintegral_productDensity_compl_nonoverlapSet_le_of_spatialDensity
    {s : ℕ} {f : Boltzmann.PhasePoint d → ℝ≥0∞} (hf : Measurable f)
    {rho : ℝ≥0∞} (hrho : AESpatialDensityBound f rho)
    (hmass : (∫⁻ z : Boltzmann.PhasePoint d, f z ∂volume) = 1)
    (hd : 0 < d) (ε : ℝ) :
    (∫⁻ z in (Boltzmann.nonoverlapSet d s ε)ᶜ,
        Statistical.productDensity f z ∂volume) ≤
      (s : ℝ≥0∞) ^ 2 *
        (rho * ((ENNReal.ofReal ε) ^ d * euclideanBallVolumeConstant d)) :=
  lintegral_compl_nonoverlapSet_le_sq
    (closePairBound_of_spatialDensity hf hrho hmass hd ε)

end

end Boltzmann.Estimates
