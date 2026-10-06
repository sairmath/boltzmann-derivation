module

public import Boltzmann.Molecule.Definition73RadialIncomingDisintegration

/-!
# Definition 7.3: fixed-radius incoming disintegration with the printed flux

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and Proposition 7.5's local radial/time calculation (7.15), printed page 66.
Weight the actual incoming radial-time measure by its actual radial flux.
The fixed-positive-radius disintegration then gives the contact surface
weighted by the printed incoming negative part, with denominator epsilon.

The sphere support theorem identifies the denominator inside each actual
fiber. Outside the strict incoming half-space the negative-part weight
vanishes pointwise, including grazing, so the weighted surface integral
may be written over the whole sphere without a physical null-set claim.
The surface already includes epsilon^(d-1) and the unnormalized sphere area.

Measurable nonnegative observables may have infinite integrals. Arbitrary
measurable real time windows retain their literal endpoints. This constructs
no global associated Delta product, physical indicator or full Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Exact fixed-radius spatial/time disintegration with the actual radial
flux. The full surface carries the printed negative part, not an absolute
value away from incoming configurations. -/
theorem lintegral_definition73RadialIncomingDisintegration_withFlux
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (u : Velocity d) {F : Velocity d × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ t, F (x, t) ∂(definition73RadialTimeMeasure x u epsilon).withDensity
        (definition73RadialFlux x u) =
      ∫⁻ t, ∫⁻ r, ENNReal.ofReal (-min (⟪u, r⟫_ℝ / epsilon) 0) *
        F (r - t • u, t) ∂definition73RadialContactMeasure d epsilon := by
  have hflux : Measurable (fun p : Velocity d × ℝ ↦
      definition73RadialFlux p.1 u p.2) := by
    unfold definition73RadialFlux
    fun_prop
  have htest : Measurable (fun p : Velocity d × ℝ ↦
      definition73RadialFlux p.1 u p.2 * F p) := hflux.mul hF
  calc
    _ = ∫⁻ x, ∫⁻ t, definition73RadialFlux x u t * F (x, t)
        ∂definition73RadialTimeMeasure x u epsilon := by
      apply lintegral_congr
      intro x
      have hfx : Measurable (definition73RadialFlux x u) := by
        unfold definition73RadialFlux
        fun_prop
      have hFx : Measurable (fun t : ℝ ↦ F (x, t)) :=
        hF.comp measurable_prodMk_left
      exact lintegral_withDensity_eq_lintegral_mul _ hfx hFx
    _ = ∫⁻ t, ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
        definition73RadialFlux (r - t • u) u t * F (r - t • u, t)
          ∂definition73RadialContactMeasure d epsilon :=
      lintegral_definition73RadialIncomingDisintegration hd he u htest
    _ = ∫⁻ t, ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
        ENNReal.ofReal (-min (⟪u, r⟫_ℝ / epsilon) 0) * F (r - t • u, t)
          ∂definition73RadialContactMeasure d epsilon := by
      apply lintegral_congr
      intro t
      have hsphere : ∀ᵐ r ∂definition73RadialContactMeasure d epsilon,
          r ∈ Metric.sphere (0 : Velocity d) epsilon := by
        rw [ae_iff]
        exact definition73RadialContactMeasure_compl_sphere he
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hsphere] with r hr
      have hnorm : ‖r‖ = epsilon := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hr
      simp only [definition73RadialFlux, sub_add_cancel, hnorm]
    _ = _ := by
      apply lintegral_congr
      intro t
      apply setLIntegral_eq_of_support_subset
      intro r hr
      by_contra hnot
      have hnonneg : 0 ≤ ⟪u, r⟫_ℝ := le_of_not_gt hnot
      have hzero : ENNReal.ofReal (-min (⟪u, r⟫_ℝ / epsilon) 0) = 0 := by
        simp only [min_eq_right (div_nonneg hnonneg he.le), neg_zero, ENNReal.ofReal_zero]
      exact hr (by simp only [hzero, zero_mul])

/-- The same exact flux-weighted disintegration on any measurable real
time window. Open/closed endpoints are preserved literally on both sides. -/
theorem setLIntegral_definition73RadialIncomingDisintegration_withFlux
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (u : Velocity d) {I : Set ℝ} (hI : MeasurableSet I)
    {F : Velocity d × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ t in I, F (x, t) ∂(definition73RadialTimeMeasure x u epsilon).withDensity
        (definition73RadialFlux x u) =
      ∫⁻ t in I, ∫⁻ r, ENNReal.ofReal (-min (⟪u, r⟫_ℝ / epsilon) 0) *
        F (r - t • u, t) ∂definition73RadialContactMeasure d epsilon := by
  classical
  let G : Velocity d × ℝ → ℝ≥0∞ := (Prod.snd ⁻¹' I).indicator F
  have hG : Measurable G := hF.indicator (measurable_snd hI)
  calc
    _ = ∫⁻ x, ∫⁻ t, G (x, t)
        ∂(definition73RadialTimeMeasure x u epsilon).withDensity
          (definition73RadialFlux x u) := by
      apply lintegral_congr
      intro x
      rw [← lintegral_indicator hI]
      rfl
    _ = ∫⁻ t, ∫⁻ r, ENNReal.ofReal (-min (⟪u, r⟫_ℝ / epsilon) 0) *
        G (r - t • u, t) ∂definition73RadialContactMeasure d epsilon :=
      lintegral_definition73RadialIncomingDisintegration_withFlux hd he u hG
    _ = ∫⁻ t, I.indicator (fun t ↦ ∫⁻ r,
        ENNReal.ofReal (-min (⟪u, r⟫_ℝ / epsilon) 0) *
          F (r - t • u, t) ∂definition73RadialContactMeasure d epsilon) t := by
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ I <;>
        simp only [G, Set.indicator_apply, Set.mem_preimage, ht, ↓reduceIte,
          mul_zero, lintegral_zero]
    _ = _ := lintegral_indicator hI _

end

end Boltzmann.Molecule
