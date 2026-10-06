module

public import Boltzmann.Molecule.Definition73FluxWeightedDisintegration
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: the genuine reversed-flux surface bound

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and the local radial/time cancellation in equation (7.15), printed page 66.
The actual fixed-radius flux-weighted coarea identity is applied at relative
velocity `-u`. Negating the ordinary real time coordinate then gives the
opposite-sign flux along `r - t • u`. The original radial contact measure,
including its radius scaling and unnormalized sphere area, is unchanged.

The estimate follows because each actual flux-weighted incoming time fiber
at velocity `-u` is either one genuine Dirac mass or zero. That dichotomy is
proved by the existing radial pullback construction; it is not supplied as
a probability, absolute-continuity, or null-set premise. Tests and integrals
may be infinite, and zero relative velocity is included.

This is a local surface-integral estimate with explicit positive dimension
and radius. It does not yet perform the C velocity/position change of
variables, prove a C outgoing marginal theorem, transport a prefix law, or
establish physical grazing or same-component time-tie nullity. No ordinary
time volume is substituted for a singular contact-time fiber.
-/

namespace Boltzmann.Molecule

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- The actual opposite-sign contact flux integrated over all real times
and the exact radius-epsilon surface is bounded by ordinary spatial volume.
The bound uses the actual incoming zero/Dirac fibers at relative velocity
`-u`, rather than an assumed nonsingularity or normalization property. -/
theorem lintegral_definition73ReversedFluxSurface_le
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (u : Velocity d) {G : Velocity d → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ t : ℝ, ∫⁻ r, ENNReal.ofReal (-min (-⟪u, r⟫_ℝ / epsilon) 0) *
        G (r - t • u) ∂definition73RadialContactMeasure d epsilon) ≤
      ∫⁻ x, G x ∂(volume : Measure (Velocity d)) := by
  have htime : ∀ x : Velocity d,
      (∫⁻ _t : ℝ, G x ∂(definition73RadialTimeMeasure x (-u) epsilon).withDensity
        (definition73RadialFlux x (-u))) ≤ G x := by
    intro x
    by_cases hcontact : ∃ t ∈ definition73IncomingTimes x (-u),
        ‖x + t • (-u)‖ = epsilon
    · obtain ⟨t, ht, hc⟩ := hcontact
      exact le_of_eq (by
        rw [definition73RadialTimeMeasure_withFlux ht hc, lintegral_dirac])
    · rw [definition73RadialTimeMeasure_eq_zero x (-u) epsilon hcontact,
        withDensity_zero_left, lintegral_zero_measure]
      exact bot_le
  have hcoarea := lintegral_definition73RadialIncomingDisintegration_withFlux
    hd he (-u) (F := fun p : Velocity d × ℝ ↦ G p.1)
    (hG.comp measurable_fst)
  calc
    (∫⁻ t : ℝ, ∫⁻ r, ENNReal.ofReal (-min (-⟪u, r⟫_ℝ / epsilon) 0) *
        G (r - t • u) ∂definition73RadialContactMeasure d epsilon) =
        ∫⁻ t : ℝ, ∫⁻ r, ENNReal.ofReal (-min (-⟪u, r⟫_ℝ / epsilon) 0) *
          G (r + t • u) ∂definition73RadialContactMeasure d epsilon := by
      simpa only [neg_smul, sub_eq_add_neg] using
        (lintegral_neg_eq_self (μ := (volume : Measure ℝ))
          (fun t : ℝ ↦ ∫⁻ r,
            ENNReal.ofReal (-min (-⟪u, r⟫_ℝ / epsilon) 0) * G (r + t • u)
              ∂definition73RadialContactMeasure d epsilon))
    _ = ∫⁻ x, ∫⁻ _t : ℝ, G x
        ∂(definition73RadialTimeMeasure x (-u) epsilon).withDensity
          (definition73RadialFlux x (-u)) := by
      simpa only [inner_neg_left, smul_neg, sub_neg_eq_add] using hcoarea.symm
    _ ≤ ∫⁻ x, G x ∂(volume : Measure (Velocity d)) := lintegral_mono htime

end

end Boltzmann.Molecule
