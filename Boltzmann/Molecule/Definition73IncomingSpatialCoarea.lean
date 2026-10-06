module

public import Boltzmann.Molecule.Definition73RadialContactMeasure

/-!
# Definition 7.3: fixed-time incoming spatial coarea

Locked source: arXiv:2408.07818v3, Definition 7.3(2), equations (7.3)--(7.4),
printed page 64, and Proposition 7.5's local contact calculation, printed
pages 66--67. For fixed relative velocity and real time, translate the
incoming relative position to the actual separation vector. Translation
preserves ordinary spatial volume and turns the strict incoming condition
into the literal incoming half-space of separation vectors.

Applying the existing radial-contact coarea identity to this
translated, half-space-restricted test gives an integral over positive
radii and the corresponding actual radial contact measures. The latter
already contain the exact radius^(d-1) and unnormalized sphere measure;
there is no additional factor, time measure, or inverse time Jacobian.

The dimension hypothesis is exactly the positive-dimension hypothesis of
the existing polar identity. Relative velocity may be zero, in which case
both strict incoming domains are empty. This is a radius-integrated
identity at one fixed time, not a fixed-radius disintegration, not a
chronological time-domain replacement, and not the global Delta measure
or the complete Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Translating incoming position by the actual fixed-time free flight
preserves spatial volume and gives precisely the incoming half-space.
No nonzero-velocity or positive-time premise is needed. -/
theorem lintegral_definition73IncomingSpatialTranslation {d : ℕ}
    (u : Velocity d) (t : ℝ) {F : Velocity d → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ x in {x : Velocity d | ⟪u, x + t • u⟫_ℝ < 0}, F x =
      ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0}, F (r - t • u) := by
  have hincoming : MeasurableSet {r : Velocity d | ⟪u, r⟫_ℝ < 0} :=
    (isOpen_lt
      (by fun_prop : Continuous (fun r : Velocity d ↦ ⟪u, r⟫_ℝ))
      continuous_const).measurableSet
  have htranslated : Measurable (fun r : Velocity d ↦ F (r - t • u)) :=
    hF.comp (by fun_prop)
  have h := (measurePreserving_add_right (volume : Measure (Velocity d)) (t • u)).setLIntegral_comp_preimage
    hincoming htranslated
  simpa only [Set.preimage_ofPred_eq, add_sub_cancel_right] using h

/-- Exact spatial incoming coarea at fixed real time. Every radius is
integrated against ordinary positive-radius volume, and every separation
vector against the existing radial contact measure. -/
theorem lintegral_definition73IncomingSpatialCoarea {d : ℕ}
    (hd : 0 < d) (u : Velocity d) (t : ℝ)
    {F : Velocity d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in {x : Velocity d | ⟪u, x + t • u⟫_ℝ < 0}, F x =
      ∫⁻ rho : Ioi (0 : ℝ),
        ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
          F (r - t • u) ∂definition73RadialContactMeasure d rho.1
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) := by
  rw [lintegral_definition73IncomingSpatialTranslation u t hF]
  let incoming : Set (Velocity d) := {r | ⟪u, r⟫_ℝ < 0}
  let translated : Velocity d → ℝ≥0∞ := fun r ↦ F (r - t • u)
  have hincoming : MeasurableSet incoming :=
    (isOpen_lt
      (by fun_prop : Continuous (fun r : Velocity d ↦ ⟪u, r⟫_ℝ))
      continuous_const).measurableSet
  have htranslated : Measurable translated := hF.comp (by fun_prop)
  have htest : Measurable (incoming.indicator translated) :=
    htranslated.indicator hincoming
  change (∫⁻ r in incoming, translated r) =
    ∫⁻ rho : Ioi (0 : ℝ),
      ∫⁻ r in incoming, translated r ∂definition73RadialContactMeasure d rho.1
      ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ))
  calc
    _ = ∫⁻ r, incoming.indicator translated r :=
      (lintegral_indicator hincoming translated).symm
    _ = ∫⁻ rho : Ioi (0 : ℝ),
        ∫⁻ r, incoming.indicator translated r
          ∂definition73RadialContactMeasure d rho.1
        ∂(volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)) :=
      lintegral_eq_lintegral_radialContact hd htest
    _ = _ := by
      apply lintegral_congr
      intro rho
      exact lintegral_indicator hincoming translated

end

end Boltzmann.Molecule
