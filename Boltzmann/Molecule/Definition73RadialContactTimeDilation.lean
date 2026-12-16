module

public import Boltzmann.Molecule.Definition73RadialContactKernel
public import Boltzmann.Molecule.Definition73RadialContactDilation

/-!
# Definition 7.3: exact incoming surface-contact/time dilation

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and the radial/time calculation in Proposition 7.5, printed page 66.

Positive dilation preserves the actual strict incoming half-space. Its
surface-contact factor is exactly a^(d-1), and the independently dilated
ordinary real-time volume contributes a. For positive dimension their
product is a^d. The original position reader becomes a • (r - t • u).

The radius remains the existing totalized real parameter; it need not be
positive for this algebraic dilation law. Relative velocity may be zero,
and measurable nonnegative observables may have infinite integrals. The
proof uses the actual radial-contact kernel's s-finiteness and the actual
real-time Haar dilation; no sphere normalization or finite observable is
assumed. This identity does not extract a fixed-radius disintegration from
an aggregate or construct the global associated Delta distribution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem lintegral_realTimeVolume_dilation {a : ℝ} (ha : 0 < a)
    {Q : ℝ → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ t, Q t = ENNReal.ofReal a * ∫⁻ t, Q (a * t) := by
  have hvolume : ENNReal.ofReal a •
      (volume : Measure ℝ).map (fun t ↦ a * t) = volume := by
    simpa only [abs_of_pos ha] using Real.smul_map_volume_mul_left ha.ne'
  calc
    _ = ∫⁻ t, Q t ∂(ENNReal.ofReal a •
        (volume : Measure ℝ).map (fun t ↦ a * t)) := by rw [hvolume]
    _ = _ := by
      rw [lintegral_smul_measure, lintegral_map hQ (by fun_prop)]
      rfl

/-- Positive surface-contact dilation preserves the literal incoming
half-space and retains precisely the existing codimension-one factor. -/
theorem setLIntegral_definition73RadialContactMeasure_incoming_dilation
    {d : ℕ} {a : ℝ} (ha : 0 < a) (u : Velocity d) (epsilon : ℝ)
    {Q : Velocity d → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0}, Q r
        ∂definition73RadialContactMeasure d (a * epsilon) =
      ENNReal.ofReal (a ^ (d - 1)) *
        ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0}, Q (a • r)
          ∂definition73RadialContactMeasure d epsilon := by
  let incoming : Set (Velocity d) := {r | ⟪u, r⟫_ℝ < 0}
  have hincoming : MeasurableSet incoming :=
    (isOpen_lt
      (by fun_prop : Continuous (fun r : Velocity d ↦ ⟪u, r⟫_ℝ))
      continuous_const).measurableSet
  have hscale : Measurable (fun r : Velocity d ↦ a • r) := by fun_prop
  have hpreimage : (fun r : Velocity d ↦ a • r) ⁻¹' incoming = incoming := by
    ext r
    change ⟪u, a • r⟫_ℝ < 0 ↔ ⟪u, r⟫_ℝ < 0
    rw [inner_smul_right]
    simpa only [mul_zero] using
      (mul_lt_mul_iff_of_pos_left ha : a * ⟪u, r⟫_ℝ < a * 0 ↔ ⟪u, r⟫_ℝ < 0)
  change (∫⁻ r in incoming, Q r ∂definition73RadialContactMeasure d (a * epsilon)) =
    ENNReal.ofReal (a ^ (d - 1)) *
      ∫⁻ r in incoming, Q (a • r) ∂definition73RadialContactMeasure d epsilon
  rw [definition73RadialContactMeasure_dilate d epsilon ha, Measure.restrict_smul,
    lintegral_smul_measure, setLIntegral_map hincoming hQ hscale, hpreimage]
  rfl

/-- The actual incoming surface-contact integral with ordinary real time
has exactly the a^d dilation coefficient. Both position and time readers
are scaled, with arbitrary real radius, zero velocity, and infinite
nonnegative test integrals all retained. -/
theorem lintegral_definition73RadialContactMeasure_incoming_time_dilation
    {d : ℕ} (hd : 0 < d) {a : ℝ} (ha : 0 < a)
    (u : Velocity d) (epsilon : ℝ)
    {F : Velocity d × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0}, F (r - t • u, t)
        ∂definition73RadialContactMeasure d (a * epsilon) =
      ENNReal.ofReal (a ^ d) *
        ∫⁻ t, ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
          F (a • (r - t • u), a * t) ∂definition73RadialContactMeasure d epsilon := by
  letI : IsSFiniteKernel (definition73RadialContactKernel d) :=
    isSFiniteKernel_definition73RadialContactKernel d
  letI : SFinite (definition73RadialContactMeasure d (a * epsilon)) := by
    rw [← definition73RadialContactKernel_apply]
    infer_instance
  have htest : Measurable (fun p : ℝ × Velocity d ↦ F (p.2 - p.1 • u, p.1)) :=
    hF.comp (by fun_prop)
  have htime : Measurable (fun t : ℝ ↦
      ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0}, F (r - t • u, t)
        ∂definition73RadialContactMeasure d (a * epsilon)) :=
    Measurable.lintegral_prod_right'
      (ν := (definition73RadialContactMeasure d (a * epsilon)).restrict
        {r : Velocity d | ⟪u, r⟫_ℝ < 0})
      (f := fun p : ℝ × Velocity d ↦ F (p.2 - p.1 • u, p.1)) htest
  have hcoefficient : ENNReal.ofReal a * ENNReal.ofReal (a ^ (d - 1)) =
      ENNReal.ofReal (a ^ d) := by
    rw [← ENNReal.ofReal_mul ha.le, ← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hd)]
  calc
    _ = ENNReal.ofReal a *
        ∫⁻ t, ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
          F (r - (a * t) • u, a * t) ∂definition73RadialContactMeasure d (a * epsilon) :=
      lintegral_realTimeVolume_dilation ha htime
    _ = ENNReal.ofReal a *
        ∫⁻ t, ENNReal.ofReal (a ^ (d - 1)) *
          ∫⁻ r in {r : Velocity d | ⟪u, r⟫_ℝ < 0},
            F (a • (r - t • u), a * t) ∂definition73RadialContactMeasure d epsilon := by
      congr 1
      apply lintegral_congr
      intro t
      have hslice : Measurable (fun r : Velocity d ↦ F (r - (a * t) • u, a * t)) :=
        hF.comp (by fun_prop)
      simpa only [smul_sub, mul_smul] using
        setLIntegral_definition73RadialContactMeasure_incoming_dilation ha u epsilon hslice
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hcoefficient]

end

end Boltzmann.Molecule
