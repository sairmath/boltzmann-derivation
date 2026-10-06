module

public import Boltzmann.Molecule.Definition73RadialSpatialTimeInversion
public import Boltzmann.Molecule.Definition73RadialTimeDilation
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Definition 7.3: exact dilation of the joint spatial/radial-time integral

Locked source: arXiv:2408.07818v3, equations (7.3)--(7.4), printed page 64,
and Proposition 7.5's radial/time calculation, printed page 66.
Spatial Lebesgue dilation has determinant a^d. The actual radial-time
fiber is pushed forward by the same time dilation with coefficient one.
Their combination therefore has exactly a^d, not a^(d+1).

These identities retain all dimensions, velocities and real radii, with
positive dilation and measurable nonnegative tests. They supply one side
of a future fixed-radius extraction; no aggregate identity is interpreted
as pointwise in radius and no global Delta measure is constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Exact spatial-volume dilation in the direction needed for the radial
fiber integral. The coefficient is the determinant, not its reciprocal. -/
theorem lintegral_definition73SpatialVolume_dilation {d : ℕ} {a : ℝ}
    (ha : 0 < a) {Q : Velocity d → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ x, Q x = ENNReal.ofReal (a ^ d) * ∫⁻ x, Q (a • x) := by
  have hvolume : (volume : Measure (Velocity d)) =
      ENNReal.ofReal (a ^ d) •
        (volume : Measure (Velocity d)).map (fun x ↦ a • x) := by
    rw [Measure.map_addHaar_smul volume ha.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos ha d)), smul_smul,
      ← ENNReal.ofReal_mul (pow_nonneg ha.le d),
      mul_inv_cancel₀ (pow_ne_zero d ha.ne'), ENNReal.ofReal_one, one_smul]
  calc
    _ = ∫⁻ x, Q x ∂(ENNReal.ofReal (a ^ d) •
        (volume : Measure (Velocity d)).map (fun x ↦ a • x)) := by
      rw [← hvolume]
    _ = _ := by
      rw [lintegral_smul_measure, lintegral_map hQ (by fun_prop)]
      rfl

/-- Joint spatial and actual radial-time dilation has the exact a^d
coefficient, including zero-contact branches and infinite test integrals. -/
theorem lintegral_definition73RadialTimeMeasure_position_dilation {d : ℕ} {a : ℝ}
    (ha : 0 < a) (u : Velocity d) (epsilon : ℝ)
    {F : Velocity d × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ∫⁻ t, F (x, t) ∂definition73RadialTimeMeasure x u (a * epsilon) =
      ENNReal.ofReal (a ^ d) *
        ∫⁻ x, ∫⁻ t, F (a • x, a * t) ∂definition73RadialTimeMeasure x u epsilon := by
  have hG : Measurable (fun p : ℝ × (Velocity d × ℝ) ↦ F p.2) :=
    hF.comp measurable_snd
  have hall : Measurable (fun p : ℝ × Velocity d ↦
      ∫⁻ t, F (p.2, t) ∂definition73RadialTimeMeasure p.2 u p.1) :=
    measurable_lintegral_definition73RadialTimeMeasure_radius_position
      (G := fun p : ℝ × (Velocity d × ℝ) ↦ F p.2) u hG
  have hparameters : Measurable (fun x : Velocity d ↦ (a * epsilon, x)) := by
    fun_prop
  have hmeas : Measurable (fun x : Velocity d ↦
      ∫⁻ t, F (x, t) ∂definition73RadialTimeMeasure x u (a * epsilon)) :=
    Measurable.comp
      (g := fun p : ℝ × Velocity d ↦
        ∫⁻ t, F (p.2, t) ∂definition73RadialTimeMeasure p.2 u p.1)
      (f := fun x : Velocity d ↦ (a * epsilon, x)) hall hparameters
  calc
    _ = ENNReal.ofReal (a ^ d) *
        ∫⁻ x, ∫⁻ t, F (a • x, t)
          ∂definition73RadialTimeMeasure (a • x) u (a * epsilon) :=
      lintegral_definition73SpatialVolume_dilation
        (Q := fun x ↦ ∫⁻ t, F (x, t)
          ∂definition73RadialTimeMeasure x u (a * epsilon)) ha hmeas
    _ = _ := by
      apply congrArg (fun z : ℝ≥0∞ ↦ ENNReal.ofReal (a ^ d) * z)
      apply lintegral_congr
      intro x
      have hx : Measurable (fun t : ℝ ↦ F (a • x, t)) :=
        hF.comp measurable_prodMk_left
      exact lintegral_definition73RadialTimeMeasure_dilation
        (Q := fun t ↦ F (a • x, t)) ha x u epsilon hx

end

end Boltzmann.Molecule
