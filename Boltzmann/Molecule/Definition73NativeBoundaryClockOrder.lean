module

public import Boltzmann.Molecule.Definition73SerialOutputBoundaryChart

/-!
# Native boundary phases outside both original clocks



Locked arXiv:2408.07818v3, P9.3(2) Case1, (9.33)--(9.34), printed80.
This nonnegative Tonelli identity places the actual position/velocity
boundary outside the two original signed clocks. Its input is a jointly
measurable complete profile, allowed to be infinite. It introduces no
clock restriction or finiteness premise. The actual native profile must
be supplied by its proved measurability theorem; this lemma alone is not
a singular source disintegration or an every-fixed boundary identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.NativeBoundaryClockOrder

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Native phase volume, with its actual position/velocity order, can be
placed outside the two signed clocks by nonnegative Tonelli. -/
theorem lintegral_clocks_velocity_position_eq_boundary_clocks
    {d : ℕ} {H : (ℝ × ℝ) × PhasePoint d → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ yG : Velocity d, ∫⁻ xG : Position d,
      H ((timeF, timeG), (xG, yG))) =
    ∫⁻ boundary : PhasePoint d, ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ,
      H ((timeF, timeG), boundary) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  have hBoundary (clocks : ℝ × ℝ) : Measurable (fun boundary : PhasePoint d =>
      H (clocks, boundary)) :=
    hH.comp (measurable_const.prodMk measurable_id)
  have hClocks (boundary : PhasePoint d) : Measurable (fun clocks : ℝ × ℝ =>
      H (clocks, boundary)) :=
    hH.comp (measurable_id.prodMk measurable_const)
  have hIntegrated := hH.lintegral_prod_right' (ν := (volume : Measure (PhasePoint d)))
  calc
    _ = ∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, ∫⁻ boundary : PhasePoint d,
        H ((timeF, timeG), boundary) := by
      apply lintegral_congr
      intro timeF
      apply lintegral_congr
      intro timeG
      exact (lintegral_prod_symm _ (hBoundary (timeF, timeG)).aemeasurable).symm
    _ = ∫⁻ clocks : ℝ × ℝ, ∫⁻ boundary : PhasePoint d,
        H (clocks, boundary) :=
      (lintegral_prod _ hIntegrated.aemeasurable).symm
    _ = ∫⁻ boundary : PhasePoint d, ∫⁻ clocks : ℝ × ℝ,
        H (clocks, boundary) := lintegral_lintegral_swap hH.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro boundary
      exact lintegral_prod _ (hClocks boundary).aemeasurable

end

end Boltzmann.Molecule.NativeBoundaryClockOrder
