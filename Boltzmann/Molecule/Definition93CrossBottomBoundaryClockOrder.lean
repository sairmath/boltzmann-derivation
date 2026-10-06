module

public import Boltzmann.Molecule.Definition73NativeBoundaryClockOrder

/-!
# Native boundary-pair order for the cross-bottom source


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.39)--(9.40). Four ordinary nonnegative Tonelli swaps put the first
position next to its velocity and put both complete native boundary
phases before the two signed clocks. The actual position/velocity
product measures are regrouped with coefficient one.

Only joint measurability of the complete profile is required. All
integrals may be infinite; there is no dimension restriction, clock
diagonal deletion, integrability, source or conditional-law premise.
An actual source consumer derives this measurability from its full test.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.CrossBottomBoundaryClockOrder

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Regroup the exact cross-bottom source order as the native ordered
boundary pair followed by both unchanged real clocks. -/
theorem lintegral_velocity_clocks_boundary_position_eq_pair_clocks
    {d : ℕ} {H : (PhasePoint d × PhasePoint d) × (ℝ × ℝ) → ℝ≥0∞}
    (hH : Measurable H) :
    (∫⁻ v1 : Velocity d, ∫⁻ timeF : ℝ, ∫⁻ z7 : PhasePoint d,
      ∫⁻ timeG : ℝ, ∫⁻ x1 : Position d,
        H (((x1, v1), z7), (timeF, timeG))) =
      ∫⁻ pair : PhasePoint d × PhasePoint d,
        (∫⁻ timeF : ℝ, ∫⁻ timeG : ℝ, H (pair, (timeF, timeG)))
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  let K : (PhasePoint d × PhasePoint d) × ℝ → ℝ≥0∞ := fun p =>
    ∫⁻ timeG : ℝ, H (p.1, (p.2, timeG))
  have hClockInput : Measurable
      (fun p : ((PhasePoint d × PhasePoint d) × ℝ) × ℝ =>
        (p.1.1, (p.1.2, p.2))) := by fun_prop
  have clockComposed := hH.comp hClockInput
  have clockIntegrated := clockComposed.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have hK : Measurable K := clockIntegrated
  let L : PhasePoint d × ℝ → ℝ≥0∞ := fun p =>
    ∫⁻ z7 : PhasePoint d, K ((p.1, z7), p.2)
  have hBoundaryInput : Measurable
      (fun p : (PhasePoint d × ℝ) × PhasePoint d => ((p.1.1, p.2), p.1.2)) := by
    fun_prop
  have boundaryComposed := hK.comp hBoundaryInput
  have boundaryIntegrated := boundaryComposed.lintegral_prod_right'
    (ν := (volume : Measure (PhasePoint d)))
  have hL : Measurable L := boundaryIntegrated
  have hFirstPhase := hL.lintegral_prod_right' (ν := (volume : Measure ℝ))
  have hPair := hK.lintegral_prod_right' (ν := (volume : Measure ℝ))
  calc
    _ = ∫⁻ v1 : Velocity d, ∫⁻ timeF : ℝ, ∫⁻ z7 : PhasePoint d,
        ∫⁻ x1 : Position d, K (((x1, v1), z7), timeF) := by
      apply lintegral_congr
      intro v1
      apply lintegral_congr
      intro timeF
      apply lintegral_congr
      intro z7
      have coordinates : Measurable (fun p : ℝ × Position d =>
          (((p.2, v1), z7), (timeF, p.1))) := by fun_prop
      have sectionMeasurable := hH.comp coordinates
      exact lintegral_lintegral_swap sectionMeasurable.aemeasurable
    _ = ∫⁻ v1 : Velocity d, ∫⁻ timeF : ℝ,
        ∫⁻ x1 : Position d, L ((x1, v1), timeF) := by
      apply lintegral_congr
      intro v1
      apply lintegral_congr
      intro timeF
      have coordinates : Measurable (fun p : PhasePoint d × Position d =>
          (((p.2, v1), p.1), timeF)) := by fun_prop
      have sectionMeasurable := hK.comp coordinates
      exact lintegral_lintegral_swap sectionMeasurable.aemeasurable
    _ = ∫⁻ v1 : Velocity d, ∫⁻ x1 : Position d,
        ∫⁻ timeF : ℝ, L ((x1, v1), timeF) := by
      apply lintegral_congr
      intro v1
      have coordinates : Measurable (fun p : ℝ × Position d =>
          ((p.2, v1), p.1)) := by fun_prop
      have sectionMeasurable := hL.comp coordinates
      exact lintegral_lintegral_swap sectionMeasurable.aemeasurable
    _ = ∫⁻ z1 : PhasePoint d, ∫⁻ timeF : ℝ, L (z1, timeF) :=
      (lintegral_prod_symm _ hFirstPhase.aemeasurable).symm
    _ = ∫⁻ z1 : PhasePoint d, ∫⁻ z7 : PhasePoint d,
        ∫⁻ timeF : ℝ, K ((z1, z7), timeF) := by
      apply lintegral_congr
      intro z1
      have coordinates : Measurable (fun p : ℝ × PhasePoint d =>
          ((z1, p.2), p.1)) := by fun_prop
      have sectionMeasurable := hK.comp coordinates
      exact lintegral_lintegral_swap sectionMeasurable.aemeasurable
    _ = _ := (lintegral_prod _ hPair.aemeasurable).symm

end

end Boltzmann.Molecule.CrossBottomBoundaryClockOrder
