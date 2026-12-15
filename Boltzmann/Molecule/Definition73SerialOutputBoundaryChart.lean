module

public import Boltzmann.Molecule.Definition73SlotZeroOutputJoint
public import Boltzmann.Molecule.Definition93OriginalTwoClockResidualMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Native boundary coordinates for the actual serial output joints



Locked arXiv:2408.07818v3, P9.3(2), Case1, printed80, (9.33)--(9.34).
The second bottom-first position of the actual two output joints is
x1 + t1 v1 - t2 yG + (t2-t1)yF. At distinct original signed clocks,
the map from the common output yF to this original boundary position
is a genuine measurable equivalence. Its native-volume Jacobian is
the inverse absolute time-gap power. An arbitrary SAME joint test
retains both the common velocity and the boundary position.

This is an ordinary native coordinate identity after the original
two-contact source substitution, not an every-fixed conditional law,
an ambient restriction to a singular fiber, or a full P9.3 bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SerialOutputBoundaryChart

open MeasureTheory SlotZeroOutputJoint
open scoped ENNReal

noncomputable section

/-- The actual second bottom-first position, with both original clocks. -/
def secondBottomPosition {d : ℕ} (timeF timeG : ℝ)
    (anchor : PhasePoint d) (yG yF : Velocity d) : Position d :=
  anchor.1 - timeF • (yF - anchor.2) - timeG • (yG - yF)

/-- Full first-bottom phase readback from the original two output joints.
The normals and transverse partner velocities do not change this phase. -/
theorem outputJoint_second_bottom_first {d : ℕ} (epsilon timeF timeG : ℝ)
    (anchor : PhasePoint d) (omegaF omegaG : HardSphere.CollisionNormal d)
    (uF uG yF yG : Velocity d) :
    (outputJoint epsilon (outputJoint epsilon anchor timeF omegaF uF yF).2.1.1
      timeG omegaG uG yG).2.1.1 =
      (secondBottomPosition timeF timeG anchor yG yF, yG) := rfl

/-- The original common velocity reconstructed from the original bottom
position and output velocity, without changing either signed clock. -/
def recoverFirstOutput {d : ℕ} (timeF timeG : ℝ)
    (anchor : PhasePoint d) (yG : Velocity d) (xG : Position d) : Velocity d :=
  (timeG - timeF)⁻¹ • (xG + timeG • yG - (anchor.1 + timeF • anchor.2))

/-- Genuine original boundary chart, valid in every natural dimension. -/
def outputBoundaryChart {d : ℕ} (timeF timeG : ℝ) (different : timeF ≠ timeG)
    (anchor : PhasePoint d) (yG : Velocity d) : Velocity d ≃ᵐ Position d where
  toEquiv :=
    { toFun := secondBottomPosition timeF timeG anchor yG
      invFun := recoverFirstOutput timeF timeG anchor yG
      left_inv := by
        intro yF
        have gap : timeG - timeF ≠ 0 := sub_ne_zero.mpr different.symm
        change (timeG - timeF)⁻¹ •
          ((anchor.1 - timeF • (yF - anchor.2) - timeG • (yG - yF)) +
            timeG • yG - (anchor.1 + timeF • anchor.2)) = yF
        rw [show (anchor.1 - timeF • (yF - anchor.2) - timeG • (yG - yF)) +
            timeG • yG - (anchor.1 + timeF • anchor.2) =
              (timeG - timeF) • yF by module]
        exact inv_smul_smul₀ gap yF
      right_inv := by
        intro xG
        have gap : timeG - timeF ≠ 0 := sub_ne_zero.mpr different.symm
        let yF := recoverFirstOutput timeF timeG anchor yG xG
        have recovered : (timeG - timeF) • yF =
            xG + timeG • yG - (anchor.1 + timeF • anchor.2) :=
          smul_inv_smul₀ gap _
        change anchor.1 - timeF • (yF - anchor.2) - timeG • (yG - yF) = xG
        calc
          _ = anchor.1 + timeF • anchor.2 - timeG • yG +
              (timeG - timeF) • yF := by module
          _ = xG := by rw [recovered]; module }
  measurable_toFun := by
    change Measurable (secondBottomPosition timeF timeG anchor yG)
    unfold secondBottomPosition
    fun_prop
  measurable_invFun := by
    change Measurable (recoverFirstOutput timeF timeG anchor yG)
    unfold recoverFirstOutput
    fun_prop

/-- Exact native output-to-boundary volume law with its time-gap factor. -/
theorem map_outputBoundaryChart_volume {d : ℕ} (timeF timeG : ℝ)
    (different : timeF ≠ timeG) (anchor : PhasePoint d) (yG : Velocity d) :
    Measure.map (outputBoundaryChart timeF timeG different anchor yG)
      (volume : Measure (Velocity d)) =
      (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ •
        (volume : Measure (Position d)) := by
  let gap := timeG - timeF
  let offset := anchor.1 + timeF • anchor.2 - timeG • yG
  have gap_ne : gap ≠ 0 := sub_ne_zero.mpr different.symm
  have scaleLaw : Measure.map (fun y : Velocity d => gap • y) volume =
      (ENNReal.ofReal (|gap| ^ d))⁻¹ • (volume : Measure (Velocity d)) := by
    rw [Measure.map_addHaar_smul volume gap_ne, finrank_euclideanSpace_fin,
      abs_inv, abs_pow, ENNReal.ofReal_inv_of_pos (pow_pos (abs_pos.mpr gap_ne) d)]
  have shifted := measurePreserving_add_left (volume : Measure (Position d)) offset
  have factorization :
      (outputBoundaryChart timeF timeG different anchor yG : Velocity d → Position d) =
        (fun x : Position d => offset + x) ∘ (fun y : Velocity d => gap • y) := by
    funext y
    change anchor.1 - timeF • (y - anchor.2) - timeG • (yG - y) =
      (anchor.1 + timeF • anchor.2 - timeG • yG) + (timeG - timeF) • y
    module
  rw [factorization, ← Measure.map_map shifted.measurable (measurable_const_smul gap),
    scaleLaw, Measure.map_smul _ shifted.measurable.aemeasurable, shifted.map_eq]

/-- The SAME possibly infinite test is transported jointly with the actual
boundary position; no measurability or finite-profile premise is needed. -/
theorem lintegral_same_output_boundary_test {d : ℕ} (timeF timeG : ℝ)
    (different : timeF ≠ timeG) (anchor : PhasePoint d) (yG : Velocity d)
    (H : Velocity d → Position d → ℝ≥0∞) :
    (∫⁻ yF : Velocity d, H yF (secondBottomPosition timeF timeG anchor yG yF)) =
      (ENNReal.ofReal (|timeG - timeF| ^ d))⁻¹ *
        ∫⁻ xG : Position d, H (recoverFirstOutput timeF timeG anchor yG xG) xG := by
  let chart := outputBoundaryChart timeF timeG different anchor yG
  have substitution := lintegral_map_equiv
    (μ := (volume : Measure (Velocity d))) (fun x => H (chart.symm x) x) chart
  have original : (∫⁻ yF : Velocity d,
      H yF (secondBottomPosition timeF timeG anchor yG yF)) =
      ∫⁻ x, H (chart.symm x) x ∂Measure.map chart volume := by
    rw [substitution]
    apply lintegral_congr
    intro yF
    rw [chart.symm_apply_apply]
    rfl
  rw [original]
  change (∫⁻ x, H (chart.symm x) x
    ∂Measure.map (outputBoundaryChart timeF timeG different anchor yG) volume) = _
  rw [map_outputBoundaryChart_volume, lintegral_smul_measure]
  rfl

end

end Boltzmann.Molecule.SerialOutputBoundaryChart
