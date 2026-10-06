module

public import Boltzmann.Estimates.LatticeBallsCoverDimension

/-! # Section 14: the original finite Bol norm controls every input by a Gaussian -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates
open Classical MeasureTheory Kinetic
open scoped ENNReal
noncomputable section

/-- The author's corrected radius-sqrt(d) Bol norm gives a pointwise
Gaussian envelope in every dimension, retaining its actual finite norm. -/
theorem section14_input_abs_gaussian {d : ℕ} (beta : ℝ) (input : PhasePoint d → ℝ)
    (finite : bolNormReal beta input ≠ ⊤) (phase : PhasePoint d) :
    |input phase| ≤ (bolNormReal beta input).toReal * Real.exp (-beta * ‖phase.2‖ ^ 2) := by
  obtain ⟨cell, inside⟩ := latticeBallsCover_all_dimensions d phase.1
  have localBound := le_gaussian_mul_bolLocalSup (beta := beta) (fun point => ENNReal.ofReal |input point|) cell inside
  have fullBound : ENNReal.ofReal |input phase| ≤
      ENNReal.ofReal (Real.exp (-beta * ‖phase.2‖ ^ 2)) * bolNormReal beta input :=
    localBound.trans (mul_le_mul' le_rfl (ENNReal.le_tsum cell))
  have converted := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite) fullBound
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm] using converted

end
end Boltzmann.Estimates
