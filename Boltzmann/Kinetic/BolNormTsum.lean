module

public import Boltzmann.Kinetic.BolNorm

/-!
# Countable sums under the `Bol_beta` norm

The `Bol_beta` norm of equation (1.15) is a lattice sum of local suprema of an
extended nonnegative function. Summing class-wise bounds (Section 14.3, the sum
of the per-class estimates (14.28) over the molecules) needs two elementary
facts, proved here for every extended nonnegative function:

* `bolNorm_tsum_le`: the norm of a sum over any index type (in particular a
  countable class set) is at most the sum of the norms;
* `bolNorm_zero`: the zero function has norm zero.

(A constant factor comes out of the norm by the existing
`Boltzmann.Estimates.bolNorm_const_mul`.)

`bolNorm_tsum_le` is a public copy of the private `bol_tsum_le` of
`Boltzmann.Estimates.Section14ActualClassDiameterRate`, without its unused
countability hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Kinetic

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The `Bol_beta` norm of a sum of extended nonnegative functions is at most
the sum of their norms. -/
theorem bolNorm_tsum_le {I : Type*} (beta : ℝ) (f : I → Boltzmann.PhasePoint d → ℝ≥0∞) :
    bolNorm beta (fun phase => ∑' index, f index phase) ≤ ∑' index, bolNorm beta (f index) := by
  calc
    _ ≤ ∑' cell : Fin d → ℤ, ∑' index, bolLocalSup beta (f index) cell := by
      apply ENNReal.tsum_le_tsum
      intro cell
      apply iSup_le
      intro phase
      change maxwellianWeight beta phase.1 * (∑' index, f index phase.1) ≤ _
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro index
      exact le_iSup (fun point : {z : Boltzmann.PhasePoint d //
        ‖z.1 - latticePosition cell‖ ≤ Real.sqrt (d : ℝ)} => bolIntegrand beta (f index) point.1)
        phase
    _ = _ := ENNReal.tsum_comm

/-- The zero function has `Bol_beta` norm zero. -/
theorem bolNorm_zero (beta : ℝ) :
    bolNorm beta (fun _ : Boltzmann.PhasePoint d => (0 : ℝ≥0∞)) = 0 := by
  simp [bolNorm, bolLocalSup, bolIntegrand]

end

end Boltzmann.Kinetic
