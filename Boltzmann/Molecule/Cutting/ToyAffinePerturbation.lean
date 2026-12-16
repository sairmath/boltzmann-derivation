module

public import Boltzmann.Molecule.Cutting.ToyAffineCrossing

/-!
# Quantitative control of the original affine pair crossings

The quadratic perturbation keeps each original label and velocity. The
first result bounds its actual pair time shift using the two individual
velocity bounds. The second computes the position of any original third
label relative to the first label at that same perturbed crossing time.

These are scalar affine facts. Neither rank preservation nor a physical
collision or trajectory is an assumption or conclusion here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- The actual crossing time of the same original pair moves by at most
twice the absolute perturbation size times their common velocity bound. -/
theorem toyAffineCrossingTime_quadratic_shift_abs_le {N : ℕ} (X V : Fin N → ℝ)
    (first second : Fin N) (hvelocity : V first ≠ V second) (eta B : ℝ)
    (hfirst : |V first| ≤ B) (hsecond : |V second| ≤ B) :
    |toyAffineCrossingTime (fun label => X label + eta * V label ^ 2)
        V first second - toyAffineCrossingTime X V first second| ≤
      2 * |eta| * B := by
  rw [toyAffineCrossingTime_quadratic_shift X V first second hvelocity eta]
  have hdiff :
      toyAffineCrossingTime X V first second - eta * (V first + V second) -
        toyAffineCrossingTime X V first second = -(eta * (V first + V second)) := by
    ring
  rw [hdiff, abs_neg, abs_mul]
  calc
    |eta| * |V first + V second| ≤ |eta| * (|V first| + |V second|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ |eta| * (B + B) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (abs_nonneg _)
    _ = 2 * |eta| * B := by ring

/-- At the perturbed crossing of the specified original pair, the gap to
any original third label is affine in the perturbation parameter. This
also holds when the third label equals one of the original pair. -/
theorem toyAffineCrossingTime_quadratic_third_difference {N : ℕ}
    (X V : Fin N → ℝ) (first second : Fin N) (hvelocity : V first ≠ V second)
    (eta : ℝ) (third : Fin N) :
    (X third + eta * V third ^ 2 +
        toyAffineCrossingTime (fun label => X label + eta * V label ^ 2)
          V first second * V third) -
      (X first + eta * V first ^ 2 +
        toyAffineCrossingTime (fun label => X label + eta * V label ^ 2)
          V first second * V first) =
      (X third + toyAffineCrossingTime X V first second * V third) -
        (X first + toyAffineCrossingTime X V first second * V first) +
          eta * (V third - V first) * (V third - V second) := by
  rw [toyAffineCrossingTime_quadratic_shift X V first second hvelocity eta]
  ring

end
end Boltzmann.Molecule
