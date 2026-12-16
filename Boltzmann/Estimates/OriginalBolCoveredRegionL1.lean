module

public import Boltzmann.Estimates.BolToL1

/-!
# Corrected Bol-norm control of the lattice-covered region

The author-corrected cells use Euclidean radius `sqrt(d)`. The existing
covered/uncovered decomposition is retained as a general measure identity,
with the radius-sqrt(d) ball volume in its quantitative coefficient.
The separate all-dimensional coverage theorem shows that the uncovered
region is empty for the corrected norm.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open MeasureTheory Metric Boltzmann.Kinetic
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-- The union of the ORIGINAL closed lattice cells is measurable even
when those cells do not cover the full phase space. -/
theorem measurableSet_iUnion_latticeCell :
    MeasurableSet (⋃ k : Fin d → ℤ, latticeCell d k) := by
  apply MeasurableSet.iUnion
  intro k
  rw [latticeCell_eq_prod]
  exact measurableSet_closedBall.prod MeasurableSet.univ

/-- The original Bol seminorm bounds the mass on the actual covered
region in every dimension, with exactly the original ball/Gaussian factor. -/
theorem lintegral_iUnion_latticeCell_le_bolNorm {beta : ℝ}
    (g : Boltzmann.PhasePoint d → ℝ≥0∞) :
    (∫⁻ z in ⋃ k : Fin d → ℤ, latticeCell d k, g z ∂volume) ≤
      volume (closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
        (gaussianMass beta d * bolNorm beta g) := by
  have cellBound : ∀ k : Fin d → ℤ,
      (∫⁻ z in latticeCell d k, g z ∂volume) ≤
        volume (closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass beta d * bolLocalSup beta g k) := by
    intro k
    refine (lintegral_latticeCell_le (beta := beta) g k).trans ?_
    rw [Measure.addHaar_closedBall_center]
  calc
    _ ≤ ∑' k : Fin d → ℤ, ∫⁻ z in latticeCell d k, g z ∂volume :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k : Fin d → ℤ,
        volume (closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass beta d * bolLocalSup beta g k) :=
      ENNReal.tsum_le_tsum cellBound
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, bolNorm]

/-- The full mass splits into the actual lattice-covered mass and the
literal uncovered mass, including infinite values. -/
theorem lintegral_eq_latticeCells_add_uncovered
    (g : Boltzmann.PhasePoint d → ℝ≥0∞) :
    (∫⁻ z : Boltzmann.PhasePoint d, g z ∂volume) =
      (∫⁻ z in ⋃ k : Fin d → ℤ, latticeCell d k, g z ∂volume) +
        ∫⁻ z in (⋃ k : Fin d → ℤ, latticeCell d k)ᶜ, g z ∂volume :=
  (lintegral_add_compl g measurableSet_iUnion_latticeCell).symm

/-- The exact all-dimensional bound retains the uncovered mass; it does
not assert the cover-dependent conclusion with that term removed. -/
theorem lintegral_le_bolNorm_add_uncovered {beta : ℝ}
    (g : Boltzmann.PhasePoint d → ℝ≥0∞) :
    (∫⁻ z : Boltzmann.PhasePoint d, g z ∂volume) ≤
      volume (closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass beta d * bolNorm beta g) +
        ∫⁻ z in (⋃ k : Fin d → ℤ, latticeCell d k)ᶜ, g z ∂volume := by
  rw [lintegral_eq_latticeCells_add_uncovered g]
  exact add_le_add (lintegral_iUnion_latticeCell_le_bolNorm g) le_rfl

/-- The SAME decomposition bounds the extended absolute integral of any
signed real function, using its original signed Bol seminorm. -/
theorem lintegral_ofReal_abs_le_bolNormReal_add_uncovered {beta : ℝ}
    (f : Boltzmann.PhasePoint d → ℝ) :
    (∫⁻ z : Boltzmann.PhasePoint d, ENNReal.ofReal |f z| ∂volume) ≤
      volume (closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass beta d * bolNormReal beta f) +
        ∫⁻ z in (⋃ k : Fin d → ℤ, latticeCell d k)ᶜ,
          ENNReal.ofReal |f z| ∂volume :=
  lintegral_le_bolNorm_add_uncovered (fun z => ENNReal.ofReal |f z|)

end

end Boltzmann.Estimates
