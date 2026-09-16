import Boltzmann.Estimates.BolToL1

/-!
# The original Bol seminorm controls exactly the covered-region mass

Locked source: arXiv:2408.07818v3, equation (1.15) and Theorem 1,
printed page 6; Proposition 6.1 and the subsequent Step-3 conversion,
printed pages 61--62; and Appendix A, equations (A.9)--(A.10),
printed pages 188--189. The complete corresponding paragraphs were read.

Every ORIGINAL integer-centered closed Euclidean unit ball still gives
the existing local Gaussian integral bound in every dimension. Summing
those bounds controls the integral over their actual union, without
asserting that the union is all of position space. Measurability of this
countable union gives an exact mass decomposition with its complement.
The full integral is therefore bounded by the SAME original Bol constant
and seminorm PLUS the literal uncovered mass.

All values are ENNReal. The statements need no positivity assumption on
beta, measurability or integrability of the density, or finiteness of the
right-hand side. Nonnegativity is supplied by the density's codomain;
the signed corollary uses the ORIGINAL bolNormReal and absolute value.
The phase carrier and its volume are unchanged, including dimension zero.

There is no auxiliary norm, enlarged ball, refined lattice or representative
change. No smallness, vanishing or bound for the uncovered mass is assumed
or proved. Consequently this is not an all-dimensional closure of the
Step-3 remainder estimate, nor a claim about the actual paper remainder.
-/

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
      volume (closedBall (0 : Boltzmann.Position d) 1) *
        (gaussianMass beta d * bolNorm beta g) := by
  have cellBound : ∀ k : Fin d → ℤ,
      (∫⁻ z in latticeCell d k, g z ∂volume) ≤
        volume (closedBall (0 : Boltzmann.Position d) 1) *
          (gaussianMass beta d * bolLocalSup beta g k) := by
    intro k
    refine (lintegral_latticeCell_le (beta := beta) g k).trans ?_
    rw [Measure.addHaar_closedBall_center]
  calc
    _ ≤ ∑' k : Fin d → ℤ, ∫⁻ z in latticeCell d k, g z ∂volume :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' k : Fin d → ℤ,
        volume (closedBall (0 : Boltzmann.Position d) 1) *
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
      volume (closedBall (0 : Boltzmann.Position d) 1) *
          (gaussianMass beta d * bolNorm beta g) +
        ∫⁻ z in (⋃ k : Fin d → ℤ, latticeCell d k)ᶜ, g z ∂volume := by
  rw [lintegral_eq_latticeCells_add_uncovered g]
  exact add_le_add (lintegral_iUnion_latticeCell_le_bolNorm g) le_rfl

/-- The SAME decomposition bounds the extended absolute integral of any
signed real function, using its original signed Bol seminorm. -/
theorem lintegral_ofReal_abs_le_bolNormReal_add_uncovered {beta : ℝ}
    (f : Boltzmann.PhasePoint d → ℝ) :
    (∫⁻ z : Boltzmann.PhasePoint d, ENNReal.ofReal |f z| ∂volume) ≤
      volume (closedBall (0 : Boltzmann.Position d) 1) *
          (gaussianMass beta d * bolNormReal beta f) +
        ∫⁻ z in (⋃ k : Fin d → ℤ, latticeCell d k)ᶜ,
          ENNReal.ofReal |f z| ∂volume :=
  lintegral_le_bolNorm_add_uncovered (fun z => ENNReal.ofReal |f z|)

end

end Boltzmann.Estimates
