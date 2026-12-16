module

public import Boltzmann.Estimates.Proposition72RealTruncationWeightedSum

/-!
# Original real truncation counts applied to associated-integral norms

The class carrier is the original real-scale truncation predicate with its
literal root-label set H. Each summand is the L1 norm of the unsigned
Definition-3.23 integral in one coherent realization family. Its previously
proved representative independence is reused, and arbitrary complete finite
enumerations give the same sum.

The proved Proposition-7.2 multiplicities discharge the counting side of
the integral sum. A coherent physical integral family and its per-class
geometric bounds are still explicit inputs: this is not Proposition 6.3,
its physical realization, or the equation-(3.20) error identity.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
open scoped ENNReal
noncomputable section

variable {scales : RealScaleSequence} {Gamma : ℕ}
variable {ell : PositiveCumulantLayerIndex scales.layers} {H : Finset ℕ}
variable {tau : PositiveLayerWidth} {fA : ApproximateOneParticleDensity scales.dimension}

/-- The actual unsigned associated-integral norm, on the literal roots H. -/
def realScaleTruncationClassL1
    (fiber : RealScaleTruncationFRootFiber scales Gamma ell H)
    (integral : MoleculeClassIntegralRealization scales.dimension scales.epsilon tau fA fiber.1) :
    ℝ≥0∞ :=
  labelConfigurationL1Norm (fun z : LabelConfiguration scales.dimension H =>
    integral.absolute (castLabelConfiguration fiber.2.symm z))

/-- The full class contribution, evaluated with any complete enumeration
of the same original real-scale, literal-root fiber. -/
def realScaleTruncationEnumeratedL1Sum
    (integrals : ∀ fiber : RealScaleTruncationFRootFiber scales Gamma ell H,
      MoleculeClassIntegralRealization scales.dimension scales.epsilon tau fA fiber.1)
    (enumeration : FiniteEnumeration (RealScaleTruncationFRootFiber scales Gamma ell H)) :
    ℝ≥0∞ :=
  ∑ index : Fin enumeration.card,
    realScaleTruncationClassL1 (enumeration.equiv index) (integrals (enumeration.equiv index))

/-- Every complete enumeration computes the same intrinsic class sum.
An enumeration exists by proposition72TruncationRootEnumeration. -/
theorem realScaleTruncationEnumeratedL1Sum_eq_tsum
    (integrals : ∀ fiber : RealScaleTruncationFRootFiber scales Gamma ell H,
      MoleculeClassIntegralRealization scales.dimension scales.epsilon tau fA fiber.1)
    (enumeration : FiniteEnumeration (RealScaleTruncationFRootFiber scales Gamma ell H)) :
    realScaleTruncationEnumeratedL1Sum integrals enumeration =
      ∑' fiber, realScaleTruncationClassL1 fiber (integrals fiber) := by
  exact (tsum_fintype (fun index : Fin enumeration.card =>
    realScaleTruncationClassL1 (enumeration.equiv index)
      (integrals (enumeration.equiv index)))).symm.trans
    (enumeration.equiv.tsum_eq (fun fiber => realScaleTruncationClassL1 fiber (integrals fiber)))

/-- The actual associated-integral class sum has the already proved
original real-scale multiplicities. Only the analytic per-class estimate
remains a premise; counting and enumeration are supplied by the proof. -/
theorem proposition72RealTruncation_integral_sum_le
    (dimension : 1 ≤ scales.dimension)
    (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (rootExponent : ℕ)
    (labels : (H.card : ℝ) ≤ |Real.log scales.epsilon| ^ rootExponent)
    (integrals : ∀ fiber : RealScaleTruncationFRootFiber scales Gamma ell H,
      MoleculeClassIntegralRealization scales.dimension scales.epsilon tau fA fiber.1)
    (bound : ℕ → ℕ → ℝ≥0∞)
    (perClass : ∀ (m rho : ℕ)
      (fiber : RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H m rho),
      realScaleTruncationClassL1 fiber.1 (integrals fiber.1) ≤ bound m rho) :
    realScaleTruncationEnumeratedL1Sum integrals
        (proposition72TruncationRootEnumeration scales Gamma ell H dimension small) ≤
      ∑ m : Fin (scales.proposition72LineCap + 1),
        ∑ rho : Fin (scales.proposition72RhoCap + 1),
          ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ m.1 *
            |Real.log scales.epsilon| ^ (scales.proposition72CountingExponent rootExponent * rho.1)) *
              bound m.1 rho.1 := by
  exact (realScaleTruncationEnumeratedL1Sum_eq_tsum integrals _).trans_le
    (proposition72RealTruncation_weighted_sum_le scales dimension Gamma small ell H
      rootExponent labels (fun fiber => realScaleTruncationClassL1 fiber (integrals fiber))
      bound perClass)

end
end Boltzmann.Molecule.Section10
