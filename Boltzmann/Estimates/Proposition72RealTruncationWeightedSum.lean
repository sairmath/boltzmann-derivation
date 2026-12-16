module

public import Boltzmann.Estimates.Proposition72RealTruncationRootFiber

/-!
# A proved weighted original-class summation bound at the real scales

All original root classes are placed in their bounded actual size/rho
fibers. The original Proposition-7.2 count supplies every numerical factor
in the finite double sum. Only per-class weights remain for a geometric
integral estimate; no finiteness, enumeration or counting premise is added.
All ENNReal weights, including infinity, are allowed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10
open Classical Boltzmann.HardSphere
open scoped ENNReal
noncomputable section

/-- Bound the full original root-class sum by its genuine size/rho fibers,
with every multiplicity supplied by the proved original real count. -/
theorem proposition72RealTruncation_weighted_sum_le
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (H : Finset ℕ) (rootExponent : ℕ)
    (labels : (H.card : ℝ) ≤ |Real.log scales.epsilon| ^ rootExponent)
    (weight : RealScaleTruncationFRootFiber scales Gamma ell H → ℝ≥0∞)
    (bound : ℕ → ℕ → ℝ≥0∞)
    (perClass : ∀ (m rho : ℕ)
      (fiber : RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H m rho),
      weight fiber.1 ≤ bound m rho) :
    (∑' fiber, weight fiber) ≤
      ∑ m : Fin (scales.proposition72LineCap + 1),
        ∑ rho : Fin (scales.proposition72RhoCap + 1),
          ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ m.1 *
            |Real.log scales.epsilon| ^ (scales.proposition72CountingExponent rootExponent * rho.1)) *
              bound m.1 rho.1 := by
  letI (index : scales.proposition72SizeRhoIndex) :
      Finite (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H index.1.1 index.2.1) :=
    proposition72TruncationClass_finite scales Gamma ell H index.1.1 index.2.1 dimension small
  letI (index : scales.proposition72SizeRhoIndex) :
      Fintype (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H index.1.1 index.2.1) :=
    Fintype.ofFinite _
  have placement := ENNReal.tsum_comp_le_tsum_of_injective
    (proposition72TruncationRootToSizeRho_injective scales Gamma ell H dimension small)
    (fun indexed : Σ index : scales.proposition72SizeRhoIndex,
      RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H index.1.1 index.2.1 => weight indexed.2.1)
  change (∑' fiber, weight fiber) ≤
    ∑' indexed : Σ index : scales.proposition72SizeRhoIndex,
      RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H index.1.1 index.2.1,
      weight indexed.2.1 at placement
  have grouped : (∑' fiber, weight fiber) ≤
      ∑ index : scales.proposition72SizeRhoIndex,
        ∑' fiber : RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H index.1.1 index.2.1,
          weight fiber.1 := calc
    _ ≤ _ := placement
    _ = ∑' index : scales.proposition72SizeRhoIndex,
        ∑' fiber : RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H index.1.1 index.2.1,
          weight fiber.1 := ENNReal.tsum_sigma' _
    _ = _ := tsum_fintype _
  rw [← Fintype.sum_prod_type']
  apply grouped.trans
  apply Finset.sum_le_sum
  intro index _
  have cardinal :
      (Nat.card (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H index.1.1 index.2.1) : ℝ≥0∞) ≤
        ENNReal.ofReal ((3125 * 2 ^ 33 : ℝ) ^ index.1.1 *
          |Real.log scales.epsilon| ^ (scales.proposition72CountingExponent rootExponent * index.2.1)) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal
      (proposition72RealTruncation_counting scales dimension Gamma small ell H
        index.1.1 index.2.1 rootExponent labels).2
  calc
    _ ≤ ∑' _fiber : RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H index.1.1 index.2.1,
        bound index.1.1 index.2.1 := ENNReal.tsum_le_tsum (perClass index.1.1 index.2.1)
    _ = (Nat.card (RealScaleTruncationFFixedSizeRhoFiber scales Gamma ell H index.1.1 index.2.1) : ℝ≥0∞) *
        bound index.1.1 index.2.1 := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := mul_le_mul_left cardinal _

end
end Boltzmann.Molecule.Section10
