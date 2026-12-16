module

public import Boltzmann.HardSphere.Section5ActualComplementFiberOperator
public import Boltzmann.HardSphere.Section5ActualOwnCRegularErrorSum

/-!
# Actual regular retained-fiber collapse inside the Penrose operator

The retained operator is already constant on the original printed fiber.
Its finite raw fibers allow the finite complement sum to move inside, and
actual forward null images then insert the proved complementary truncated
flow. The result is the complete regular inner sum in (5.17)/(5.30).
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- Finite actual fibers and finite index sets justify the exact weighted
sum interchange for arbitrary signed inputs. -/
theorem phaseFiberSumReal_finite_weighted_sum {X I : Type*} [Finite I]
    (flow : X → X) (finite : ∀ output, {initial | flow initial = output}.Finite)
    (weight : X → ℝ) (family : I → X → ℝ) (output : X) :
    (∑' index, phaseFiberSumReal flow (fun initial => weight initial * family index initial) output) =
      phaseFiberSumReal flow (fun initial => weight initial * ∑' index, family index initial) output := by
  letI : Fintype I := Fintype.ofFinite _
  letI : Finite {initial // flow initial = output} := (finite output).to_subtype
  letI : Fintype {initial // flow initial = output} := Fintype.ofFinite _
  simp only [phaseFiberSumReal, tsum_fintype]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro initial _
  exact (Finset.mul_sum _ _ _).symm

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (two : 2 ≤ parameters.Lambda)
  (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- The full actual regular fiber sum is the intrinsic retained Penrose
operator composed with the actual complementary truncated dynamics.
ONE output conull set precedes all signed densities, including those inside
the retained raw-fiber operator. -/
theorem ae_actualRegularFiber_sum_eq_retained_complement
    (regular : actualRealizedPairIsRegular two pair) (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' other : ActualRetainedFiber two pair,
          actualOwnCRegularPairTerm hd positive two tau other.1 density output) =
          retainedActualPenroseOperator hd positive tau (actualRealizedPairSplit two pair) regular
            (phaseFiberSumReal
              (actualSubsetExtendedFlow (discardedCanonicalCMolecule (actualRealizedPairSplit two pair)).particleSet
                hd positive parameters.Lambda parameters.Gamma tau.1) density) output := by
  let split := actualRealizedPairSplit two pair
  let retainedFlow := canonicalGeometricUpdate (retainedCanonicalOneLayer split)
    (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive tau tau.1
  let weight := retainedActualPenroseWeight hd positive tau split regular
  let bodySum (density : Definition51FullConfiguration d N → ℝ) (point : Definition51FullConfiguration d N) :=
    ∑' other : ActualRetainedFiber two pair,
      actualSubsetBodyOperator (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1))
        hd positive parameters.Lambda parameters.Gamma tau density point
  let complement := phaseFiberSumReal
    (actualSubsetExtendedFlow (discardedCanonicalCMolecule split).particleSet
      hd positive parameters.Lambda parameters.Gamma tau.1)
  have inside := ae_phaseFiberSumReal_comp_congr_of_null_images retainedFlow
    (canonicalGeometricUpdate_null_image (retainedCanonicalOneLayer split) (retainedCanonicalDeletion split)
      (retainedCanonical_labelBounds split) hd positive tau tau.1) bodySum complement
    (ae_actualRetainedFiber_bodyOperator_sum two pair hd positive tau regular ellPositive)
  letI := actualRetainedFiber_finite two pair
  filter_upwards [ae_actualRetainedOperators_eq_on_fibers (ell := ell) (s_le_N := s_le_N)
    two hd positive tau, inside] with output independent collapse
  intro density
  have each (other : ActualRetainedFiber two pair) :
      actualOwnCRegularPairTerm hd positive two tau other.1 density output =
        phaseFiberSumReal retainedFlow
          (fun initial => weight initial * actualSubsetBodyOperator
            (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1))
              hd positive parameters.Lambda parameters.Gamma tau density initial) output := by
    have otherRegular : actualRealizedPairIsRegular two other.1 := by
      rw [← actualPairRetainedClass_regular_iff, other.2]
      exact (actualPairRetainedClass_regular_iff two pair).mpr regular
    rw [actualOwnCRegularPairTerm, dite_eq_left otherRegular]
    have same := (independent other.1 pair other.2
      (actualSubsetBodyOperator (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1))
        hd positive parameters.Lambda parameters.Gamma tau density)).1
    simpa only [actualRetainedRegularOperator, dite_eq_left otherRegular, dite_eq_left regular,
      retainedActualPenroseOperator, retainedFlow, weight, split] using same
  calc
    _ = ∑' other : ActualRetainedFiber two pair,
        phaseFiberSumReal retainedFlow
          (fun initial => weight initial * actualSubsetBodyOperator
            (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1))
              hd positive parameters.Lambda parameters.Gamma tau density initial) output := tsum_congr each
    _ = phaseFiberSumReal retainedFlow (fun initial => weight initial * bodySum density initial) output :=
      phaseFiberSumReal_finite_weighted_sum retainedFlow
        (canonicalGeometricUpdate_finite_fiber (retainedCanonicalOneLayer split) (retainedCanonicalDeletion split)
          (retainedCanonical_labelBounds split) hd positive tau tau.1) weight _ output
    _ = _ := collapse weight density

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
