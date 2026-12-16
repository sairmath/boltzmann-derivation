module

public import Boltzmann.HardSphere.Section5ActualRegularFiberCollapse
public import Boltzmann.HardSphere.Section5ActualAESourceGeometricBound

/-!
# Actual error-fiber bound by complementary truncated dynamics

BODY uniqueness makes every original retained fiber a disjoint subfamily
of the complete C partition, including the error regime. Positivity bounds
its absolute-density operator sum by the full complementary flow. The
unsigned retained operator is constant on the fiber and has nonnegative
weight, so this bound passes through its original chronological raw fibers.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (two : 2 ≤ parameters.Lambda)
  (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- Any actual retained fiber contains at most one active C complement.
Its absolute-density operator sum is therefore bounded by the complete
complementary truncated operator, pointwise and in both regimes. -/
theorem actualRetainedFiber_bodyOperator_sum_le
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) :
    (∑' other : ActualRetainedFiber two pair,
      actualSubsetBodyOperator (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1))
        hd positive parameters.Lambda parameters.Gamma tau (fun initial => |density initial|) output) ≤
      phaseFiberSumReal
        (actualSubsetExtendedFlow (discardedCanonicalCMolecule (actualRealizedPairSplit two pair)).particleSet
          hd positive parameters.Lambda parameters.Gamma tau.1) (fun initial => |density initial|) output := by
  let M := discardedCanonicalCMolecule (actualRealizedPairSplit two pair)
  let flow := actualSubsetExtendedFlow M.particleSet hd positive parameters.Lambda parameters.Gamma tau.1
  letI := actualRetainedFiber_finite two pair
  letI : Fintype (ActualRetainedFiber two pair) := Fintype.ofFinite _
  letI := actualSubsetExtendedFlow_finite_fiber M.particleSet hd positive parameters.Lambda parameters.Gamma tau.1 output
  letI : Fintype {initial // flow initial = output} := Fintype.ofFinite _
  have weighted (initial : Definition51FullConfiguration d N) :
      (∑' other : ActualRetainedFiber two pair,
        if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
          (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial then |density initial| else 0) ≤ |density initial| := by
    by_cases active : ∃ other : ActualRetainedFiber two pair,
      actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
        (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial
    · obtain ⟨other, event⟩ := active
      have outside (candidate : ActualRetainedFiber two pair) (different : candidate ≠ other) :
          (if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
            (discardedCanonicalCMolecule (actualRealizedPairSplit two candidate.1)) initial then |density initial| else 0) = 0 :=
        ite_eq_right (fun candidateEvent => different
          (actualRetainedFiber_body_unique two pair hd positive tau candidate other initial candidateEvent event))
      rw [tsum_eq_single other outside, ite_eq_left event]
    · have zero : ∀ other : ActualRetainedFiber two pair,
          (if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
            (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial then |density initial| else 0) = 0 :=
        fun other => ite_eq_right (fun event => active ⟨other, event⟩)
      simp only [zero, tsum_zero]
      exact abs_nonneg _
  calc
    _ = ∑' other : ActualRetainedFiber two pair,
        phaseFiberSumReal flow
          (fun initial => if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
            (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial then |density initial| else 0) output :=
      tsum_congr (fun other => actualRetainedFiber_bodyOperator_eq two pair hd positive tau other _ output)
    _ = ∑' initial : {initial // flow initial = output}, ∑' other : ActualRetainedFiber two pair,
        if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
          (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial.1 then |density initial.1| else 0 := by
      simp only [phaseFiberSumReal, tsum_fintype]
      exact Finset.sum_comm
    _ ≤ _ := Summable.tsum_le_tsum (fun initial => weighted initial.1) Summable.of_finite Summable.of_finite

/-- The actual error-fiber majorant is bounded by the intrinsic unsigned
retained operator followed by complete complementary truncated dynamics.
No error-case AL-prime locality or complement coverage is assumed. -/
theorem ae_actualErrorFiber_majorant_sum_le_retained_complement
    (error : ¬ actualRealizedPairIsRegular two pair) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' other : ActualRetainedFiber two pair,
          actualOwnCErrorPairMajorant hd positive two tau other.1 density output) ≤
          retainedCanonicalUnsignedOperator hd positive tau (actualRealizedPairSplit two pair)
            (phaseFiberSumReal
              (actualSubsetExtendedFlow (discardedCanonicalCMolecule (actualRealizedPairSplit two pair)).particleSet
                hd positive parameters.Lambda parameters.Gamma tau.1) (fun initial => |density initial|)) output := by
  let split := actualRealizedPairSplit two pair
  let flow := canonicalGeometricUpdate (retainedCanonicalOneLayer split)
    (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive tau tau.1
  let weight (initial : Definition51FullConfiguration d N) :=
    paperWeight (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
      hd positive parameters.Lambda parameters.Gamma tau.1 initial (retainedCanonicalIndex split)
  let bodySum (density : Definition51FullConfiguration d N → ℝ) (point : Definition51FullConfiguration d N) :=
    ∑' other : ActualRetainedFiber two pair,
      actualSubsetBodyOperator (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1))
        hd positive parameters.Lambda parameters.Gamma tau (fun initial => |density initial|) point
  letI := actualRetainedFiber_finite two pair
  filter_upwards [ae_actualRetainedOperators_eq_on_fibers (ell := ell) (s_le_N := s_le_N)
    two hd positive tau] with output independent
  intro density
  have finite := canonicalGeometricUpdate_finite_fiber (retainedCanonicalOneLayer split)
    (retainedCanonicalDeletion split) (retainedCanonical_labelBounds split) hd positive tau tau.1
  letI : Finite {initial // flow initial = output} := (finite output).to_subtype
  have each (other : ActualRetainedFiber two pair) :
      actualOwnCErrorPairMajorant hd positive two tau other.1 density output =
        phaseFiberSumReal flow (fun initial => weight initial * actualSubsetBodyOperator
          (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1))
            hd positive parameters.Lambda parameters.Gamma tau (fun initial => |density initial|) initial) output := by
    have otherError : ¬ actualRealizedPairIsRegular two other.1 := by
      rw [← actualPairRetainedClass_regular_iff, other.2, actualPairRetainedClass_regular_iff]
      exact error
    rw [actualOwnCErrorPairMajorant, ite_eq_right otherError]
    have same := (independent other.1 pair other.2
      (actualSubsetBodyOperator (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1))
        hd positive parameters.Lambda parameters.Gamma tau (fun initial => |density initial|))).2
    simpa only [actualRetainedUnsignedOperator, retainedCanonicalUnsignedOperator, flow, weight, split] using same
  calc
    _ = ∑' other : ActualRetainedFiber two pair,
        phaseFiberSumReal flow (fun initial => weight initial * actualSubsetBodyOperator
          (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1))
            hd positive parameters.Lambda parameters.Gamma tau (fun initial => |density initial|) initial) output := tsum_congr each
    _ = phaseFiberSumReal flow (fun initial => weight initial * bodySum density initial) output :=
      phaseFiberSumReal_finite_weighted_sum flow finite weight _ output
    _ ≤ _ := by
      apply Summable.tsum_le_tsum _ Summable.of_finite Summable.of_finite
      intro initial
      exact mul_le_mul_of_nonneg_left
        (actualRetainedFiber_bodyOperator_sum_le two pair hd positive tau density initial.1)
        (paperWeight_mem_Icc (retainedCanonicalOneLayer split) (retainedCanonicalBoundary split)
          hd positive parameters.Lambda parameters.Gamma tau.1 initial.1 (retainedCanonicalIndex split)).1

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
