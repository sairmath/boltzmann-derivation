module

public import Boltzmann.HardSphere.Section5ActualComplementFiberPartition
public import Boltzmann.HardSphere.Section5ActualBodyOperatorComposition

/-!
# Actual equation-(5.30) complement-fiber operator collapse

The complete original retained fiber partitions actual complementary C
BODY events. Its physical subset is constant and its raw predecessor
fibers are finite. Actual forward null images put the entire partition on
one output conull set before every signed density, yielding exactly the
complementary truncated dynamics with coefficient one.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

/-- Actual subsystem fibers are finite in the literal ambient chart. -/
theorem actualSubsetExtendedFlow_finite_fiber
    {d N : ℕ} (lambda : Definition51ParticleSubset N)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)
    (query : ℝ≥0) (output : Definition51FullConfiguration d N) :
    Finite {initial // actualSubsetExtendedFlow lambda hd positive Lambda Gamma query initial = output} := by
  letI : Finite {initial : Configuration d (actualSubsetParticleCount lambda) //
      (alexanderModifiedDynamicsRegularRealization hd positive
        (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query initial =
          definition51SubsetConfigurationEquiv d lambda (definition51RestrictConfiguration lambda output)} :=
    (finite_fiber_alexanderModifiedFlow hd positive
    (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) query
    (definition51SubsetConfigurationEquiv d lambda (definition51RestrictConfiguration lambda output))).to_subtype
  exact Finite.of_equiv _ (actualSubsetRawFiberEquiv lambda hd positive Lambda Gamma query output).symm

variable {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
  (two : 2 ≤ parameters.Lambda)
  (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := s_le_N) two)
  (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)

/-- Every discarded term in the original retained fiber uses the SAME
literal subset flow, and its own unchanged actual C BODY. -/
theorem actualRetainedFiber_bodyOperator_eq
    (other : ActualRetainedFiber two pair)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) :
    actualSubsetBodyOperator (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1))
        hd positive parameters.Lambda parameters.Gamma tau density output =
      phaseFiberSumReal
        (actualSubsetExtendedFlow (discardedCanonicalCMolecule (actualRealizedPairSplit two pair)).particleSet
          hd positive parameters.Lambda parameters.Gamma tau.1)
        (fun initial => if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
          (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial then density initial else 0) output := by
  unfold actualSubsetBodyOperator
  rw [actualDiscarded_particleSet_eq_on_fiber two pair other.1 other.2]

/-- Equation (5.30) on the complete ORIGINAL actual regular retained fiber:
the entire own-C operator sum is precisely complementary truncated dynamics.
The conull OUTPUT set precedes every signed density. -/
theorem ae_actualRetainedFiber_bodyOperator_sum
    (regular : actualRealizedPairIsRegular two pair) (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        (∑' other : ActualRetainedFiber two pair,
          actualSubsetBodyOperator (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1))
            hd positive parameters.Lambda parameters.Gamma tau density output) =
          phaseFiberSumReal
            (actualSubsetExtendedFlow (discardedCanonicalCMolecule (actualRealizedPairSplit two pair)).particleSet
              hd positive parameters.Lambda parameters.Gamma tau.1) density output := by
  let M := discardedCanonicalCMolecule (actualRealizedPairSplit two pair)
  let flow := actualSubsetExtendedFlow M.particleSet hd positive parameters.Lambda parameters.Gamma tau.1
  let good (initial : Definition51FullConfiguration d N) :=
    (∑' other : ActualRetainedFiber two pair,
      if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
        (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial then (1 : ℝ) else 0) = 1
  have null : volume {initial | ¬ good initial} = 0 :=
    ae_iff.mp (ae_actualRetainedFiber_body_indicator_sum two pair hd positive tau regular ellPositive)
  have imageNull := actualSubsetExtendedFlow_null_image M hd positive parameters.Lambda parameters.Gamma tau.1 _ null
  letI := actualRetainedFiber_finite two pair
  letI : Fintype (ActualRetainedFiber two pair) := Fintype.ofFinite _
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp imageNull] with output outside
  intro density
  letI := actualSubsetExtendedFlow_finite_fiber M.particleSet hd positive parameters.Lambda parameters.Gamma tau.1 output
  letI : Fintype {initial // flow initial = output} := Fintype.ofFinite _
  have weighted (initial : {initial // flow initial = output}) :
      (∑' other : ActualRetainedFiber two pair,
        if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
          (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial.1 then density initial.1 else 0) = density initial.1 := by
    have active : good initial.1 := by
      by_contra absent
      exact outside ⟨initial.1, absent, initial.2⟩
    calc
      _ = ∑' other : ActualRetainedFiber two pair,
          (if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
            (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial.1 then (1 : ℝ) else 0) * density initial.1 := by
        apply tsum_congr
        intro other
        split_ifs <;> simp only [one_mul, zero_mul]
      _ = _ := by rw [tsum_mul_right, active, one_mul]
  calc
    _ = ∑' other : ActualRetainedFiber two pair,
        phaseFiberSumReal flow
          (fun initial => if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
            (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial then density initial else 0) output :=
      tsum_congr (fun other => actualRetainedFiber_bodyOperator_eq two pair hd positive tau other density output)
    _ = ∑' initial : {initial // flow initial = output}, ∑' other : ActualRetainedFiber two pair,
        if actualTopologicalMoleculeEvent hd positive parameters.Lambda parameters.Gamma tau.1
          (discardedCanonicalCMolecule (actualRealizedPairSplit two other.1)) initial.1 then density initial.1 else 0 := by
      simp only [phaseFiberSumReal, tsum_fintype]
      exact Finset.sum_comm
    _ = _ := tsum_congr weighted

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
