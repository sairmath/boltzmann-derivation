module

public import Boltzmann.HardSphere.Section5NormalizedSectorL1Bound
public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsum

/-!
# Original normalized sector series from input grand-canonical L1

The complementary factorial estimate supplies each row's integrated norm
series. Only the original input tails enter; no retained output convergence
is assumed. The existing integral--tsum theorem then applies to the actual
complete regular and error terms, and finite class sums can be exchanged.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

local instance configurationSigmaFinite (d s : ℕ) :
    SigmaFinite (volume : Measure (Configuration d s)) := Measure.pi.sigmaFinite _

variable {d ell s : ℕ} {parameters : Definition57Parameters}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (density : ∀ N, Definition51FullConfiguration d N → ℝ)
  (inputL1 : ∀ N, Integrable (density N) volume)
  (inputTail : ∀ q, Summable (fun k : ℕ => definition48InverseFactorialReal k *
    ∫ initial : Definition51FullConfiguration d (s + (k + q)), |density _ initial|))

include inputL1 inputTail in
/-- The unchanged regular normalized row satisfies the rigorous original
integral--series boundary, supplied solely by input factorial L1 tails. -/
theorem actualRegularSectorSeries_boundary (cls : Definition511F parameters ell s) :
    Definition538IntegralTsumBoundary volume
      (fun n => normalizedFullRegularSectorTerm (fits := Nat.le_add_right s n) two hd positive tau cls (density (s + n))) := by
  refine ⟨fun n => (normalizedFullRegularSectorTerm_L1_bound two hd positive tau cls _ (inputL1 (s + n))).1, ?_⟩
  apply (summable_nat_add_iff (definition537Definition511FParticleCount cls - s)).mp
  apply (inputTail (definition537Definition511FParticleCount cls - s)).of_norm_bounded
  intro k
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simpa only [Real.norm_eq_abs, Nat.add_sub_cancel] using
    (normalizedFullRegularSectorTerm_L1_bound (fits := Nat.le_add_right s (k + (definition537Definition511FParticleCount cls - s)))
      two hd positive tau cls _ (inputL1 _)).2

include two inputL1 inputTail in
/-- The same original input tails supply the entire exact-error row's
absolute integral--series boundary. -/
theorem actualErrorSectorSeries_boundary (cls : Definition511FError parameters ell s) :
    Definition538IntegralTsumBoundary volume
      (fun n => normalizedFullErrorSectorTerm hd positive tau cls (density (s + n))) := by
  refine ⟨fun n => (normalizedFullErrorSectorTerm_L1_bound two hd positive tau cls _ (inputL1 (s + n))).1, ?_⟩
  apply (summable_nat_add_iff (definition537Definition511FErrorParticleCount cls - s)).mp
  apply (inputTail (definition537Definition511FErrorParticleCount cls - s)).of_norm_bounded
  intro k
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simpa only [Real.norm_eq_abs, Nat.add_sub_cancel] using
    (normalizedFullErrorSectorTerm_L1_bound (n := k + (definition537Definition511FErrorParticleCount cls - s))
      two hd positive tau cls _ (inputL1 _)).2

private theorem ae_finite_class_tsum_comm {I : Type*} [Finite I]
    (term : I → ℕ → Configuration d s → ℝ)
    (rows : ∀ i, Definition538IntegralTsumBoundary volume (term i)) :
    ∀ᵐ head : Configuration d s ∂volume,
      (∑' n, ∑' i, term i n head) = ∑' i, ∑' n, term i n head := by
  filter_upwards [ae_all_iff.mpr (fun i => (rows i).ae_summable_norm)] with head rowSummable
  have jointNorm : Summable (fun pair : I × ℕ => ‖term pair.1 pair.2 head‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨rowSummable, Summable.of_finite⟩
  exact jointNorm.of_norm.tsum_comm

include inputL1 inputTail in
/-- The actual complete regular class sum and particle-number series can
be exchanged on one original root conull set. -/
theorem ae_actualRegularSectorSeries_tsum_comm :
    ∀ᵐ head : Configuration d s ∂volume,
      (∑' n, ∑' cls : Definition511F parameters ell s,
        normalizedFullRegularSectorTerm (fits := Nat.le_add_right s n) two hd positive tau cls (density (s + n)) head) =
      ∑' cls : Definition511F parameters ell s, ∑' n,
        normalizedFullRegularSectorTerm (fits := Nat.le_add_right s n) two hd positive tau cls (density (s + n)) head := by
  letI := definition511F_finite (parameters := parameters) (ell := ell) (s := s)
  exact ae_finite_class_tsum_comm _ (actualRegularSectorSeries_boundary two hd positive tau density inputL1 inputTail)

include two inputL1 inputTail in
/-- The full exact-error majorant has the same legitimate original
class/particle-number interchange. -/
theorem ae_actualErrorSectorSeries_tsum_comm :
    ∀ᵐ head : Configuration d s ∂volume,
      (∑' n, ∑' cls : Definition511FError parameters ell s,
        normalizedFullErrorSectorTerm hd positive tau cls (density (s + n)) head) =
      ∑' cls : Definition511FError parameters ell s, ∑' n,
        normalizedFullErrorSectorTerm hd positive tau cls (density (s + n)) head := by
  letI := definition511FError_finite (parameters := parameters) (ell := ell) (s := s)
  exact ae_finite_class_tsum_comm _ (actualErrorSectorSeries_boundary two hd positive tau density inputL1 inputTail)

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
