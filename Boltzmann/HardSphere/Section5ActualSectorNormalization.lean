module

public import Boltzmann.HardSphere.Section5ActualRetainedMarginalExpansion
public import Boltzmann.HardSphere.Section5ActualSubsetFactorialNormalization

/-!
# Actual finite-sector equation-(5.37) expansion

Normalize the full Definition-5.11 sums, assigning zero precisely when the
original admissible tail-subset carrier is empty. Combine this exact finite
normalization with the legitimate marginal expansion. Original nonroot
factorials, placement averages and the unchanged actual error are retained.
Retained-term L1 remains an explicit analytic domain; no infinite sector
interchange, original (5.34) identification or chapter closure is claimed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal BigOperators
noncomputable section

variable {d ell s n : ℕ} {parameters : Definition57Parameters} {fits : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (tau : PositiveLayerWidth)

/-- The actual regular normalized subset contribution, with its two
original factorials. Classes larger than the sector have no tail subset. -/
def normalizedFullRegularSectorTerm (cls : Definition511F parameters ell s)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (head : Configuration d s) : ℝ :=
  if size : definition537Definition511FParticleCount cls - s ≤ n then
    (definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
      definition48InverseFactorialReal (n - (definition537Definition511FParticleCount cls - s))) *
      fullRegularSubsetTailIntegral (s_le_N := fits) two hd positive tau
        (definition537PhysicalRegularNormalizedAdmissibleTailSubset n cls size) density head
  else 0

/-- The actual full error normalized subset contribution on the same sector. -/
def normalizedFullErrorSectorTerm (cls : Definition511FError parameters ell s)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (head : Configuration d s) : ℝ :=
  if size : definition537Definition511FErrorParticleCount cls - s ≤ n then
    (definition48InverseFactorialReal (definition537Definition511FErrorParticleCount cls - s) *
      definition48InverseFactorialReal (n - (definition537Definition511FErrorParticleCount cls - s))) *
      fullErrorSubsetTailIntegral hd positive tau
        (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset n cls size) density head
  else 0

/-- Normalize the entire complete regular sum, including the actually empty
oversized fibers, on one root conull set before every symmetric density. -/
theorem ae_fullRegularSector_factorial_normalized :
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∀ (permutation : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
        density (fun label => initial (permutation label)) = density initial) →
      definition48InverseFactorialReal n *
        (∑' cls : Definition511F parameters ell s,
          ∑' subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
            fullRegularSubsetTailIntegral (s_le_N := fits) two hd positive tau subset density head) =
        ∑' cls : Definition511F parameters ell s,
          normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head := by
  letI := definition511F_finite (parameters := parameters) (ell := ell) (s := s)
  letI := Fintype.ofFinite (Definition511F parameters ell s)
  have perClass (cls : Definition511F parameters ell s) :
      ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
        (∀ (permutation : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
          density (fun label => initial (permutation label)) = density initial) →
        definition48InverseFactorialReal n *
          (∑' subset : Definition537PhysicalRegularAdmissibleTailSubset n cls,
            fullRegularSubsetTailIntegral (s_le_N := fits) two hd positive tau subset density head) =
          normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head := by
    by_cases size : definition537Definition511FParticleCount cls - s ≤ n
    · filter_upwards [ae_fullRegularSubset_factorial_normalized (s_le_N := fits)
        two hd positive tau cls size] with head normalized
      intro density symmetric
      simpa only [normalizedFullRegularSectorTerm, dite_eq_left size] using normalized density symmetric
    · haveI : IsEmpty (Definition537PhysicalRegularAdmissibleTailSubset n cls) :=
        ⟨fun subset => size (definition537_regularDefinition511_nonroot_le_ambientTail subset)⟩
      exact Filter.Eventually.of_forall (fun head density _ => by
        simp only [normalizedFullRegularSectorTerm, dite_eq_right size, tsum_empty, mul_zero])
  filter_upwards [ae_all_iff.mpr perClass] with head normalized
  intro density symmetric
  simp only [tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro cls _
  simpa only [tsum_fintype, Finset.mul_sum] using normalized cls density symmetric

/-- The complete full error sum has the same exact finite-sector normalization. -/
theorem ae_fullErrorSector_factorial_normalized :
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∀ (permutation : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
        density (fun label => initial (permutation label)) = density initial) →
      definition48InverseFactorialReal n *
        (∑' cls : Definition511FError parameters ell s,
          ∑' subset : Definition537PhysicalErrorAdmissibleTailSubset n cls,
            fullErrorSubsetTailIntegral hd positive tau subset density head) =
        ∑' cls : Definition511FError parameters ell s,
          normalizedFullErrorSectorTerm hd positive tau cls density head := by
  letI := definition511FError_finite (parameters := parameters) (ell := ell) (s := s)
  letI := Fintype.ofFinite (Definition511FError parameters ell s)
  have perClass (cls : Definition511FError parameters ell s) :
      ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
        (∀ (permutation : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
          density (fun label => initial (permutation label)) = density initial) →
        definition48InverseFactorialReal n *
          (∑' subset : Definition537PhysicalErrorAdmissibleTailSubset n cls,
            fullErrorSubsetTailIntegral hd positive tau subset density head) =
          normalizedFullErrorSectorTerm hd positive tau cls density head := by
    by_cases size : definition537Definition511FErrorParticleCount cls - s ≤ n
    · filter_upwards [ae_fullErrorSubset_factorial_normalized hd positive tau cls size]
        with head normalized
      intro density symmetric
      simpa only [normalizedFullErrorSectorTerm, dite_eq_left size] using normalized density symmetric
    · haveI : IsEmpty (Definition537PhysicalErrorAdmissibleTailSubset n cls) :=
        ⟨fun subset => size (definition537_errorDefinition511_nonroot_le_ambientTail subset)⟩
      exact Filter.Eventually.of_forall (fun head density _ => by
        simp only [normalizedFullErrorSectorTerm, dite_eq_right size, tsum_empty, mul_zero])
  filter_upwards [ae_all_iff.mpr perClass] with head normalized
  intro density symmetric
  simp only [tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro cls _
  simpa only [tsum_fintype, Finset.mul_sum] using normalized cls density symmetric

/-- The actual finite-sector marginal expansion with the printed factorials,
complete regular terms and normalized complete error majorant, on its
explicit retained L1 domain. This consumes actual dynamics and integrals. -/
theorem ae_actualSector_normalized_expansion (ellPositive : 1 ≤ ell)
    (density : Definition51FullConfiguration d (s + n) → ℝ) (inputL1 : Integrable density volume)
    (symmetric : ∀ (permutation : Equiv.Perm (Definition46ParticleLabel (s + n))) initial,
      density (fun label => initial (permutation label)) = density initial)
    (regularL1 : ∀ retained : FullRegularRetainedClass
      (N := s + n) (ell := ell) (s := s) (parameters := parameters),
      Integrable (fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau
        retained density) volume)
    (errorL1 : ∀ retained : FullErrorRetainedClass
      (N := s + n) (ell := ell) (s := s) (parameters := parameters),
      Integrable (fullErrorRetainedComplementMajorant retained hd positive tau density) volume) :
    ∀ᵐ head : Configuration d s ∂volume,
      definition48InverseFactorialReal n *
        (∫ tail : Configuration d n, actualTruncatedTerm hd positive parameters.Lambda parameters.Gamma
          tau.1 density (actualTailAppend head tail)) =
        (∑' cls : Definition511F parameters ell s,
          normalizedFullRegularSectorTerm (fits := fits) two hd positive tau cls density head) +
        definition48InverseFactorialReal n * (∫ tail : Configuration d n,
          actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density
            (actualTailAppend head tail)) ∧
      |definition48InverseFactorialReal n * (∫ tail : Configuration d n,
        actualFullErrorSum (ell := ell) (s_le_N := fits) two hd positive tau density
          (actualTailAppend head tail))| ≤
        ∑' cls : Definition511FError parameters ell s,
          normalizedFullErrorSectorTerm hd positive tau cls density head := by
  filter_upwards [ae_actualRetained_marginal_expansion (fits := fits) two hd positive tau
      ellPositive density inputL1 regularL1 errorL1,
    ae_fullRegularSector_factorial_normalized (fits := fits) two hd positive tau,
    ae_fullErrorSector_factorial_normalized (parameters := parameters) (ell := ell) hd positive tau]
    with head expansion regular error
  constructor
  · rw [expansion.1, mul_add, regular density symmetric]
  · have nonneg : 0 ≤ definition48InverseFactorialReal n := by
      rw [definition48InverseFactorialReal_eq]
      positivity
    rw [abs_mul, abs_of_nonneg nonneg, ← error density symmetric]
    exact mul_le_mul_of_nonneg_left expansion.2 nonneg

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
