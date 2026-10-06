module

public import Boltzmann.HardSphere.Section5ActualTailNormalizationIntegral
public import Boltzmann.HardSphere.Section5FullErrorComplementNormalization

/-!
# Actual full regular and error tail-integral normalization

Apply the proved physical coordinate change to the complete retained terms,
including their actual complementary dynamics. The root conull set precedes
all signed densities. For a symmetric density the input pullback disappears;
no equality at an unchanged ambient output is presumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open scoped NNReal
noncomputable section

variable {d ell s n q : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ s + n}
  (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
  (first second : Definition537FixedCardTailSubset n q)

/-- Integrate the complete actual regular normalization over the original
tail on one root conull set before every signed input density. -/
theorem ae_fullRegularTailIntegral_normalize
    (retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters))
    (carries : definition537PhysicalNonrootTailSubset retained.1 = first.1) :
    let sigma := definition537TailSubsetNormalizationNatPermutation s first second
    let admissible := definition537TailSubsetNormalizationNatPermutation_admissible s first second
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∫ tail : Configuration d n,
        fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density
          (actualTailAppend head tail)) =
        ∫ tail : Configuration d n,
          fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau
            (fullRegularRetainedNormalize sigma admissible retained)
            (fun initial => density (fun label => initial (admissible.toParticleLabelPerm label)))
            (actualTailAppend head tail) :=
  ae_tailIntegral_eq_of_tailNormalization first second _ _
    (ae_fullRegularRetainedComplementTerm_tailNormalize (s_le_N := s_le_N) two retained first second carries hd positive tau)

/-- Integrate the complete actual full error majorant, including its
complementary dynamics, before choosing any signed input density. -/
theorem ae_fullErrorTailIntegral_normalize
    (retained : FullErrorRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters)) :
    let sigma := definition537TailSubsetNormalizationNatPermutation s first second
    let admissible := definition537TailSubsetNormalizationNatPermutation_admissible s first second
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∫ tail : Configuration d n,
        fullErrorRetainedComplementMajorant retained hd positive tau density (actualTailAppend head tail)) =
        ∫ tail : Configuration d n,
          fullErrorRetainedComplementMajorant (fullErrorRetainedNormalize retained sigma admissible) hd positive tau
            (fun initial => density (fun label => initial (admissible.toParticleLabelPerm label)))
            (actualTailAppend head tail) :=
  ae_tailIntegral_eq_of_tailNormalization first second _ _
    (ae_fullErrorRetainedComplementMajorant_normalize retained
      (definition537TailSubsetNormalizationNatPermutation s first second)
      (definition537TailSubsetNormalizationNatPermutation_admissible s first second) hd positive tau)

/-- For an input invariant under the original tail action, the complete
regular marginal terms are equal at the same root configuration. -/
theorem ae_fullRegularTailIntegral_eq_of_symmetric
    (retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters))
    (carries : definition537PhysicalNonrootTailSubset retained.1 = first.1) :
    let sigma := definition537TailSubsetNormalizationNatPermutation s first second
    let admissible := definition537TailSubsetNormalizationNatPermutation_admissible s first second
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∀ initial, density (fun label => initial (admissible.toParticleLabelPerm label)) = density initial) →
      (∫ tail : Configuration d n,
        fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau retained density
          (actualTailAppend head tail)) =
        ∫ tail : Configuration d n,
          fullRegularRetainedComplementTerm (s_le_N := s_le_N) two hd positive tau
            (fullRegularRetainedNormalize sigma admissible retained) density (actualTailAppend head tail) := by
  filter_upwards [ae_fullRegularTailIntegral_normalize (s_le_N := s_le_N) two hd positive tau first second retained carries]
    with head transport
  intro density symmetric
  have same := transport density
  rw [funext symmetric] at same
  exact same

/-- The complete full error marginal majorant has the same tail-subset
invariance for symmetric input, on one root conull set before all densities. -/
theorem ae_fullErrorTailIntegral_eq_of_symmetric
    (retained : FullErrorRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters)) :
    let sigma := definition537TailSubsetNormalizationNatPermutation s first second
    let admissible := definition537TailSubsetNormalizationNatPermutation_admissible s first second
    ∀ᵐ head : Configuration d s ∂volume, ∀ density : Definition51FullConfiguration d (s + n) → ℝ,
      (∀ initial, density (fun label => initial (admissible.toParticleLabelPerm label)) = density initial) →
      (∫ tail : Configuration d n,
        fullErrorRetainedComplementMajorant retained hd positive tau density (actualTailAppend head tail)) =
        ∫ tail : Configuration d n,
          fullErrorRetainedComplementMajorant (fullErrorRetainedNormalize retained sigma admissible) hd positive tau
            density (actualTailAppend head tail) := by
  filter_upwards [ae_fullErrorTailIntegral_normalize hd positive tau first second retained] with head transport
  intro density symmetric
  have same := transport density
  rw [funext symmetric] at same
  exact same

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
