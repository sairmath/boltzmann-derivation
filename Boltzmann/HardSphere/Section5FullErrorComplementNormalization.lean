module

public import Boltzmann.HardSphere.Section5FullErrorNormalization
public import Boltzmann.HardSphere.Section5ActualSubsetOperatorRelabel

/-!
# The complete full error majorant under nonroot normalization

The normalized quotient carries exactly the relabelled complementary
particle set. Actual subset covariance is inserted inside the retained raw
operator only after its genuine forward null-image theorem excludes all
bad intermediate predecessors, uniformly before every signed density.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {N ell s : ℕ} {parameters : Definition57Parameters}
  (retained : FullErrorRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters))
  (sigma : Equiv.Perm ℕ) (admissible : Definition537AmbientNormalizationPermutation N s sigma)

/-- The full error quotient normalization carries precisely the original
missing particles to their physical image. -/
theorem fullErrorComplementParticles_normalize :
    fullErrorComplementParticles (fullErrorRetainedNormalize retained sigma admissible) =
      (fullErrorComplementParticles retained).image admissible.toParticleLabelPerm := by
  obtain ⟨iso⟩ := fullErrorRetainedNormalize_physicalIso retained sigma admissible
  have particles : definition510Equation517LabeledMoleculeParticleSubset N
      (fullErrorRetainedOneLayer (fullErrorRetainedNormalize retained sigma admissible)).molecule =
      (definition510Equation517LabeledMoleculeParticleSubset N (fullErrorRetainedOneLayer retained).molecule).image
        admissible.toParticleLabelPerm := by
    calc
      _ = definition510Equation517LabeledMoleculeParticleSubset N
          (canonicalRelabeledOneLayer (fullErrorRetainedOneLayer retained) sigma).molecule := by
        ext label
        simp only [mem_definition510Equation517LabeledMoleculeParticleSubset_iff, iso.labelSet_eq]
      _ = _ := canonicalParticleSubset_relabel (fullErrorRetainedOneLayer retained) sigma admissible
  have allLabels : (Finset.univ : Finset (Definition46ParticleLabel N)).image admissible.toParticleLabelPerm = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro label
    obtain ⟨original, rfl⟩ := admissible.toParticleLabelPerm.surjective label
    exact Finset.mem_image_of_mem _ (Finset.mem_univ original)
  unfold fullErrorComplementParticles
  rw [Finset.image_sdiff _ _ admissible.toParticleLabelPerm.injective, allLabels, particles]

/-- The complete own full error majorant, including actual complementary
dynamics, obeys the original normalization law on ONE output conull set
before ALL signed densities. No input exceptional set is silently dropped
inside a retained raw fiber. -/
theorem ae_fullErrorRetainedComplementMajorant_normalize
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        fullErrorRetainedComplementMajorant retained hd positive tau density
            (fun label => output (admissible.toParticleLabelPerm label)) =
          fullErrorRetainedComplementMajorant (fullErrorRetainedNormalize retained sigma admissible) hd positive tau
            (fun initial => density (fun label => initial (admissible.toParticleLabelPerm label))) output := by
  let target := fullErrorRetainedNormalize retained sigma admissible
  let P := particleRelabelEquiv (d := d) admissible.toParticleLabelPerm
  let firstFlow := actualSubsetExtendedFlow (fullErrorComplementParticles retained) hd positive parameters.Lambda parameters.Gamma tau.1
  let secondFlow := actualSubsetExtendedFlow (fullErrorComplementParticles target) hd positive parameters.Lambda parameters.Gamma tau.1
  let good (output : Definition51FullConfiguration d N) :=
    ∀ density : Definition51FullConfiguration d N → ℝ,
      phaseFiberSumReal firstFlow density (P output) =
        phaseFiberSumReal secondFlow (fun initial => density (P initial)) output
  have inner : ∀ᵐ output ∂volume, good output := by
    have result := ae_actualSubsetOperator_relabel hd positive parameters.Lambda parameters.Gamma
      admissible.toParticleLabelPerm (fullErrorComplementParticles retained) tau.1
    rw [← fullErrorComplementParticles_normalize retained sigma admissible] at result
    exact result
  have badNull : volume {output | ¬ good output} = 0 := ae_iff.mp inner
  have imageNull := canonicalGeometricUpdate_null_image (fullErrorRetainedOneLayer target)
    (fullErrorRetainedDeletion target) (fullErrorRetained_labelBounds target) hd positive tau tau.1 _ badNull
  filter_upwards [ae_fullErrorRetainedUnsignedOperator_normalize retained sigma admissible hd positive tau,
    measure_eq_zero_iff_ae_notMem.mp imageNull] with output outer avoids
  intro density
  unfold fullErrorRetainedComplementMajorant
  rw [outer]
  unfold fullErrorRetainedUnsignedOperator
  apply tsum_congr
  intro initial
  have valid : good initial.1 := by
    by_contra invalid
    exact avoids ⟨initial.1, invalid, initial.2⟩
  exact congrArg (fun value => paperWeight (fullErrorRetainedOneLayer target) (fullErrorRetainedBoundary target)
    hd positive parameters.Lambda parameters.Gamma tau.1 initial.1 (fullErrorRetainedIndex target) * value)
    (valid (fun initial => |density initial|))

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
