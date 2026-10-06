module

public import Boltzmann.HardSphere.Section5ActualCausalOperatorSymmetry
public import Boltzmann.HardSphere.Section5ActualInitialTailL1

/-!
# Actual density symmetry without pointwise covariance of selected flows

The original initial sector is symmetric, and genuine T iteration preserves
AE symmetry. Its one-based pullback has the same property. A density can
then be set to zero on its invariant null set of nonsymmetric orbits, giving
a pointwise symmetric representative equal to the original density AE.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open scoped NNReal ENNReal
noncomputable section

/-- The actual previous-layer density is symmetric AE under every original
one-based particle permutation. No selected-flow pointwise claim is made. -/
theorem ae_actualPreviousLayerDensity_symmetric {d N : ℕ} (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (caps : ℕ → ℕ) (Gamma : ℕ)
    (tau : ℝ≥0) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
    (permutation : Equiv.Perm (Definition46ParticleLabel N)) :
    (fun initial => actualPreviousLayerDensity hd positive caps Gamma tau L f0 N
      (fun label => initial (permutation label))) =ᵐ[volume]
        actualPreviousLayerDensity hd positive caps Gamma tau L f0 N := by
  let labels := definition46ParticleLabelEquivFin N
  let native := labels.symm.trans (permutation.trans labels)
  have initialSymmetric (sigma : Equiv.Perm (Fin N)) :
      (fun initial : Configuration d N => (initialSectorDensity epsilon f0 (relabelConfiguration sigma initial)).toReal) =ᵐ[volume]
        (fun initial : Configuration d N => (initialSectorDensity epsilon f0 initial).toReal) :=
    Filter.Eventually.of_forall (fun initial => congrArg ENNReal.toReal
      (permutationInvariant_initialSectorDensity epsilon f0 sigma initial))
  have nativeSymmetric := ae_actualTruncatedIteration_symmetric hd positive caps Gamma tau L
    (fun initial : Configuration d N => (initialSectorDensity epsilon f0 initial).toReal) initialSymmetric native
  filter_upwards [(measurePreserving_definition51FullConfigurationEquiv d N).quasiMeasurePreserving.ae nativeSymmetric]
    with initial same
  have coordinates : relabelConfiguration native (definition51FullConfigurationEquiv d N initial) =
      definition51FullConfigurationEquiv d N (fun label => initial (permutation label)) := by
    funext particle
    simp only [relabelConfiguration_apply, definition51FullConfigurationEquiv_apply,
      native, labels, Equiv.trans_apply, Equiv.symm_apply_apply]
  simpa only [coordinates, actualPreviousLayerDensity, actualTruncatedInitialSector] using same

/-- Keep the original density on symmetric orbits and set it to zero on
the invariant exceptional union. This is a representative, not new dynamics. -/
def symmetricDensityRepresentative {d N : ℕ}
    (density : Definition51FullConfiguration d N → ℝ) (initial : Definition51FullConfiguration d N) : ℝ :=
  if ∀ permutation : Equiv.Perm (Definition46ParticleLabel N),
      density (fun label => initial (permutation label)) = density initial
  then density initial else 0

private theorem orbitSymmetric_relabel_iff {d N : ℕ}
    (density : Definition51FullConfiguration d N → ℝ) (initial : Definition51FullConfiguration d N)
    (permutation : Equiv.Perm (Definition46ParticleLabel N)) :
    (∀ other : Equiv.Perm (Definition46ParticleLabel N),
      density (fun label => initial (permutation (other label))) = density (fun label => initial (permutation label))) ↔
    (∀ other : Equiv.Perm (Definition46ParticleLabel N),
      density (fun label => initial (other label)) = density initial) := by
  constructor
  · intro same
    have base : density initial = density (fun label => initial (permutation label)) := by
      simpa only [Equiv.apply_symm_apply] using same permutation.symm
    intro other
    have compared := same (other.trans permutation.symm)
    simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using compared.trans base.symm
  · intro same other
    exact (same (other.trans permutation)).trans (same permutation).symm

/-- The representative is pointwise symmetric even on the exceptional set. -/
theorem symmetricDensityRepresentative_symmetric {d N : ℕ}
    (density : Definition51FullConfiguration d N → ℝ)
    (permutation : Equiv.Perm (Definition46ParticleLabel N))
    (initial : Definition51FullConfiguration d N) :
    symmetricDensityRepresentative density (fun label => initial (permutation label)) =
      symmetricDensityRepresentative density initial := by
  by_cases good : ∀ other : Equiv.Perm (Definition46ParticleLabel N),
      density (fun label => initial (other label)) = density initial
  · have moved := (orbitSymmetric_relabel_iff density initial permutation).mpr good
    simp only [symmetricDensityRepresentative, ite_eq_left good, ite_eq_left moved]
    exact good permutation
  · have moved := fun same => good ((orbitSymmetric_relabel_iff density initial permutation).mp same)
    simp only [symmetricDensityRepresentative, ite_eq_right good, ite_eq_right moved]

/-- AE symmetric original densities and their symmetric representatives
are equal on original full volume. Finite permutations give one common set. -/
theorem symmetricDensityRepresentative_ae_eq {d N : ℕ}
    (density : Definition51FullConfiguration d N → ℝ)
    (symmetric : ∀ permutation : Equiv.Perm (Definition46ParticleLabel N),
      (fun initial => density (fun label => initial (permutation label))) =ᵐ[volume] density) :
    symmetricDensityRepresentative density =ᵐ[volume] density := by
  filter_upwards [ae_all_iff.mpr symmetric] with initial good
  simp only [symmetricDensityRepresentative, ite_eq_left good]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
