module

public import Boltzmann.HardSphere.Definition537CanonicalPairOrientationTransport
public import Boltzmann.HardSphere.Definition537PairRepresentativeNormalization
public import Boltzmann.HardSphere.InteractionIndicatorsRelabelMolecule

/-!
# From an ambient normalization permutation to a base-molecule relabeling

The orientation-swap bijection between canonical joinable pairs is stated for a
molecule and its postcomposition by a permutation of `ℕ`.  Applying it to the
Penrose possible-overlap carrier needs the base labeled molecule of a relabeled
base to be the relabeling of the base labeled molecule, and that requires
knowing what relabeling a `Definition55FullOneLayerCMolecule` means.

Most of that already exists.  `definition53RelabelOneLayerCMolecule` carries a
one-layer C-molecule along a permutation of the particle-label type, keeping the
carrier and every certificate and moving the particle set to its image, and it
is proved.  What is missing is the bridge from the ambient side: an admissible
ambient normalization permutation is a permutation of `ℕ`, not of the label
type.

This file supplies that bridge and the compatibility square.

The bridge is where the earlier arithmetic pays off.  A permutation of `ℕ`
restricts to the label subtype exactly when membership in the ambient window is
invariant, and the bound field of an admissible permutation gives only one
direction.  The other follows from the window being mapped onto itself, which
was proved when the pair representatives were first transported.

The square itself is definitional once both sides are unfolded: relabeling
composes the line labeling with the permutation on the label subtype, and
postcomposition composes it with the same permutation on `ℕ`, and the base line
labeling reads the underlying natural number of the particle label either way.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

set_option autoImplicit false

noncomputable section

/-! ## Restricting an admissible permutation to the label subtype -/

/-- Membership in the ambient window is invariant under an admissible ambient
normalization permutation.

The forward direction is the bound field.  The reverse uses that the window is
mapped onto itself, not merely into itself. -/
theorem Definition537AmbientNormalizationPermutation.mem_Icc_iff
    {N s : ℕ} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (label : ℕ) :
    label ∈ Finset.Icc 1 N ↔ sigma label ∈ Finset.Icc 1 N := by
  classical
  refine ⟨admissible.maps_bound label, fun image_mem ↦ ?_⟩
  rw [← admissible.image_Icc] at image_mem
  obtain ⟨source, source_mem, equal⟩ := Finset.mem_image.1 image_mem
  rwa [← sigma.injective equal]

/-- An admissible ambient normalization permutation restricted to the
particle-label subtype. -/
def Definition537AmbientNormalizationPermutation.toParticleLabelPerm
    {N s : ℕ} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma) :
    Equiv.Perm (Definition46ParticleLabel N) :=
  sigma.subtypePerm fun label ↦ (admissible.mem_Icc_iff label).symm

@[simp]
theorem Definition537AmbientNormalizationPermutation.toParticleLabelPerm_val
    {N s : ℕ} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (label : Definition46ParticleLabel N) :
    (admissible.toParticleLabelPerm label).1 = sigma label.1 := rfl

/-! ## Relabeling a full one-layer C-molecule -/

/-- The full particle set is preserved: a permutation of the label type sends
`Finset.univ` to itself. -/
theorem definition53RelabelOneLayerCMolecule_particleSet_full
    {N ell : ℕ} (perm : Equiv.Perm (Definition46ParticleLabel N))
    (M : Definition53OneLayerCMolecule N ell)
    (full : M.particleSet = definition51FullParticleSubset N) :
    (definition53RelabelOneLayerCMolecule perm M).particleSet =
      definition51FullParticleSubset N := by
  classical
  show M.particleSet.image perm = definition51FullParticleSubset N
  rw [full]
  exact Finset.image_univ_of_surjective perm.surjective

/-- Relabel a full one-layer C-molecule by an admissible ambient normalization
permutation. -/
def definition537RelabelFullOneLayerCMolecule
    {N ell s : ℕ} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition55FullOneLayerCMolecule N ell) :
    Definition55FullOneLayerCMolecule N ell :=
  ⟨definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm base.1,
    definition53RelabelOneLayerCMolecule_particleSet_full
      admissible.toParticleLabelPerm base.1 base.2⟩

/-! ## The compatibility square -/

/-- The base labeled molecule of a relabeled base is the relabeling of the base
labeled molecule.

This is the square that lets the orientation-swap bijection reach the Penrose
possible-overlap carrier. -/
theorem definition510BaseLabeledMolecule_relabel
    {N ell s : ℕ} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition55FullOneLayerCMolecule N ell) :
    definition510BaseLabeledMolecule
        (definition537RelabelFullOneLayerCMolecule admissible base) =
      (definition510BaseLabeledMolecule base).postcomposeLabels sigma := rfl

end

end Boltzmann.HardSphere
