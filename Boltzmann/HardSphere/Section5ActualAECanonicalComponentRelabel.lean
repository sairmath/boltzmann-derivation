module

public import Boltzmann.HardSphere.Section5ActualAEPenroseSource
public import Boltzmann.HardSphere.Definition537BaseMoleculeRelabelBridge
public import Boltzmann.HardSphere.Section5PhysicalComponentPresentation

/-!
# The actual Penrose source's canonical components under relabeling

Canonical component data and their original edge readers depend on the
ambient molecule data, which the existing physical relabeling leaves
unchanged. The actual component molecules therefore equal the physical
relabels of the original components, including the complete subset-label
equivalences. The existing canonical restrictions and particle-set
recovery theorem are reused; no component presentation is postulated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical Boltzmann.Molecule
noncomputable section

private theorem molecule_eq_of_data_labels
    {N ell : ℕ} {first second : Definition53OneLayerCMolecule N ell}
    (dataEq : first.data = second.data)
    (labels : ∀ line : first.data.incidence.Line,
      second.particleLabel (dataEq ▸ line) = first.particleLabel line) : first = second := by
  rcases first with ⟨data, wf, isC, positive, lower, upper, particles, firstLabels⟩
  rcases second with ⟨otherData, otherWf, otherC, otherPositive, otherLower, otherUpper,
    otherParticles, secondLabels⟩
  dsimp only at dataEq
  cases dataEq
  have sets : otherParticles = particles :=
    section5ParticleSet_eq_of_labelMap
      (first := ⟨data, wf, isC, positive, lower, upper, particles, firstLabels⟩)
      (second := ⟨data, otherWf, otherC, otherPositive, otherLower, otherUpper,
        otherParticles, secondLabels⟩) (MoleculeDataIso.refl data) labels
  subst otherParticles
  have equalLabels : firstLabels = secondLabels := by
    apply Equiv.ext
    intro line
    exact Subtype.ext (labels line).symm
  cases equalLabels
  rfl

/-- The ORIGINAL canonical restriction, with all physical labels, is
exactly the existing relabel of the original canonical component. -/
theorem canonicalComponentMolecule_relabel
    {N ell s : ℕ} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition55FullOneLayerCMolecule N ell)
    (component : base.1.data.incidence.MoleculeComponent) :
    definition55CanonicalComponentMolecule
        (definition537RelabelFullOneLayerCMolecule admissible base) component =
      definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm
        (definition55CanonicalComponentMolecule base component) := by
  apply molecule_eq_of_data_labels
  case dataEq => rfl
  case labels =>
    intro line
    rfl

/-- The actual Penrose source's component owning an original edge is
the physical relabel of that same original edge's canonical component. -/
theorem componentMolecule_relabel
    {N ell s : ℕ} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition55FullOneLayerCMolecule N ell)
    (edge : base.1.data.incidence.Edge) :
    componentMolecule (definition537RelabelFullOneLayerCMolecule admissible base) edge =
      definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm
        (componentMolecule base edge) := by
  change definition55CanonicalComponentMolecule
      (definition537RelabelFullOneLayerCMolecule admissible base)
      (definition55AmbientComponentEnumeration
        (definition537RelabelFullOneLayerCMolecule admissible base)
        ((definition55AmbientComponentEnumeration
          (definition537RelabelFullOneLayerCMolecule admissible base)).symm
          (base.1.data.incidence.moleculeComponentOfEdge edge))) =
    definition53RelabelOneLayerCMolecule admissible.toParticleLabelPerm
      (definition55CanonicalComponentMolecule base
        (definition55AmbientComponentEnumeration base
          ((definition55AmbientComponentEnumeration base).symm
            (base.1.data.incidence.moleculeComponentOfEdge edge))))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact canonicalComponentMolecule_relabel admissible base _

/-- The actual original-edge reader is unchanged: the canonical
restriction and its edge map use the same original incidence data. -/
theorem componentEdge_relabel
    {N ell s : ℕ} {sigma : Equiv.Perm ℕ}
    (admissible : Definition537AmbientNormalizationPermutation N s sigma)
    (base : Definition55FullOneLayerCMolecule N ell)
    (edge : base.1.data.incidence.Edge) :
    componentEdge (definition537RelabelFullOneLayerCMolecule admissible base) edge =
      componentEdge base edge := rfl

end
end Boltzmann.HardSphere.Section5ActualAE
