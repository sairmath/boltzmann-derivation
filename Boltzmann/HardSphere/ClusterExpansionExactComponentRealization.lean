module

public import Boltzmann.HardSphere.ExactPenroseEquation517SubsetLocalEquation56

/-!
# The canonical component-realization predicate

The Lemma-5.5 component families and their subset-local refinement take the
component-realization predicate as an abstract parameter.  This file
supplies the canonical concrete instantiation: a displayed child molecule
realizes an ambient connected component exactly when there is a
component-restriction realization of the ambient carrier onto the child
carrier for that single component, matching the physical particle labels
along the restriction line equivalence.

The particle set of any child realizing the canonical predicate is proved
to be exactly the ambient labels of the component's lines, so a family
instantiated at this predicate can no longer enumerate arbitrary unrelated
molecules: its particle partition is the ambient component partition.
Everything here is proved; choosing this predicate when instantiating the
component families is the remaining integration step.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- The canonical component-realization predicate: the child molecule is a
component restriction of the ambient molecule at the single selected
component, with matching physical particle labels. -/
def Definition55ExactComponentRealization (N ell : ℕ) :
    Definition55ComponentRealizationPredicate N ell :=
  fun ambient component child =>
    ∃ restriction : ComponentRestrictionRealization
        ambient.1.data child.data {component},
      ∀ line, child.particleLabel (restriction.lineEquiv line) =
        ambient.1.particleLabel line.1

/-- The canonical subset-local component-realization predicate: identical
carrier content on the active-subset ambient molecule. -/
def Definition510Equation517SubsetLocalExactComponentRealization
    (N ell : ℕ) (parameters : Definition57Parameters)
    (active : Definition51ParticleSubset N) :
    Definition510Equation517SubsetLocalComponentRealizationPredicate
      N ell parameters active :=
  fun ambient component child =>
    ∃ restriction : ComponentRestrictionRealization
        ambient.molecule.data child.data {component},
      ∀ line, (child.particleLabel (restriction.lineEquiv line)).1 =
        ambient.molecule.labels line.1

/-- Any child realizing an ambient component through a component
restriction with matching labels has exactly the ambient labels of the
restricted lines as its particle set. -/
theorem definition55ExactComponentRealization_particleSet_eq
    {N ell : ℕ} {ambientData : Definition53OneLayerCMolecule N ell}
    {component : ambientData.data.incidence.MoleculeComponent}
    {child : Definition53OneLayerCMolecule N ell}
    (restriction : ComponentRestrictionRealization
      ambientData.data child.data {component})
    (hlabel : ∀ line, child.particleLabel (restriction.lineEquiv line) =
      ambientData.particleLabel line.1) :
    child.particleSet =
      Finset.image
        (fun line : child.data.incidence.Line =>
          ambientData.particleLabel (restriction.lineEquiv.symm line).1)
        Finset.univ := by
  ext label
  constructor
  · intro hmem
    refine Finset.mem_image.mpr
      ⟨child.lineLabelEquiv.symm ⟨label, hmem⟩, Finset.mem_univ _, ?_⟩
    rw [← hlabel (restriction.lineEquiv.symm
      (child.lineLabelEquiv.symm ⟨label, hmem⟩))]
    rw [Equiv.apply_symm_apply]
    show (child.lineLabelEquiv
      (child.lineLabelEquiv.symm ⟨label, hmem⟩)).1 = label
    rw [Equiv.apply_symm_apply]
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨line, -, rfl⟩
    rw [← hlabel (restriction.lineEquiv.symm line)]
    rw [Equiv.apply_symm_apply]
    exact child.particleLabel_mem line

/-- At the canonical predicate, every component of an indexed family has
its particle set determined by the ambient component partition. -/
theorem Definition55IndexedComponentFamily.particleSet_pinned
    {N ell k : ℕ}
    {ambient : Definition55FullOneLayerCMolecule N ell}
    (family : Definition55IndexedComponentFamily (k := k)
      (Definition55ExactComponentRealization N ell) ambient)
    (index : Definition55ComponentLabel k) :
    ∃ restriction : ComponentRestrictionRealization
        ambient.1.data (family.component index).data
        {family.componentEquiv index},
      (family.component index).particleSet =
        Finset.image
          (fun line : (family.component index).data.incidence.Line =>
            ambient.1.particleLabel (restriction.lineEquiv.symm line).1)
          Finset.univ := by
  rcases family.realizesComponent index with ⟨restriction, hlabel⟩
  exact ⟨restriction,
    definition55ExactComponentRealization_particleSet_eq restriction hlabel⟩

end

end Boltzmann.HardSphere
