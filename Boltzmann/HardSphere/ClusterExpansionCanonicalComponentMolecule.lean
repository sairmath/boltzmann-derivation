module

public import Boltzmann.HardSphere.ClusterExpansionExactComponentRealization
public import Boltzmann.HardSphere.RootedPenroseComponentExtraction
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization

/-!
# The canonical component molecule and its realization inhabitant

For a full one-layer C-molecule and one of its connected components, the
canonical component restriction assembles into a one-layer C-molecule: the
restricted carrier stays a C-molecule because atom kinds transport along
the canonical naming, the layer bounds are unchanged, and the physical
labels of the component's lines supply the particle set and its label
equivalence.

The canonical component molecule is then proved to realize the canonical
component-realization predicate through the canonical restriction
realization.  This is the first complete inhabitant of the Lemma-5.5
component-realization layer: for every ambient component there now exists
a concrete component molecule realizing it.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {N ell : ℕ}

/-- The physical particle label of a restricted line, read through the
canonical naming. -/
def definition55CanonicalComponentLabel
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (component : ambient.1.data.incidence.MoleculeComponent)
    (line : (componentRestrictionData ambient.1.data
      ambient.1.wellFormed {component}).incidence.Line) :
    Definition46ParticleLabel N :=
  ambient.1.particleLabel
    ((componentRestrictionLineNaming ambient.1.data
      ambient.1.wellFormed {component}).symm line).1

/-- The canonical component labels are injective. -/
theorem definition55CanonicalComponentLabel_injective
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (component : ambient.1.data.incidence.MoleculeComponent) :
    Function.Injective
      (definition55CanonicalComponentLabel ambient component) := by
  intro first second h
  have hline :
      ((componentRestrictionLineNaming ambient.1.data
        ambient.1.wellFormed {component}).symm first).1 =
      ((componentRestrictionLineNaming ambient.1.data
        ambient.1.wellFormed {component}).symm second).1 :=
    ambient.1.lineLabelEquiv.injective (Subtype.ext h)
  have hsub := Subtype.ext hline
  exact (componentRestrictionLineNaming ambient.1.data
    ambient.1.wellFormed {component}).symm.injective hsub

/-- The canonical component molecule: the one-layer C-molecule assembled
from the canonical restriction of a full one-layer C-molecule to one of
its connected components. -/
def definition55CanonicalComponentMolecule
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (component : ambient.1.data.incidence.MoleculeComponent) :
    Definition53OneLayerCMolecule N ell where
  data := componentRestrictionData ambient.1.data
    ambient.1.wellFormed {component}
  wellFormed := canonicalRestrictionWellFormed
    ambient.1.wellFormed {component}
  isCMolecule := by
    intro atom
    rcases (componentRestrictionAtomNaming ambient.1.data
      {component}).surjective atom with ⟨preimage, rfl⟩
    exact (atomKind_naming ambient.1.wellFormed {component} preimage).trans
      (ambient.1.isCMolecule preimage.1)
  layer_positive := ambient.1.layer_positive
  lowestLayer_eq := ambient.1.lowestLayer_eq
  highestLayer_eq := ambient.1.highestLayer_eq
  particleSet := Finset.image
    (definition55CanonicalComponentLabel ambient component) Finset.univ
  lineLabelEquiv := Equiv.ofBijective
    (fun line => ⟨definition55CanonicalComponentLabel ambient component line,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    (by
      constructor
      · intro first second h
        have hval := congrArg Subtype.val h
        dsimp only at hval
        exact definition55CanonicalComponentLabel_injective
          ambient component hval
      · rintro ⟨label, hmem⟩
        rcases Finset.mem_image.mp hmem with ⟨line, -, rfl⟩
        exact ⟨line, rfl⟩)

/-- The canonical component molecule realizes the canonical
component-realization predicate through the canonical restriction
realization. -/
theorem definition55ExactComponentRealization_canonical
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (component : ambient.1.data.incidence.MoleculeComponent) :
    Definition55ExactComponentRealization N ell ambient component
      (definition55CanonicalComponentMolecule ambient component) := by
  refine ⟨canonicalComponentRestrictionRealization
    ambient.1.wellFormed {component}, ?_⟩
  intro line
  show ((definition55CanonicalComponentMolecule
      ambient component).lineLabelEquiv
      (componentRestrictionLineNaming ambient.1.data
        ambient.1.wellFormed {component} line)).1 =
    ambient.1.particleLabel line.1
  show definition55CanonicalComponentLabel ambient component
      (componentRestrictionLineNaming ambient.1.data
        ambient.1.wellFormed {component} line) =
    ambient.1.particleLabel line.1
  unfold definition55CanonicalComponentLabel
  rw [Equiv.symm_apply_apply]

/-- The canonical component molecule is connected: through the canonical
restriction realization its component carrier is equivalent to the selected
singleton, so any two edges lie in the same component. -/
theorem definition55CanonicalComponentMolecule_connected
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (component : ambient.1.data.incidence.MoleculeComponent) :
    Definition55MoleculeConnected
      (definition55CanonicalComponentMolecule ambient component) := by
  intro first second
  have equiv :=
    Definition510RetainedDiscardedRestrictionRealization.componentEquivSelectedSource
      (canonicalComponentRestrictionRealization
        ambient.1.wellFormed {component})
  have hcomp :
      (definition55CanonicalComponentMolecule
          ambient component).data.incidence.moleculeComponentOfEdge first =
        (definition55CanonicalComponentMolecule
          ambient component).data.incidence.moleculeComponentOfEdge
          second := by
    apply equiv.injective
    apply Subtype.ext
    have hfirst := (equiv
      ((definition55CanonicalComponentMolecule
        ambient component).data.incidence.moleculeComponentOfEdge
        first)).2
    have hsecond := (equiv
      ((definition55CanonicalComponentMolecule
        ambient component).data.incidence.moleculeComponentOfEdge
        second)).2
    rw [Finset.mem_singleton] at hfirst hsecond
    rw [hfirst, hsecond]
  exact ((definition55CanonicalComponentMolecule
    ambient component).data.incidence.moleculeComponentOfEdge_eq_iff
      first second).mp hcomp

/-- Every component of a full one-layer C-molecule has a realizing
component molecule at the canonical predicate. -/
theorem definition55ExactComponentRealization_surjective
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (component : ambient.1.data.incidence.MoleculeComponent) :
    ∃ child : Definition53OneLayerCMolecule N ell,
      Definition55ExactComponentRealization N ell ambient component child :=
  ⟨definition55CanonicalComponentMolecule ambient component,
    definition55ExactComponentRealization_canonical ambient component⟩

end

end Boltzmann.HardSphere
