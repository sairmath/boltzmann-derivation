module

public import Boltzmann.HardSphere.ClusterExpansionCanonicalComponentMolecule

/-!
# The canonical indexed component family

The canonical component molecules of a full one-layer C-molecule assemble
into a concrete indexed component family at the canonical
component-realization predicate: the components are enumerated by their
finite carrier, each index carries its canonical component molecule with
the proved realization and connectedness, the particle sets are nonempty
and pairwise disjoint and cover the full particle set, and the component
count is bounded by the particle count.

This discharges the complete Lemma-5.5 component-family interface at the
canonical predicate, with no boundary: every clause is proved.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Boltzmann.Molecule.ComponentRestrictionConstruction

noncomputable section

variable {N ell : ℕ}

/-- Membership in the canonical component molecule's particle set is
exactly carrying a line of the selected ambient component. -/
theorem mem_definition55CanonicalComponentMolecule_particleSet
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (component : ambient.1.data.incidence.MoleculeComponent)
    (label : Definition46ParticleLabel N) :
    label ∈ (definition55CanonicalComponentMolecule
        ambient component).particleSet ↔
      ∃ line : ambient.1.data.incidence.Line,
        ambient.1.data.incidence.moleculeComponentOfLine
            ambient.1.wellFormed.lineEndWellFormed line = component ∧
          ambient.1.particleLabel line = label := by
  constructor
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨childLine, -, rfl⟩
    refine ⟨((componentRestrictionLineNaming ambient.1.data
      ambient.1.wellFormed {component}).symm childLine).1, ?_, rfl⟩
    have hmemline := ((componentRestrictionLineNaming ambient.1.data
      ambient.1.wellFormed {component}).symm childLine).2
    rw [ambient.1.data.mem_linesInMoleculeComponents_iff] at hmemline
    exact Finset.mem_singleton.mp hmemline
  · rintro ⟨line, hcomponent, rfl⟩
    have hmemline : line ∈ ambient.1.data.linesInMoleculeComponents
        ambient.1.wellFormed.lineEndWellFormed {component} := by
      rw [ambient.1.data.mem_linesInMoleculeComponents_iff]
      show ambient.1.data.incidence.moleculeComponentOfLine
        ambient.1.wellFormed.lineEndWellFormed line ∈ {component}
      rw [hcomponent]
      exact Finset.mem_singleton_self _
    refine Finset.mem_image.mpr
      ⟨componentRestrictionLineNaming ambient.1.data
        ambient.1.wellFormed {component} ⟨line, hmemline⟩,
        Finset.mem_univ _, ?_⟩
    unfold definition55CanonicalComponentLabel
    rw [Equiv.symm_apply_apply]

/-- A line witnessing each ambient component, selected through the
component's representative edge and its retained owner line. -/
def definition55ComponentWitnessLine
    (ambient : Definition55FullOneLayerCMolecule N ell)
    (component : ambient.1.data.incidence.MoleculeComponent) :
    {line : ambient.1.data.incidence.Line //
      ambient.1.data.incidence.moleculeComponentOfLine
        ambient.1.wellFormed.lineEndWellFormed line = component} := by
  classical
  have hrep := Quotient.exists_rep component
  have hmem : Classical.choose hrep ∈
      ambient.1.data.edgesInMoleculeComponents {component} := by
    rw [ambient.1.data.mem_edgesInMoleculeComponents_iff]
    show ambient.1.data.incidence.moleculeComponentOfEdge
      (Classical.choose hrep) ∈ {component}
    rw [show ambient.1.data.incidence.moleculeComponentOfEdge
        (Classical.choose hrep) = component from Classical.choose_spec hrep]
    exact Finset.mem_singleton_self _
  refine ⟨(ComponentRestrictionEdge.line ambient.1.wellFormed
    ⟨Classical.choose hrep, hmem⟩).1, ?_⟩
  have hline := (ComponentRestrictionEdge.line ambient.1.wellFormed
    ⟨Classical.choose hrep, hmem⟩).2
  rw [ambient.1.data.mem_linesInMoleculeComponents_iff] at hline
  exact Finset.mem_singleton.mp hline

/-- The finite carrier of ambient components. -/
@[reducible]
def definition55AmbientComponentFintype
    (ambient : Definition55FullOneLayerCMolecule N ell) :
    Fintype ambient.1.data.incidence.MoleculeComponent :=
  Fintype.ofFinite _

/-- The number of ambient components. -/
def definition55AmbientComponentCount
    (ambient : Definition55FullOneLayerCMolecule N ell) : ℕ :=
  @Fintype.card _ (definition55AmbientComponentFintype ambient)

/-- The canonical enumeration of ambient components by one-based particle
labels. -/
def definition55AmbientComponentEnumeration
    (ambient : Definition55FullOneLayerCMolecule N ell) :
    Definition55ComponentLabel (definition55AmbientComponentCount ambient) ≃
      ambient.1.data.incidence.MoleculeComponent :=
  letI := definition55AmbientComponentFintype ambient
  (definition46ParticleLabelEquivFin
    (definition55AmbientComponentCount ambient)).trans
    (Fintype.equivFin _).symm

/-- The canonical indexed component family: every clause of the Lemma-5.5
component-family interface, proved at the canonical realization
predicate. -/
def definition55CanonicalIndexedComponentFamily
    (ambient : Definition55FullOneLayerCMolecule N ell) :
    Definition55IndexedComponentFamily
      (k := definition55AmbientComponentCount ambient)
      (Definition55ExactComponentRealization N ell) ambient where
  component index := definition55CanonicalComponentMolecule ambient
    (definition55AmbientComponentEnumeration ambient index)
  componentEquiv := definition55AmbientComponentEnumeration ambient
  realizesComponent index :=
    definition55ExactComponentRealization_canonical ambient
      (definition55AmbientComponentEnumeration ambient index)
  component_connected index :=
    definition55CanonicalComponentMolecule_connected ambient
      (definition55AmbientComponentEnumeration ambient index)
  particleSet_nonempty index := by
    refine ⟨ambient.1.particleLabel
      (definition55ComponentWitnessLine ambient
        (definition55AmbientComponentEnumeration ambient index)).1, ?_⟩
    rw [mem_definition55CanonicalComponentMolecule_particleSet]
    exact ⟨(definition55ComponentWitnessLine ambient
      (definition55AmbientComponentEnumeration ambient index)).1,
      (definition55ComponentWitnessLine ambient
        (definition55AmbientComponentEnumeration ambient index)).2, rfl⟩
  particleSets_disjoint first second hne := by
    rw [Finset.disjoint_left]
    intro label hfirst hsecond
    rw [mem_definition55CanonicalComponentMolecule_particleSet]
      at hfirst
    rw [mem_definition55CanonicalComponentMolecule_particleSet]
      at hsecond
    rcases hfirst with ⟨firstLine, hfirstComponent, hfirstLabel⟩
    rcases hsecond with ⟨secondLine, hsecondComponent, hsecondLabel⟩
    have hline : firstLine = secondLine :=
      ambient.1.lineLabelEquiv.injective
        (Subtype.ext (hfirstLabel.trans hsecondLabel.symm))
    apply hne
    apply (definition55AmbientComponentEnumeration ambient).injective
    rw [← hfirstComponent, ← hsecondComponent, hline]
  particleSets_cover := by
    ext label
    constructor
    · intro _
      exact Finset.mem_univ label
    · intro _
      have hfull : label ∈ ambient.1.particleSet := by
        rw [ambient.2]
        exact Finset.mem_univ label
      refine Finset.mem_biUnion.mpr
        ⟨(definition55AmbientComponentEnumeration ambient).symm
          (ambient.1.data.incidence.moleculeComponentOfLine
            ambient.1.wellFormed.lineEndWellFormed
            (ambient.1.lineLabelEquiv.symm ⟨label, hfull⟩)),
          Finset.mem_univ _, ?_⟩
      rw [mem_definition55CanonicalComponentMolecule_particleSet]
      refine ⟨ambient.1.lineLabelEquiv.symm ⟨label, hfull⟩, ?_, ?_⟩
      · rw [Equiv.apply_symm_apply]
      · show (ambient.1.lineLabelEquiv
          (ambient.1.lineLabelEquiv.symm ⟨label, hfull⟩)).1 = label
        rw [Equiv.apply_symm_apply]
  componentCount_le_particleCount := by
    letI := definition55AmbientComponentFintype ambient
    have hinjective : Function.Injective
        (fun component : ambient.1.data.incidence.MoleculeComponent =>
          ambient.1.particleLabel
            (definition55ComponentWitnessLine ambient component).1) := by
      intro first second h
      have hline :
          (definition55ComponentWitnessLine ambient first).1 =
            (definition55ComponentWitnessLine ambient second).1 :=
        ambient.1.lineLabelEquiv.injective (Subtype.ext h)
      rw [← (definition55ComponentWitnessLine ambient first).2,
        ← (definition55ComponentWitnessLine ambient second).2, hline]
    calc definition55AmbientComponentCount ambient
        ≤ Fintype.card (Definition46ParticleLabel N) :=
          Fintype.card_le_of_injective _ hinjective
      _ = N := by
          rw [Fintype.card_congr (definition46ParticleLabelEquivFin N)]
          exact Fintype.card_fin N

end

end Boltzmann.HardSphere
