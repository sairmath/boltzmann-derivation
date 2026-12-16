module

public import Boltzmann.Molecule.ComponentRestrictionLineGraph
public import Boltzmann.Molecule.ComponentRestrictionCanonicalRealization

/-!
# Original complete-component carriers in the all-atom line graph

Locked source: arXiv:2408.07818v3, Definition 3.6(2) and Definition 4.3,
printed pages 27 and 35. The original atom and particle-line counts remain
distinct. Each is identified with its actual graph-component carrier by an
equivalence preserving original IDs, not by an assumed cardinal equality.

For atoms the canonical singleton restriction supplies the already proved
component-edge equivalence. Its naming and inverse decoding cancel on the
original atom. Lines use the proved equality of complete-component owners
and all-atom line-graph components. Atomless lines and empty atom carriers
are included without a C-only, nonemptiness or restriction-existence premise.
No physical history, oracle, recollision-rank or measurability claim is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section

/-- Singleton whole-component selection has exactly the existing original
component atom finset. This equality needs no well-formedness premise. -/
theorem MoleculeData.atomsInMoleculeComponents_singleton
    (source : MoleculeData) (component : source.incidence.MoleculeComponent) :
    source.atomsInMoleculeComponents {component} =
      source.incidence.moleculeComponentAtoms component := by
  classical
  ext atom
  simp only [source.mem_atomsInMoleculeComponents_iff,
    MoleculeData.AtomInMoleculeComponents, MoleculeData.EdgeInMoleculeComponents,
    Finset.mem_singleton, source.incidence.mem_moleculeComponentAtoms]

namespace MoleculeData.WellFormed

variable {source : MoleculeData} (wellFormed : source.WellFormed)
    (component : source.incidence.MoleculeComponent)

/-- The original particle-line fiber is the literal vertex carrier of the
corresponding all-atom line-graph component. -/
def moleculeComponentLineEquivLineGraphVertex :
    {line // line ∈ source.incidence.moleculeComponentLines
      wellFormed.lineEndWellFormed component} ≃
      (source.incidence.lineCollisionGraph
        wellFormed.atomsHaveTwoBottomPorts).ComponentVertex
        (source.incidence.lineCollisionComponentOfMoleculeComponent
          wellFormed.atomsHaveTwoBottomPorts component) :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun line => by
    rw [source.incidence.mem_moleculeComponentLines]
    exact (source.incidence.componentOf_eq_lineCollisionComponent_iff
      wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
      wellFormed.atomsHaveTwoBottomPorts component line).symm)

/-- The forward vertex reader keeps the same original particle line. -/
theorem moleculeComponentLineEquivLineGraphVertex_apply_val
    (line : {line // line ∈ source.incidence.moleculeComponentLines
      wellFormed.lineEndWellFormed component}) :
    (wellFormed.moleculeComponentLineEquivLineGraphVertex component line).1 =
      line.1 := rfl

/-- The inverse vertex reader also keeps the same original particle line. -/
theorem moleculeComponentLineEquivLineGraphVertex_symm_apply_val
    (line : (source.incidence.lineCollisionGraph
      wellFormed.atomsHaveTwoBottomPorts).ComponentVertex
      (source.incidence.lineCollisionComponentOfMoleculeComponent
        wellFormed.atomsHaveTwoBottomPorts component)) :
    ((wellFormed.moleculeComponentLineEquivLineGraphVertex component).symm line).1 =
      line.1 := rfl

/-- The original atom fiber is the literal edge carrier of the corresponding
all-atom line-graph component, through the actual canonical restriction. -/
def moleculeComponentAtomEquivLineGraphEdge :
    {atom // atom ∈ source.incidence.moleculeComponentAtoms component} ≃
      (source.incidence.lineCollisionGraph
        wellFormed.atomsHaveTwoBottomPorts).ComponentEdge
        (source.incidence.lineCollisionComponentOfMoleculeComponent
          wellFormed.atomsHaveTwoBottomPorts component) := by
  classical
  let restriction := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
    wellFormed {component}
  let retained : {atom // atom ∈ source.incidence.moleculeComponentAtoms component} ≃
      ComponentRestrictionAtom source {component} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun atom => by
      change atom ∈ source.incidence.moleculeComponentAtoms component ↔
        atom ∈ source.atomsInMoleculeComponents {component}
      rw [source.atomsInMoleculeComponents_singleton])
  exact retained.trans (restriction.atomEquiv.trans restriction.atomEquivComponentEdge)

/-- Canonical naming followed by the SAME restriction's decoder recovers
the original atom ID, rather than replacing it by a counted representative. -/
theorem moleculeComponentAtomEquivLineGraphEdge_apply_val
    (atom : {atom // atom ∈ source.incidence.moleculeComponentAtoms component}) :
    (wellFormed.moleculeComponentAtomEquivLineGraphEdge component atom).1 =
      atom.1 := by
  classical
  let restriction := ComponentRestrictionConstruction.canonicalComponentRestrictionRealization
    wellFormed {component}
  let retained : ComponentRestrictionAtom source {component} :=
    ⟨atom.1, by rw [source.atomsInMoleculeComponents_singleton]; exact atom.2⟩
  change (restriction.atomEquiv.symm (restriction.atomEquiv retained)).1 = atom.1
  exact congrArg Subtype.val (restriction.atomEquiv.symm_apply_apply retained)

/-- The inverse component-edge reader recovers the same original atom ID. -/
theorem moleculeComponentAtomEquivLineGraphEdge_symm_apply_val
    (atom : (source.incidence.lineCollisionGraph
      wellFormed.atomsHaveTwoBottomPorts).ComponentEdge
      (source.incidence.lineCollisionComponentOfMoleculeComponent
        wellFormed.atomsHaveTwoBottomPorts component)) :
    ((wellFormed.moleculeComponentAtomEquivLineGraphEdge component).symm atom).1 =
      atom.1 := by
  let comparison := wellFormed.moleculeComponentAtomEquivLineGraphEdge component
  exact (wellFormed.moleculeComponentAtomEquivLineGraphEdge_apply_val component
      (comparison.symm atom)).symm.trans
    (congrArg Subtype.val (comparison.apply_symm_apply atom))

/-- Definition 3.6's particle-line number counts the actual graph vertices,
including an atomless component's original isolated line. -/
theorem moleculeComponentParticleLineNumber_eq_lineGraphComponentVertex_card :
    source.incidence.moleculeComponentParticleLineNumber
        wellFormed.lineEndWellFormed component =
      Fintype.card ((source.incidence.lineCollisionGraph
        wellFormed.atomsHaveTwoBottomPorts).ComponentVertex
        (source.incidence.lineCollisionComponentOfMoleculeComponent
          wellFormed.atomsHaveTwoBottomPorts component)) := by
  classical
  simpa only [RawIncidence.moleculeComponentParticleLineNumber, Fintype.card_coe] using
    Fintype.card_congr (wellFormed.moleculeComponentLineEquivLineGraphVertex component)

/-- Definition 3.6's atom number counts the actual graph edges. This is
separate from the particle-line number and includes the zero-atom case. -/
theorem moleculeComponentAtomNumber_eq_lineGraphComponentEdge_card :
    source.incidence.moleculeComponentAtomNumber component =
      Fintype.card ((source.incidence.lineCollisionGraph
        wellFormed.atomsHaveTwoBottomPorts).ComponentEdge
        (source.incidence.lineCollisionComponentOfMoleculeComponent
          wellFormed.atomsHaveTwoBottomPorts component)) := by
  classical
  simpa only [RawIncidence.moleculeComponentAtomNumber, Fintype.card_coe] using
    Fintype.card_congr (wellFormed.moleculeComponentAtomEquivLineGraphEdge component)

end MoleculeData.WellFormed

end

end Boltzmann.Molecule
