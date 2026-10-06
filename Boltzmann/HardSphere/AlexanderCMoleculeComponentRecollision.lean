module

public import Boltzmann.HardSphere.AlexanderComponentRestrictionBondGraph
public import Boltzmann.HardSphere.AlexanderRawBondLineRank
public import Boltzmann.HardSphere.AlexanderCMoleculeCollisionGraph

/-!
# Literal recollision excess of a complete C-molecule component

Restrict to the selected complete component using the already constructed
canonical realization. Its actual bond graph is the induced source bond
graph. Its line components are equivalent to the singleton selected source
component, and its atoms and lines are the literal retained carriers.
The raw bond/line rank equality therefore gives atoms minus lines plus one.

No connectedness or cardinality premise replaces any of these maps. An
atom-free component is included: its one isolated particle line contributes
zero recollision excess. This is a combinatorial source identity, not an
existence theorem for physical trajectories or prescribed histories.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics
open Classical

/-- Complete-component restriction preserves the actual C-atom predicate. -/
theorem ComponentRestrictionRealization.alexander_isCMolecule
    {source target : MoleculeData}
    {components : Finset source.incidence.MoleculeComponent}
    (realization : ComponentRestrictionRealization source target components)
    (hC : source.incidence.IsCMolecule) : target.incidence.IsCMolecule := by
  intro atom
  have kind := realization.atomKind_map (realization.atomEquiv.symm atom)
  rw [realization.atomEquiv.apply_symm_apply] at kind
  exact kind.trans (hC _)

namespace MoleculeData

/-- A singleton complete-component restriction retains exactly its source
component's actual atoms. -/
theorem alexander_atomsInMoleculeComponents_singleton (data : MoleculeData)
    (component : data.incidence.MoleculeComponent) :
    data.atomsInMoleculeComponents {component} =
      data.incidence.moleculeComponentAtoms component := by
  ext atom
  simp only [mem_atomsInMoleculeComponents_iff, AtomInMoleculeComponents,
    EdgeInMoleculeComponents, Finset.mem_singleton,
    RawIncidence.mem_moleculeComponentAtoms]

/-- A singleton complete-component restriction retains exactly its source
component's actual particle lines, including an isolated empty line. -/
theorem alexander_linesInMoleculeComponents_singleton (data : MoleculeData)
    (ends : data.incidence.LineEndWellFormed)
    (component : data.incidence.MoleculeComponent) :
    data.linesInMoleculeComponents ends {component} =
      data.incidence.moleculeComponentLines ends component := by
  ext line
  simp only [mem_linesInMoleculeComponents_iff, LineInMoleculeComponents,
    Finset.mem_singleton, RawIncidence.mem_moleculeComponentLines]

/-- The exact Definition 3.13 bond recollision number of a complete
C-molecule component is its literal atom count minus particle-line count
plus one. All component and carrier counts follow actual equivalences. -/
theorem alexander_moleculeComponentRecollisionNumber_eq_atom_sub_line_add_one
    (data : MoleculeData) (wf : data.WellFormed)
    (hC : data.incidence.IsCMolecule) (component : data.incidence.MoleculeComponent) :
    data.incidence.moleculeComponentRecollisionNumber wf.bondOrientation component =
      (data.incidence.moleculeComponentAtomNumber component : ℤ) -
        (data.incidence.moleculeComponentParticleLineNumber
          wf.lineEndWellFormed component : ℤ) + 1 := by
  let target := componentRestrictionData data wf {component}
  let realization : ComponentRestrictionRealization data target {component} :=
    ComponentRestrictionConstruction.canonicalComponentRestrictionRealization wf {component}
  let twf := realization.targetWellFormed
  have targetC := realization.alexander_isCMolecule hC
  let componentEquiv :=
    (targetC.alexanderLineComponentEquivMoleculeComponent twf.linePathWellFormed
      twf.atomsHaveTwoTopPorts twf.atomsHaveTwoBottomPorts).trans
        realization.moleculeComponentEquivSelectedSource
  have componentCount :
      Fintype.card (target.incidence.lineCollisionGraph twf.atomsHaveTwoBottomPorts).Component =
        1 := by
    simpa only [Fintype.card_coe, Finset.card_singleton] using
      Fintype.card_congr componentEquiv
  have atomCount : Fintype.card target.incidence.Atom =
      data.incidence.moleculeComponentAtomNumber component := by
    simpa only [ComponentRestrictionAtom, Fintype.card_coe,
      data.alexander_atomsInMoleculeComponents_singleton,
      RawIncidence.moleculeComponentAtomNumber] using
        (Fintype.card_congr realization.atomEquiv).symm
  have lineCount : Fintype.card target.incidence.Line =
      data.incidence.moleculeComponentParticleLineNumber wf.lineEndWellFormed component := by
    simpa only [ComponentRestrictionLine, Fintype.card_coe,
      data.alexander_linesInMoleculeComponents_singleton,
      RawIncidence.moleculeComponentParticleLineNumber] using
        (Fintype.card_congr realization.lineEquiv).symm
  have rank := realization.alexander_recollisionNumber_eq_targetBondRank
  rw [data.alexander_atomsInMoleculeComponents_singleton] at rank
  change data.incidence.recollisionNumber wf.bondOrientation
      (data.incidence.moleculeComponentAtoms component) = _
  rw [rank, target.incidence.alexander_circuitRank_atomBond_eq_lineCollision
    twf.linePathWellFormed twf.atomsHaveTwoTopPorts twf.atomsHaveTwoBottomPorts]
  change (Fintype.card target.incidence.Atom : ℤ) - Fintype.card target.incidence.Line +
    Fintype.card (target.incidence.lineCollisionGraph twf.atomsHaveTwoBottomPorts).Component = _
  rw [atomCount, lineCount, componentCount]
  rfl

end MoleculeData
end Boltzmann.Molecule
