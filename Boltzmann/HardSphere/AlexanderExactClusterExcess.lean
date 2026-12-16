module

public import Boltzmann.HardSphere.AlexanderCMoleculeComponentRecollision
public import Boltzmann.HardSphere.AlexanderSourceComponentCarriers
public import Boltzmann.HardSphere.CMoleculeExactClusterRecollision

/-!
# The source exact-cluster recollision number as collision Euler excess

For an actual C-molecule, the source's retained C-atom and particle-line
fibers are the literal atom and line fibers of its complete component.
Their genuine equivalences, together with the exact bond-graph comparison,
transport the component recollision identity to Definition 5.7's public
cluster quantity. The formula includes an isolated empty line: zero
collisions minus one particle plus one is zero.

The same literal fibers identify the collision-only graph component, so its
Euler excess equals the source's bond-based recollision number. No particle
count is substituted for an atom count, and no carrier is constructed from
equality of cardinalities. The C-only and molecule well-formedness hypotheses
remain explicit; no physical trajectory or truncation bound is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

/-- The existing exact C-atom/component-atom equivalence retains the literal
raw atom identity. -/
theorem alexanderExactClusterCAtomEquivComponentAtom_val
    (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    (cluster : Definition57ExactCluster M) (atom : Definition57ExactClusterCAtom M cluster) :
    (definition57ExactClusterCAtomEquivComponentAtom M hC cluster atom).1 = atom.1.1 := rfl

/-- The source's C-atom count agrees with its complete component's atom
count because the actual atom fibers are equivalent. -/
theorem alexanderExactClusterCAtoms_card_eq_componentAtomNumber
    (M : LabeledMolecule) (hC : M.data.IsCMolecule) (cluster : Definition57ExactCluster M) :
    (definition57ExactClusterCAtoms M cluster).card =
      M.data.incidence.moleculeComponentAtomNumber (definition57ExactComponentOfCluster M cluster) := by
  have count := Fintype.card_congr (definition57ExactClusterCAtomEquivComponentAtom M hC cluster)
  simpa only [Definition57ExactClusterCAtom, Fintype.card_coe, RawIncidence.card_atomIn,
    Definition57ExactClusterComponentAtomSet, RawIncidence.moleculeComponentAtomNumber] using count

/-- In a C-molecule, exact cluster line ownership is equivalent to complete
component line ownership, including an atom-free line. -/
theorem alexander_mem_exactClusterLines_iff_mem_componentLines
    (M : LabeledMolecule) (hC : M.data.IsCMolecule)
    (cluster : Definition57ExactCluster M) (line : M.data.incidence.Line) :
    line ∈ definition57ExactClusterLines M cluster ↔
      line ∈ M.data.incidence.moleculeComponentLines M.wellFormed.lineEndWellFormed
        (definition57ExactComponentOfCluster M cluster) := by
  rw [definition57_mem_exactClusterLines_iff, M.data.incidence.mem_moleculeComponentLines]
  change definition57ExactClusterOfLine M line = cluster ↔
    hC.deletedClusterEquivMoleculeComponent (definition57ExactClusterOfLine M line) =
      hC.deletedClusterEquivMoleculeComponent cluster
  exact hC.deletedClusterEquivMoleculeComponent.injective.eq_iff.symm

/-- Exact-cluster and complete-component particle-line fibers have the same
literal line identities. -/
def alexanderExactClusterLineEquivComponentLine
    (M : LabeledMolecule) (hC : M.data.IsCMolecule) (cluster : Definition57ExactCluster M) :
    ↥(definition57ExactClusterLines M cluster) ≃
      ↥(M.data.incidence.moleculeComponentLines M.wellFormed.lineEndWellFormed
        (definition57ExactComponentOfCluster M cluster)) :=
  Equiv.subtypeEquivRight fun line =>
    alexander_mem_exactClusterLines_iff_mem_componentLines M hC cluster line

/-- The line-fiber equivalence is the identity on each literal line. -/
theorem alexanderExactClusterLineEquivComponentLine_val
    (M : LabeledMolecule) (hC : M.data.IsCMolecule) (cluster : Definition57ExactCluster M)
    (line : ↥(definition57ExactClusterLines M cluster)) :
    (alexanderExactClusterLineEquivComponentLine M hC cluster line).1 = line.1 := rfl

/-- The source particle count is the corresponding complete component's
particle-line count, as a consequence of the literal fiber equivalence. -/
theorem alexanderExactClusterParticleNumber_eq_componentParticleLineNumber
    (M : LabeledMolecule) (hC : M.data.IsCMolecule) (cluster : Definition57ExactCluster M) :
    definition57ExactClusterParticleNumber M cluster =
      M.data.incidence.moleculeComponentParticleLineNumber M.wellFormed.lineEndWellFormed
        (definition57ExactComponentOfCluster M cluster) := by
  simpa only [Fintype.card_coe, definition57ExactClusterParticleNumber,
    RawIncidence.moleculeComponentParticleLineNumber] using
    Fintype.card_congr (alexanderExactClusterLineEquivComponentLine M hC cluster)

/-- Definition 5.7's actual bond-based recollision number is the retained
collision count minus the actual particle-line count plus one. -/
theorem alexanderExactClusterRecollisionNumber_eq_collision_sub_particle_add_one
    (M : LabeledMolecule) (hC : M.data.IsCMolecule) (cluster : Definition57ExactCluster M) :
    definition57ExactClusterRecollisionNumber M cluster =
      ((definition57ExactClusterCAtoms M cluster).card : ℤ) -
        (definition57ExactClusterParticleNumber M cluster : ℤ) + 1 := by
  rw [definition57ExactClusterRecollisionNumber_eq_component_of_isCMolecule M hC cluster,
    M.data.alexander_moleculeComponentRecollisionNumber_eq_atom_sub_line_add_one M.wellFormed hC,
    alexanderExactClusterCAtoms_card_eq_componentAtomNumber M hC cluster,
    alexanderExactClusterParticleNumber_eq_componentParticleLineNumber M hC cluster]

/-- The source exact-cluster bond rank equals the corresponding collision-
only line-graph component rank, through identity-preserving cluster fibers.
This includes the isolated-particle component with no collision atoms. -/
theorem alexanderExactClusterRecollisionNumber_eq_cCollisionComponent_circuitRank
    (M : LabeledMolecule) (hC : M.data.IsCMolecule) (cluster : Definition57ExactCluster M) :
    definition57ExactClusterRecollisionNumber M cluster =
      ((M.data.incidence.cCollisionLineGraph M.wellFormed.atomsHaveTwoBottomPorts).componentSubgraph
        ((M.data.incidence.alexanderCComponentEquivDeletedCluster M.wellFormed.linePathWellFormed
          M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts).symm cluster)).circuitRank := by
  let graph := M.data.incidence.cCollisionLineGraph M.wellFormed.atomsHaveTwoBottomPorts
  let component := (M.data.incidence.alexanderCComponentEquivDeletedCluster
    M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
      M.wellFormed.atomsHaveTwoBottomPorts).symm cluster
  let lineFiber : ↥(definition57ExactClusterLines M cluster) ≃
      DeletedClusterLine M.data.incidence M.wellFormed.linePathWellFormed.lineEnds cluster :=
    Equiv.subtypeEquivRight fun line => definition57_mem_exactClusterLines_iff M cluster line
  let atomFiber : Definition57ExactClusterCAtom M cluster ≃
      DeletedClusterCAtom M.data.incidence cluster :=
    Equiv.subtypeEquivRight fun atom => definition57_mem_exactClusterCAtoms_iff M cluster atom
  have lineCount : definition57ExactClusterParticleNumber M cluster =
      Fintype.card (graph.ComponentVertex component) := by
    simpa only [definition57ExactClusterParticleNumber, Fintype.card_coe] using
      Fintype.card_congr (lineFiber.trans
        (M.data.incidence.alexanderDeletedClusterLineEquivComponentVertex
          M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
          M.wellFormed.atomsHaveTwoBottomPorts cluster))
  have atomCount : (definition57ExactClusterCAtoms M cluster).card =
      Fintype.card (graph.ComponentEdge component) := by
    simpa only [Definition57ExactClusterCAtom, Fintype.card_coe] using
      Fintype.card_congr (atomFiber.trans
        (M.data.incidence.alexanderDeletedClusterCAtomEquivComponentEdge
          M.wellFormed.linePathWellFormed M.wellFormed.atomsHaveTwoTopPorts
          M.wellFormed.atomsHaveTwoBottomPorts cluster))
  rw [alexanderExactClusterRecollisionNumber_eq_collision_sub_particle_add_one M hC cluster]
  change ((definition57ExactClusterCAtoms M cluster).card : ℤ) -
    (definition57ExactClusterParticleNumber M cluster : ℤ) + 1 =
      (Fintype.card (graph.ComponentEdge component) : ℤ) -
        (Fintype.card (graph.ComponentVertex component) : ℤ) +
          Fintype.card (graph.componentSubgraph component).Component
  simp only [atomCount, lineCount, graph.card_component_componentSubgraph, Nat.cast_one]

end Boltzmann.HardSphere
