module

public import Boltzmann.HardSphere.AlexanderCMoleculeComponentRecollision
public import Boltzmann.HardSphere.AlexanderClusterGraphTransport

/-!
# Exact source component predicates and the collision graph

Complete molecule components retain isolated particle lines. Their literal
line and atom fibers are the vertex and edge fibers of the actual collision
graph. The previously proved bond-rank identity therefore identifies the
source integer recollision number with the graph excess.

Both branches of the EXISTING Definition 4.3 particle-line-count gate then
agree with the graph gate. No component equality or count is an extra
premise. The printed atom-count alternative is not identified with this
particle-count statement. No physical reduction existence is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Classical

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.HardSphere Boltzmann.Combinatorics

variable (M : RawIncidence) (hpath : M.LinePathWellFormed)
  (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
  (hC : M.IsCMolecule)

include htop hC

/-- The source component line set is literally the collision graph's
particle set, including the singleton of an atom-free line. -/
theorem alexander_componentLines_eq_clusterParticles (line : M.Line) :
    M.moleculeComponentLines hpath.lineEnds
        (M.moleculeComponentOfLine hpath.lineEnds line) =
      alexanderClusterParticles (M.lineCollisionGraph hbottom) line := by
  ext candidate
  simp only [mem_moleculeComponentLines, alexanderClusterParticles,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact (hC.alexanderLineComponent_eq_iff hpath htop hbottom candidate line).symm

/-- Literal atoms in a complete molecule component are exactly its graph
collision identities. Parallel pair events are not identified. -/
theorem alexander_componentAtoms_eq_clusterCollisions (line : M.Line) :
    M.moleculeComponentAtoms (M.moleculeComponentOfLine hpath.lineEnds line) =
      alexanderClusterCollisions (M.lineCollisionGraph hbottom) line := by
  ext atom
  simp only [mem_moleculeComponentAtoms, alexanderClusterCollisions,
    Finset.mem_filter, Finset.mem_univ, true_and]
  let edge := M.portEdge (M.bottomPortPair hbottom atom).first
  have incident : M.EdgeAtAtomOnSide atom .bottom edge :=
    ⟨(M.bottomPortPair hbottom atom).first, BottomPortPair.first_mem _, rfl⟩
  have endpoint : M.lineOfEdge edge ∈ (M.lineCollisionGraph hbottom).endpoints atom :=
    Sym2.mem_mk_left _ _
  have component : (M.lineCollisionGraph hbottom).edgeComponent atom =
      (M.lineCollisionGraph hbottom).componentOf (M.lineOfEdge edge) :=
    (M.lineCollisionGraph hbottom).componentOf_eq_of_mem_endpoints
      ((M.lineCollisionGraph hbottom).edgeVertex_mem atom) endpoint
  rw [component, hC.alexanderLineComponent_eq_iff hpath htop hbottom]
  have owner := M.moleculeComponentOfEdge_eq_componentOfLine_of_owner hpath
    (M.lineOfEdge edge) edge rfl
  constructor
  · rintro ⟨other, side, otherOwner, otherIncident⟩
    rw [← owner]
    exact ((M.moleculeComponentOfEdge_eq_iff edge other).mpr
      (Relation.EqvGen.rel _ _ ⟨atom, .bottom, side, incident, otherIncident⟩)).trans otherOwner
  · intro lineOwner
    exact ⟨edge, .bottom, owner.trans lineOwner, incident⟩

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.HardSphere

/-- Source bond recollision is the actual collision-graph excess at the
same complete component, derived from the two literal fiber equalities. -/
theorem alexander_componentRecollision_eq_clusterExcess
    (data : MoleculeData) (wf : data.WellFormed) (hC : data.IsCMolecule)
    (line : data.incidence.Line) :
    data.incidence.moleculeComponentRecollisionNumber wf.bondOrientation
        (data.incidence.moleculeComponentOfLine wf.lineEndWellFormed line) =
      alexanderClusterExcess (data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts) line := by
  rw [data.alexander_moleculeComponentRecollisionNumber_eq_atom_sub_line_add_one wf hC]
  unfold RawIncidence.moleculeComponentAtomNumber RawIncidence.moleculeComponentParticleLineNumber
  rw [data.incidence.alexander_componentAtoms_eq_clusterCollisions wf.linePathWellFormed
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts hC]
  rw [data.incidence.alexander_componentLines_eq_clusterParticles wf.linePathWellFormed
    wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts hC]
  rfl

end Boltzmann.Molecule.MoleculeData

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

/-- Both source particle-count branches, including integer Gamma minus
one, equal the literal graph predicate with physical labels pulled back. -/
theorem Definition43PositiveCMoleculePrefixView.alexander_orderedGate_iff_lineGraph
    {N : ℕ} (view : Definition43PositiveCMoleculePrefixView N)
    (Lambda Gamma : ℕ) (first second : Fin N) :
    Definition43OrderedClusterGate .particleLineCount Lambda Gamma (.positiveLayers view)
        first second ↔
      AlexanderTruncatedGraphGate
        (view.data.incidence.lineCollisionGraph view.wellFormed.atomsHaveTwoBottomPorts)
        Lambda Gamma (view.particleLabelEquiv.symm first) (view.particleLabelEquiv.symm second) := by
  simp only [Definition43OrderedClusterGate, Definition43CMoleculePrefixView.componentOfParticle,
    Definition43CMoleculePrefixView.componentRecollisionNumber,
    definition43ClusterSize, Definition43CMoleculePrefixView.componentParticleLineNumber,
    Definition43SameComponentRecollisionThreshold, Definition43DistinctComponentRecollisionThreshold,
    RawIncidence.moleculeComponentParticleLineNumber, AlexanderTruncatedGraphGate, ne_eq,
    view.data.alexander_componentRecollision_eq_clusterExcess view.wellFormed view.isCMolecule,
    view.data.incidence.alexander_componentLines_eq_clusterParticles view.wellFormed.linePathWellFormed
      view.wellFormed.atomsHaveTwoTopPorts view.wellFormed.atomsHaveTwoBottomPorts view.isCMolecule,
    view.isCMolecule.alexanderLineComponent_eq_iff view.wellFormed.linePathWellFormed
      view.wellFormed.atomsHaveTwoTopPorts view.wellFormed.atomsHaveTwoBottomPorts]
  rfl

/-- Keeping only the C-atom subtype preserves this same source predicate
through the carrier-exact graph isomorphism. -/
theorem Definition43PositiveCMoleculePrefixView.alexander_orderedGate_iff_cGraph
    {N : ℕ} (view : Definition43PositiveCMoleculePrefixView N)
    (Lambda Gamma : ℕ) (first second : Fin N) :
    Definition43OrderedClusterGate .particleLineCount Lambda Gamma (.positiveLayers view)
        first second ↔
      AlexanderTruncatedGraphGate
        (view.data.incidence.cCollisionLineGraph view.wellFormed.atomsHaveTwoBottomPorts)
        Lambda Gamma (view.particleLabelEquiv.symm first) (view.particleLabelEquiv.symm second) :=
  (view.alexander_orderedGate_iff_lineGraph Lambda Gamma first second).trans
    (alexanderTruncatedGraphGate_iff_of_iso
      (view.isCMolecule.alexanderLineCollisionGraphIso view.wellFormed.atomsHaveTwoBottomPorts)
      Lambda Gamma _ _)

end Boltzmann.HardSphere
