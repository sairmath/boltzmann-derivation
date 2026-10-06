module

public import Boltzmann.HardSphere.AlexanderSourceComponentCarriers

/-!
# The collision graph of an actual C-molecule

When every atom is a C-atom, retaining the collision-atom subtype changes
neither the line vertices nor the actual atom identities of the collision
graph. This carrier-exact graph isomorphism preserves unordered endpoints.

Composing its component equivalence with the genuine deleted-cluster and
complete-component equivalences identifies line-graph components with
complete molecule components. Isolated empty lines are included by the
raw-edge quotient. No cardinality equality constructs any map here, and no
bond-rank comparison is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics

variable {M : RawIncidence}

/-- For an actual C-molecule, the graph on all literal atoms and the graph
on the retained C-atom subtype are carrier-exactly isomorphic. -/
def IsCMolecule.alexanderLineCollisionGraphIso
    (hC : M.IsCMolecule) (hbottom : M.AtomsHaveTwoBottomPorts) :
    FiniteUndirectedMultigraphIso
      (M.lineCollisionGraph hbottom) (M.cCollisionLineGraph hbottom) where
  vertexEquiv := Equiv.refl _
  edgeEquiv :=
    { toFun := fun atom => ⟨atom, hC atom⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  endpoints_map := by
    intro atom
    change M.lineEndpoints hbottom atom = Sym2.map id (M.lineEndpoints hbottom atom)
    simp

/-- The graph isomorphism fixes every individual particle line. -/
theorem IsCMolecule.alexanderLineCollisionGraphIso_vertex
    (hC : M.IsCMolecule) (hbottom : M.AtomsHaveTwoBottomPorts) (line : M.Line) :
    (hC.alexanderLineCollisionGraphIso hbottom).vertexEquiv line = line := rfl

/-- The graph isomorphism retains the literal atom identity, including
distinct collisions between the same unordered pair of lines. -/
theorem IsCMolecule.alexanderLineCollisionGraphIso_edge_val
    (hC : M.IsCMolecule) (hbottom : M.AtomsHaveTwoBottomPorts) (atom : M.Atom) :
    ((hC.alexanderLineCollisionGraphIso hbottom).edgeEquiv atom).1 = atom := rfl

/-- In a C-molecule, complete molecule components and collision-graph
components are genuinely equivalent, including isolated empty lines. -/
def IsCMolecule.alexanderLineComponentEquivMoleculeComponent
    (hC : M.IsCMolecule) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts) :
    (M.lineCollisionGraph hbottom).Component ≃ M.MoleculeComponent :=
  (hC.alexanderLineCollisionGraphIso hbottom).componentEquiv.trans
    ((M.alexanderCComponentEquivDeletedCluster hpath htop hbottom).trans
      hC.deletedClusterEquivMoleculeComponent)

/-- The component equivalence sends a line's graph component to that same
line's complete molecule-component owner. -/
theorem IsCMolecule.alexanderLineComponentEquivMoleculeComponent_componentOf
    (hC : M.IsCMolecule) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts) (line : M.Line) :
    hC.alexanderLineComponentEquivMoleculeComponent hpath htop hbottom
        ((M.lineCollisionGraph hbottom).componentOf line) =
      M.moleculeComponentOfLine hpath.lineEnds line := rfl

/-- The inverse equivalence reads the actual line owner of a raw edge,
without requiring an incident atom or a nonempty bond carrier. -/
theorem IsCMolecule.alexanderLineComponentEquivMoleculeComponent_symm_componentOfEdge
    (hC : M.IsCMolecule) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts) (edge : M.Edge) :
    (hC.alexanderLineComponentEquivMoleculeComponent hpath htop hbottom).symm
        (M.moleculeComponentOfEdge edge) =
      (M.lineCollisionGraph hbottom).componentOf (M.lineOfEdge edge) := rfl

/-- Two lines have the same graph component exactly when they have the
same complete molecule-component owner. -/
theorem IsCMolecule.alexanderLineComponent_eq_iff
    (hC : M.IsCMolecule) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (first second : M.Line) :
    (M.lineCollisionGraph hbottom).componentOf first =
        (M.lineCollisionGraph hbottom).componentOf second ↔
      M.moleculeComponentOfLine hpath.lineEnds first =
        M.moleculeComponentOfLine hpath.lineEnds second := by
  rw [← hC.alexanderLineComponentEquivMoleculeComponent_componentOf hpath htop hbottom first,
    ← hC.alexanderLineComponentEquivMoleculeComponent_componentOf hpath htop hbottom second]
  exact (hC.alexanderLineComponentEquivMoleculeComponent hpath htop hbottom).injective.eq_iff.symm

/-- Complete component ownership is exactly collision-graph connectivity
for C-molecules; this can be applied to a genuine singleton restriction. -/
theorem IsCMolecule.alexanderLineGraph_sameComponent_iff
    (hC : M.IsCMolecule) (hpath : M.LinePathWellFormed)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (first second : M.Line) :
    (M.lineCollisionGraph hbottom).SameComponent first second ↔
      M.moleculeComponentOfLine hpath.lineEnds first =
        M.moleculeComponentOfLine hpath.lineEnds second := by
  rw [← (M.lineCollisionGraph hbottom).componentOf_eq_iff]
  exact hC.alexanderLineComponent_eq_iff hpath htop hbottom first second

end Boltzmann.Molecule.RawIncidence
