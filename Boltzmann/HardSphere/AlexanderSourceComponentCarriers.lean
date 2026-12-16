module

public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Literal deleted clusters and collision-graph components

The component of a particle line in the collision-only graph is precisely
its all-O-deleted cluster. Both maps descend from actual incidence
connectivity, not from cardinalities. The inverse reads the line owner of
a representative raw edge, so isolated empty lines remain represented.

The resulting fiber equivalences retain each literal line and C-atom.
O-atoms are allowed: their two serial branches are not joined by an edge
of the collision graph. The line-path and both two-port laws remain
explicit. This module makes no claim about bond-based recollision ranks.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule.RawIncidence

open Boltzmann.Combinatorics

variable (M : RawIncidence) (hpath : M.LinePathWellFormed)
  (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)

/-- The collision-only line graph's actual component quotient is equivalent
to the all-O-deleted raw-edge quotient, including atom-free lines. -/
def alexanderCComponentEquivDeletedCluster :
    (M.cCollisionLineGraph hbottom).Component ≃ M.DeletedCluster where
  toFun := Quotient.lift (M.deletedClusterOfLine hpath.lineEnds) fun first second same =>
    M.deletedClusterOfEdge_eq_of_sameComponent_cCollision hpath hbottom same
      (hpath.lineEnds.bottomEndOf first).1 (hpath.lineEnds.bottomEndOf second).1
      (hpath.lineEnds.lineOfEdge_bottomEndOf first)
      (hpath.lineEnds.lineOfEdge_bottomEndOf second)
  invFun := Quotient.lift
    (fun edge => (M.cCollisionLineGraph hbottom).componentOf (M.lineOfEdge edge))
    fun _ _ same =>
      ((M.cCollisionLineGraph hbottom).componentOf_eq_iff _ _).mpr
        (M.sameComponent_cCollision_of_sameDeletedCluster hpath htop hbottom same)
  left_inv component := by
    refine Quotient.inductionOn component ?_
    intro line
    change (M.cCollisionLineGraph hbottom).componentOf
      (M.lineOfEdge (hpath.lineEnds.bottomEndOf line).1) =
        (M.cCollisionLineGraph hbottom).componentOf line
    rw [hpath.lineEnds.lineOfEdge_bottomEndOf]
  right_inv cluster := by
    refine Quotient.inductionOn cluster ?_
    intro edge
    change M.deletedClusterOfEdge
      (hpath.lineEnds.bottomEndOf (M.lineOfEdge edge)).1 = M.deletedClusterOfEdge edge
    exact M.deletedClusterOfEdge_eq_of_lineOfEdge_eq hpath
      (hpath.lineEnds.lineOfEdge_bottomEndOf (M.lineOfEdge edge))

/-- The quotient equivalence sends each actual line component to that
same line's deleted-cluster owner. -/
theorem alexanderCComponentEquivDeletedCluster_componentOf (line : M.Line) :
    M.alexanderCComponentEquivDeletedCluster hpath htop hbottom
        ((M.cCollisionLineGraph hbottom).componentOf line) =
      M.deletedClusterOfLine hpath.lineEnds line := rfl

/-- The inverse quotient map retains the line owner of every raw edge,
whether or not the edge has an incident atom. -/
theorem alexanderCComponentEquivDeletedCluster_symm_deletedClusterOfEdge (edge : M.Edge) :
    (M.alexanderCComponentEquivDeletedCluster hpath htop hbottom).symm
        (M.deletedClusterOfEdge edge) =
      (M.cCollisionLineGraph hbottom).componentOf (M.lineOfEdge edge) := rfl

/-- The component of a literal C-atom edge corresponds to that same
collision's deleted-cluster owner, independently of an endpoint choice. -/
theorem alexanderCComponentEquivDeletedCluster_edgeComponent (atom : M.CAtom) :
    M.alexanderCComponentEquivDeletedCluster hpath htop hbottom
        ((M.cCollisionLineGraph hbottom).edgeComponent atom) =
      M.deletedClusterOfCAtom hbottom atom := by
  let graph := M.cCollisionLineGraph hbottom
  let edge := M.portEdge (M.bottomPortPair hbottom atom.1).first
  have endpoint : M.lineOfEdge edge ∈ graph.endpoints atom := Sym2.mem_mk_left _ _
  have component : graph.edgeComponent atom = graph.componentOf (M.lineOfEdge edge) :=
    graph.componentOf_eq_of_mem_endpoints (graph.edgeVertex_mem atom) endpoint
  rw [component, M.alexanderCComponentEquivDeletedCluster_componentOf]
  change M.deletedClusterOfEdge (hpath.lineEnds.bottomEndOf (M.lineOfEdge edge)).1 =
    M.deletedClusterOfEdge edge
  exact M.deletedClusterOfEdge_eq_of_lineOfEdge_eq hpath
    (hpath.lineEnds.lineOfEdge_bottomEndOf (M.lineOfEdge edge))

/-- Literal lines in one deleted cluster are exactly the vertices of the
corresponding collision-graph component. -/
def alexanderDeletedClusterLineEquivComponentVertex (cluster : M.DeletedCluster) :
    DeletedClusterLine M hpath.lineEnds cluster ≃
      (M.cCollisionLineGraph hbottom).ComponentVertex
        ((M.alexanderCComponentEquivDeletedCluster hpath htop hbottom).symm cluster) :=
  Equiv.subtypeEquivRight fun line => by
    constructor
    · intro owner
      apply (M.alexanderCComponentEquivDeletedCluster hpath htop hbottom).injective
      rw [M.alexanderCComponentEquivDeletedCluster_componentOf, Equiv.apply_symm_apply]
      exact owner
    · intro component
      rw [← M.alexanderCComponentEquivDeletedCluster_componentOf hpath htop hbottom line,
        component, Equiv.apply_symm_apply]

/-- The line-fiber equivalence preserves the actual line identity. -/
theorem alexanderDeletedClusterLineEquivComponentVertex_val
    (cluster : M.DeletedCluster) (line : DeletedClusterLine M hpath.lineEnds cluster) :
    (M.alexanderDeletedClusterLineEquivComponentVertex hpath htop hbottom cluster line).1 =
      line.1 := rfl

/-- A C-atom belongs to the exact deleted-cluster carrier if and only if
its literal collision-graph edge lies in the corresponding component. -/
theorem alexanderDeletedClusterCAtom_iff_edgeInComponent
    (cluster : M.DeletedCluster) (atom : M.CAtom) :
    (∃ (edge : M.Edge) (side : Side), M.deletedClusterOfEdge edge = cluster ∧
      M.EdgeAtAtomOnSide atom.1 side edge) ↔
    (M.cCollisionLineGraph hbottom).EdgeInComponent
      ((M.alexanderCComponentEquivDeletedCluster hpath htop hbottom).symm cluster) atom := by
  rw [(M.cCollisionLineGraph hbottom).edgeInComponent_iff]
  constructor
  · rintro ⟨edge, side, owner, incident⟩
    apply (M.alexanderCComponentEquivDeletedCluster hpath htop hbottom).injective
    rw [M.alexanderCComponentEquivDeletedCluster_edgeComponent, Equiv.apply_symm_apply]
    exact (M.deletedClusterOfCAtom_eq hbottom atom incident).symm.trans owner
  · intro component
    have owner : M.deletedClusterOfCAtom hbottom atom = cluster := by
      rw [← M.alexanderCComponentEquivDeletedCluster_edgeComponent hpath htop hbottom atom,
        component, Equiv.apply_symm_apply]
    exact ⟨M.portEdge (M.bottomPortPair hbottom atom.1).first, .bottom, owner,
      ⟨(M.bottomPortPair hbottom atom.1).first, BottomPortPair.first_mem _, rfl⟩⟩

/-- The retained C-atom fiber and the collision-graph component-edge fiber
have exactly the same individual collision identities. -/
def alexanderDeletedClusterCAtomEquivComponentEdge (cluster : M.DeletedCluster) :
    DeletedClusterCAtom M cluster ≃
      (M.cCollisionLineGraph hbottom).ComponentEdge
        ((M.alexanderCComponentEquivDeletedCluster hpath htop hbottom).symm cluster) :=
  Equiv.subtypeEquivRight fun atom =>
    M.alexanderDeletedClusterCAtom_iff_edgeInComponent hpath htop hbottom cluster atom

/-- The C-atom fiber equivalence preserves each collision identity; repeated
unordered particle pairs do not collapse edge identities. -/
theorem alexanderDeletedClusterCAtomEquivComponentEdge_val
    (cluster : M.DeletedCluster) (atom : DeletedClusterCAtom M cluster) :
    (M.alexanderDeletedClusterCAtomEquivComponentEdge hpath htop hbottom cluster atom).1 =
      atom.1 := rfl

/-- The two fiber-count equalities are consequences of genuine identity-
preserving equivalences, not premises used to construct them. -/
theorem alexanderDeletedCluster_component_counts (cluster : M.DeletedCluster) :
    Fintype.card (DeletedClusterLine M hpath.lineEnds cluster) =
        Fintype.card ((M.cCollisionLineGraph hbottom).ComponentVertex
          ((M.alexanderCComponentEquivDeletedCluster hpath htop hbottom).symm cluster)) ∧
      Fintype.card (DeletedClusterCAtom M cluster) =
        Fintype.card ((M.cCollisionLineGraph hbottom).ComponentEdge
          ((M.alexanderCComponentEquivDeletedCluster hpath htop hbottom).symm cluster)) :=
  ⟨Fintype.card_congr
      (M.alexanderDeletedClusterLineEquivComponentVertex hpath htop hbottom cluster),
    Fintype.card_congr
      (M.alexanderDeletedClusterCAtomEquivComponentEdge hpath htop hbottom cluster)⟩

end Boltzmann.Molecule.RawIncidence
