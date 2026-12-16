module

public import Boltzmann.HardSphere.Proposition72ActualForestPorts
public import Boltzmann.HardSphere.Proposition72DecoratedPortTransport

/-!
# The actual decorated decoder preserves selected-edge port incidence

Source: Proposition 7.2, proof part 2. At the ranked parent, the decoded
child slot recovers the original edge's original port. At the ranked child,
the actual incoming marker recovers the same original decoded edge. These
two cases cover every original port of every selected forest edge. The
original side arity then proves the reverse incidence implication too.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- The original raw port identity determines its layer-owned port record. -/
theorem proposition72LayerPort_raw_injective (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Function.Injective (fun port : Proposition72LayerPort M layer => port.2.1) := by
  rintro ⟨firstAtom, first⟩ ⟨secondAtom, second⟩ same
  have atoms : firstAtom = secondAtom := by
    apply Subtype.ext
    exact ((M.data.incidence.mem_portsAtAtom _ _).mp first.2).symm.trans
      ((congrArg M.data.incidence.portAtom same).trans
        ((M.data.incidence.mem_portsAtAtom _ _).mp second.2))
  subst secondAtom
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext same))

variable (M N : LabeledMolecule)
variable (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
variable (same : proposition72ActualDecoratedLayerForestCode M layerM =
  proposition72ActualDecoratedLayerForestCode N layerN)

private abbrev decoded := (proposition72ActualDecoratedLayerForestIsoOfCodeEq M N layerM layerN same).1

private theorem decoded_parent (edge : Proposition72LayerForestEdge M layerM) :
    (proposition72LayerForestOrientation N layerN).edgeParent
        ((decoded M N layerM layerN same).edgeEquiv edge) =
      (decoded M N layerM layerN same).vertexEquiv
        ((proposition72LayerForestOrientation M layerM).edgeParent edge) :=
  (proposition72LayerForestOrientation M layerM).coloredIsoOfCodeEq_parent
    (proposition72LayerForestOrientation N layerN)
    (proposition72LayerForestChildSlots M layerM) (proposition72LayerForestChildSlots N layerN)
    Proposition72AtomDecoration (proposition72ActualAtomDecoration M layerM)
    (proposition72ActualAtomDecoration N layerN) same edge

private theorem decoded_child (edge : Proposition72LayerForestEdge M layerM) :
    (proposition72LayerForestOrientation N layerN).edgeChild
        ((decoded M N layerM layerN same).edgeEquiv edge) =
      (decoded M N layerM layerN same).vertexEquiv
        ((proposition72LayerForestOrientation M layerM).edgeChild edge) :=
  (proposition72LayerForestOrientation M layerM).coloredIsoOfCodeEq_child
    (proposition72LayerForestOrientation N layerN)
    (proposition72LayerForestChildSlots M layerM) (proposition72LayerForestChildSlots N layerN)
    Proposition72AtomDecoration (proposition72ActualAtomDecoration M layerM)
    (proposition72ActualAtomDecoration N layerN) same edge

/-- The produced port equivalence preserves the precise local slot. -/
theorem proposition72DecoratedLayerPortEquiv_slot (port : Proposition72LayerPort M layerM) :
    proposition72AtomPortEquiv N
        (proposition72DecoratedLayerPortEquiv M N layerM layerN same port).1.1
        (proposition72DecoratedLayerPortEquiv M N layerM layerN same port).2 =
      proposition72AtomPortEquiv M port.1.1 port.2 :=
  (proposition72AtomPortEquiv N ((decoded M N layerM layerN same).vertexEquiv port.1).1).apply_symm_apply _

/-- The actual source parent-slot port maps to the actual target
parent-slot port of the recovered original edge. -/
theorem proposition72DecoratedLayerPortEquiv_parentPort (edge : Proposition72LayerForestEdge M layerM) :
    proposition72DecoratedLayerPortEquiv M N layerM layerN same
        (proposition72ForestParentPort M layerM edge) =
      proposition72ForestParentPort N layerN ((decoded M N layerM layerN same).edgeEquiv edge) := by
  apply (proposition72LayerPortCoordinates N layerN).injective
  apply Prod.ext
  · change proposition72ActualLayerShapeNodeEquiv N layerN
        ((decoded M N layerM layerN same).vertexEquiv
          ((proposition72LayerForestOrientation M layerM).edgeParent edge)) =
      proposition72ActualLayerShapeNodeEquiv N layerN
        ((proposition72LayerForestOrientation N layerN).edgeParent
          ((decoded M N layerM layerN same).edgeEquiv edge))
    rw [decoded_parent]
  · change proposition72AtomPortEquiv N
        (proposition72DecoratedLayerPortEquiv M N layerM layerN same
          (proposition72ForestParentPort M layerM edge)).1.1
        (proposition72DecoratedLayerPortEquiv M N layerM layerN same
          (proposition72ForestParentPort M layerM edge)).2 =
      proposition72AtomPortEquiv N
        (proposition72ForestParentPort N layerN ((decoded M N layerM layerN same).edgeEquiv edge)).1.1
        (proposition72ForestParentPort N layerN ((decoded M N layerM layerN same).edgeEquiv edge)).2
    rw [proposition72DecoratedLayerPortEquiv_slot,
      proposition72ForestParentPort_slot, proposition72ForestParentPort_slot]
    exact ((proposition72LayerForestOrientation M layerM).coloredIsoOfCodeEq_childSlot
      (proposition72LayerForestOrientation N layerN)
      (proposition72LayerForestChildSlots M layerM) (proposition72LayerForestChildSlots N layerN)
      Proposition72AtomDecoration (proposition72ActualAtomDecoration M layerM)
      (proposition72ActualAtomDecoration N layerN) same edge).symm

/-- The original incoming marker maps a child's original port onto the
same decoded original edge, using uniqueness of the actual incoming edge. -/
theorem proposition72DecoratedIncomingForestPort_edge
    (edge : Proposition72LayerForestEdge M layerM) (port : Proposition72LayerPort M layerM)
    (atChild : (proposition72LayerForestOrientation M layerM).edgeChild edge = port.1)
    (onEdge : M.data.incidence.portEdge port.2.1 = edge.1.1.1) :
    N.data.incidence.portEdge (proposition72DecoratedLayerPortEquiv M N layerM layerN same port).2.1 =
      ((decoded M N layerM layerN same).edgeEquiv edge).1.1.1 := by
  let slot := proposition72AtomPortEquiv M port.1.1 port.2
  have sourceMark : (proposition72ActualAtomDecoration M layerM port.1).2.2.2.1 slot = true := by
    apply (proposition72ActualAtomDecoration_incoming M layerM port.1 slot).mpr
    refine ⟨edge, atChild, ?_⟩
    simpa only [slot, proposition72AtomPort_readback] using onEdge
  have equal := congrFun
    (congrArg (fun decoration : Proposition72AtomDecoration => decoration.2.2.2.1)
      ((proposition72ActualDecoratedLayerForestIsoOfCodeEq M N layerM layerN same).2 port.1)) slot
  obtain ⟨target, child, incidence⟩ :=
    (proposition72ActualAtomDecoration_incoming N layerN
      ((decoded M N layerM layerN same).vertexEquiv port.1) slot).mp (equal.trans sourceMark)
  have targetSame : target = (decoded M N layerM layerN same).edgeEquiv edge :=
    (proposition72LayerForestOrientation N layerN).edgeChild_injective
      (child.trans ((congrArg (decoded M N layerM layerN same).vertexEquiv atChild).symm.trans
        (decoded_child M N layerM layerN same edge).symm))
  rw [proposition72DecoratedLayerPortEquiv_port]
  exact incidence.trans (congrArg (fun target : Proposition72LayerForestEdge N layerN => target.1.1.1) targetSame)

/-- Every original port on a selected forest edge maps to exactly that
edge's recovered original identity, covering both ranked endpoint cases. -/
theorem proposition72DecoratedForestPort_edge
    (edge : Proposition72LayerForestEdge M layerM) (port : Proposition72LayerPort M layerM)
    (onEdge : M.data.incidence.portEdge port.2.1 = edge.1.1.1) :
    N.data.incidence.portEdge (proposition72DecoratedLayerPortEquiv M N layerM layerN same port).2.1 =
      ((decoded M N layerM layerN same).edgeEquiv edge).1.1.1 := by
  rcases proposition72ForestPort_endpoint M layerM edge port onEdge with parent | child
  · rw [proposition72ForestParentPort_unique M layerM edge port parent onEdge,
      proposition72DecoratedLayerPortEquiv_parentPort, proposition72ForestParentPort_edge]
  · exact proposition72DecoratedIncomingForestPort_edge M N layerM layerN same edge port child.symm onEdge

/-- Exact selected-edge port incidence in both directions. The reverse
direction uses original side-port uniqueness and the full port equivalence. -/
theorem proposition72DecoratedForestPort_edge_iff
    (edge : Proposition72LayerForestEdge M layerM) (port : Proposition72LayerPort M layerM) :
    N.data.incidence.portEdge (proposition72DecoratedLayerPortEquiv M N layerM layerN same port).2.1 =
        ((decoded M N layerM layerN same).edgeEquiv edge).1.1.1 ↔
      M.data.incidence.portEdge port.2.1 = edge.1.1.1 := by
  constructor
  · intro targetEdge
    let original := proposition72LayerBondPort M layerM edge.1 (M.data.incidence.portSide port.2.1)
    have originalEdge : M.data.incidence.portEdge original.2.1 = edge.1.1.1 :=
      proposition72LayerBondPort_edge M layerM edge.1 _
    have targetOriginalEdge := proposition72DecoratedForestPort_edge M N layerM layerN same edge original originalEdge
    have sameSide : N.data.incidence.portSide
        (proposition72DecoratedLayerPortEquiv M N layerM layerN same original).2.1 =
      N.data.incidence.portSide (proposition72DecoratedLayerPortEquiv M N layerM layerN same port).2.1 := by
      rw [proposition72DecoratedLayerPortEquiv_side, proposition72DecoratedLayerPortEquiv_side]
      exact M.wellFormed.bondOrientation.portSide_portOnSide edge.1.1 _
    have rawPorts := N.data.incidence.port_eq_of_portEdge_of_portSide N.wellFormed.linePathWellFormed
      targetEdge rfl targetOriginalEdge sameSide
    have ports := (proposition72DecoratedLayerPortEquiv M N layerM layerN same).injective
      (proposition72LayerPort_raw_injective N layerN rawPorts)
    exact (congrArg (fun port : Proposition72LayerPort M layerM => M.data.incidence.portEdge port.2.1) ports).trans originalEdge
  · exact proposition72DecoratedForestPort_edge M N layerM layerN same edge port

end
end Boltzmann.HardSphere
