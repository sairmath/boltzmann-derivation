module

public import Boltzmann.HardSphere.Proposition72ExtraCodePortTransport

/-!
# Exact original extra-edge incidence from the complete actual layer code

Source: Proposition 7.2, proof part 2. The extra-word index transport
constructs an equivalence of the literal original complementary bonds.
The two side-port readbacks cover every original port on each such bond.
Original side arity and the produced port equivalence prove the reverse
incidence implication. Parallel edges retain their separate identities.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

/-- All original layer bonds outside the actual selected spanning forest. -/
abbrev Proposition72LayerExtraEdge (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :=
  {bond : M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) //
    bond ∈ Finset.univ \ (M.data.incidence.inducedBondMultigraph
      M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)).spanningForestEdges}

variable (M N : LabeledMolecule)
variable (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
variable (same : proposition72ActualSizedExtraBondCode M layerM =
  proposition72ActualSizedExtraBondCode N layerN)

private abbrev coloredSame := proposition72ExtraCode_colored_eq M N layerM layerN same

/-- Equality of actual complete codes recovers every original extra edge. -/
def proposition72ExtraCodeEdgeEquiv :
    Proposition72LayerExtraEdge M layerM ≃ Proposition72LayerExtraEdge N layerN :=
  (proposition72ActualLayerExtraBondEquiv M layerM).symm.trans
    ((proposition72ExtraCodeIndexEquiv M N layerM layerN same).trans
      (proposition72ActualLayerExtraBondEquiv N layerN))

/-- The recovered edge is precisely the target word entry at the
transported original index. -/
theorem proposition72ExtraCodeEdgeEquiv_index
    (index : Fin (M.layerRecollisionNumber layerM).toNat) :
    proposition72ExtraCodeEdgeEquiv M N layerM layerN same
        (proposition72ActualLayerExtraBondEquiv M layerM index) =
      proposition72ActualLayerExtraBondEquiv N layerN
        (proposition72ExtraCodeIndexEquiv M N layerM layerN same index) := by
  simp only [proposition72ExtraCodeEdgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Each original side port maps to the corresponding original side port
of the recovered extra edge. -/
theorem proposition72ExtraCodeBondPort_map
    (edge : Proposition72LayerExtraEdge M layerM) (side : Side) :
    proposition72DecoratedLayerPortEquiv M N layerM layerN
        (coloredSame M N layerM layerN same)
        (proposition72LayerBondPort M layerM edge.1 side) =
      proposition72LayerBondPort N layerN
        (proposition72ExtraCodeEdgeEquiv M N layerM layerN same edge).1 side := by
  obtain ⟨index, rfl⟩ := (proposition72ActualLayerExtraBondEquiv M layerM).surjective edge
  rw [proposition72ExtraCodeEdgeEquiv_index]
  cases side with
  | bottom => exact (proposition72ExtraCodeWordPorts_map M N layerM layerN same index).1
  | top => exact (proposition72ExtraCodeWordPorts_map M N layerM layerN same index).2

/-- Every original port on an extra edge maps onto that exact recovered
edge identity, not merely an edge with the same endpoint pair. -/
theorem proposition72ExtraCodePort_edge
    (edge : Proposition72LayerExtraEdge M layerM) (port : Proposition72LayerPort M layerM)
    (onEdge : M.data.incidence.portEdge port.2.1 = edge.1.1.1) :
    N.data.incidence.portEdge (proposition72DecoratedLayerPortEquiv M N layerM layerN
        (coloredSame M N layerM layerN same) port).2.1 =
      (proposition72ExtraCodeEdgeEquiv M N layerM layerN same edge).1.1.1 := by
  let original := proposition72LayerBondPort M layerM edge.1 (M.data.incidence.portSide port.2.1)
  have rawPorts := M.data.incidence.port_eq_of_portEdge_of_portSide M.wellFormed.linePathWellFormed
    onEdge rfl (proposition72LayerBondPort_edge M layerM edge.1 _)
    (M.wellFormed.bondOrientation.portSide_portOnSide edge.1.1 _)
  have ports : port = original := proposition72LayerPort_raw_injective M layerM rawPorts
  rw [ports]
  change N.data.incidence.portEdge (proposition72DecoratedLayerPortEquiv M N layerM layerN
    (coloredSame M N layerM layerN same) (proposition72LayerBondPort M layerM edge.1 _)).2.1 = _
  rw [proposition72ExtraCodeBondPort_map, proposition72LayerBondPort_edge]

/-- Exact extra-edge incidence in both directions. The reverse direction
is forced by original side-port uniqueness and injectivity of the actual
decoded port equivalence. -/
theorem proposition72ExtraCodePort_edge_iff
    (edge : Proposition72LayerExtraEdge M layerM) (port : Proposition72LayerPort M layerM) :
    N.data.incidence.portEdge (proposition72DecoratedLayerPortEquiv M N layerM layerN
        (coloredSame M N layerM layerN same) port).2.1 =
        (proposition72ExtraCodeEdgeEquiv M N layerM layerN same edge).1.1.1 ↔
      M.data.incidence.portEdge port.2.1 = edge.1.1.1 := by
  constructor
  · intro targetEdge
    let original := proposition72LayerBondPort M layerM edge.1 (M.data.incidence.portSide port.2.1)
    have originalEdge : M.data.incidence.portEdge original.2.1 = edge.1.1.1 :=
      proposition72LayerBondPort_edge M layerM edge.1 _
    have targetOriginalEdge := proposition72ExtraCodePort_edge M N layerM layerN same edge original originalEdge
    have sameSide : N.data.incidence.portSide
        (proposition72DecoratedLayerPortEquiv M N layerM layerN
          (coloredSame M N layerM layerN same) original).2.1 =
      N.data.incidence.portSide (proposition72DecoratedLayerPortEquiv M N layerM layerN
        (coloredSame M N layerM layerN same) port).2.1 := by
      rw [proposition72DecoratedLayerPortEquiv_side, proposition72DecoratedLayerPortEquiv_side]
      exact M.wellFormed.bondOrientation.portSide_portOnSide edge.1.1 _
    have rawPorts := N.data.incidence.port_eq_of_portEdge_of_portSide N.wellFormed.linePathWellFormed
      targetEdge rfl targetOriginalEdge sameSide
    have ports := (proposition72DecoratedLayerPortEquiv M N layerM layerN
      (coloredSame M N layerM layerN same)).injective
      (proposition72LayerPort_raw_injective N layerN rawPorts)
    exact (congrArg (fun port : Proposition72LayerPort M layerM => M.data.incidence.portEdge port.2.1) ports).trans originalEdge
  · exact proposition72ExtraCodePort_edge M N layerM layerN same edge port

end
end Boltzmann.HardSphere
