module

public import Boltzmann.HardSphere.Proposition72FullLayerBondTransport

/-!
# The complete original layer multigraph decoded from the actual code

Source: Proposition 7.2, proof part 2. The recovered original atom and
internal-bond equivalences satisfy the complete endpoint law, proved from
both original physical side ports. This gives an actual multigraph
isomorphism with every original bond identity retained. It does not yet
reconstruct cross-layer edges, whole particle lines or initial links.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

variable (M N : LabeledMolecule)
variable (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
variable (same : proposition72ActualSizedExtraBondCode M layerM =
  proposition72ActualSizedExtraBondCode N layerN)

private abbrev coloredSame := proposition72ExtraCode_colored_eq M N layerM layerN same
private abbrev forestIso :=
  (proposition72ActualDecoratedLayerForestIsoOfCodeEq M N layerM layerN
    (coloredSame M N layerM layerN same)).1

/-- The original atom at either physical endpoint maps to the original
atom at that same physical endpoint of the recovered internal bond. -/
theorem proposition72FullLayerBondPort_atom
    (edge : M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layerM))
    (side : Side) :
    (proposition72LayerBondPort N layerN
        (proposition72FullLayerBondEquiv M N layerM layerN same edge) side).1 =
      (forestIso M N layerM layerN same).vertexEquiv
        (proposition72LayerBondPort M layerM edge side).1 :=
  (congrArg Sigma.fst (proposition72FullLayerBondPort_map M N layerM layerN same edge side)).symm

/-- The actual complete code reconstructs the full original internal
layer multigraph, including all repeated endpoint pairs and identities. -/
def proposition72FullLayerGraphIsoOfCodeEq :
    FiniteUndirectedMultigraphIso
      (M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation (M.data.layers.atomsAt layerM))
      (N.data.incidence.inducedBondMultigraph N.wellFormed.bondOrientation (N.data.layers.atomsAt layerN)) where
  vertexEquiv := (forestIso M N layerM layerN same).vertexEquiv
  edgeEquiv := proposition72FullLayerBondEquiv M N layerM layerN same
  endpoints_map edge := by
    change Sym2.mk
        (proposition72LayerBondPort N layerN
          (proposition72FullLayerBondEquiv M N layerM layerN same edge) .bottom).1
        (proposition72LayerBondPort N layerN
          (proposition72FullLayerBondEquiv M N layerM layerN same edge) .top).1 =
      Sym2.mk
        ((forestIso M N layerM layerN same).vertexEquiv
          (proposition72LayerBondPort M layerM edge .bottom).1)
        ((forestIso M N layerM layerN same).vertexEquiv
          (proposition72LayerBondPort M layerM edge .top).1)
    rw [proposition72FullLayerBondPort_atom, proposition72FullLayerBondPort_atom]

/-- Every original internal-edge port commutes with the recovered full
multigraph isomorphism, in both directions. -/
theorem proposition72FullLayerGraphIsoOfCodeEq_port
    (edge : M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layerM))
    (port : Proposition72LayerPort M layerM) :
    N.data.incidence.portEdge (proposition72DecoratedLayerPortEquiv M N layerM layerN
        (coloredSame M N layerM layerN same) port).2.1 =
        ((proposition72FullLayerGraphIsoOfCodeEq M N layerM layerN same).edgeEquiv edge).1.1 ↔
      M.data.incidence.portEdge port.2.1 = edge.1.1 :=
  proposition72FullLayerBondPort_edge_iff M N layerM layerN same edge port

end
end Boltzmann.HardSphere
