module

public import Boltzmann.HardSphere.Proposition72ExtraBondPortIncidence

/-!
# Every original internal layer bond recovered from the actual complete code

Source: Proposition 7.2, proof part 2. The selected original spanning
forest and its literal complement partition the complete original layer
bond carrier. Their separately proved decoders combine into an equivalence
of all original internal bonds, with exact two-way port incidence and both
physical side ports preserved. No global molecule reconstruction or
cross-layer matching claim is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

private abbrev graph (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation (M.data.layers.atomsAt layer)

private def extraToComplement (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :
    Proposition72LayerExtraEdge M layer ≃
      {bond : M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) //
        bond ∉ (graph M layer).spanningForestEdges} :=
  Equiv.subtypeEquivRight (fun _ => by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and])

private def split (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :
    Proposition72LayerForestEdge M layer ⊕ Proposition72LayerExtraEdge M layer ≃
      M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) :=
  (Equiv.sumCongr (Equiv.refl _) (extraToComplement M layer)).trans
    (Equiv.sumCompl (fun bond => bond ∈ (graph M layer).spanningForestEdges))

variable (M N : LabeledMolecule)
variable (layerM : AtomLayer M.data.layers.bounds) (layerN : AtomLayer N.data.layers.bounds)
variable (same : proposition72ActualSizedExtraBondCode M layerM =
  proposition72ActualSizedExtraBondCode N layerN)

private abbrev coloredSame := proposition72ExtraCode_colored_eq M N layerM layerN same
private abbrev forestIso :=
  (proposition72ActualDecoratedLayerForestIsoOfCodeEq M N layerM layerN
    (coloredSame M N layerM layerN same)).1

/-- The complete original internal bond equivalence, assembled from the
selected forest and its full literal extra-edge complement. -/
def proposition72FullLayerBondEquiv :
    M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layerM) ≃
      N.data.incidence.BondIn N.wellFormed.bondOrientation (N.data.layers.atomsAt layerN) :=
  (split M layerM).symm.trans
    ((Equiv.sumCongr (forestIso M N layerM layerN same).edgeEquiv
      (proposition72ExtraCodeEdgeEquiv M N layerM layerN same)).trans (split N layerN))

/-- On selected original edges, the complete map uses exactly the already
proved decorated-forest decoder. -/
theorem proposition72FullLayerBondEquiv_forest
    (edge : Proposition72LayerForestEdge M layerM) :
    proposition72FullLayerBondEquiv M N layerM layerN same edge.1 =
      ((forestIso M N layerM layerN same).edgeEquiv edge).1 := by
  change proposition72FullLayerBondEquiv M N layerM layerN same
    (split M layerM (Sum.inl edge)) = _
  simp only [proposition72FullLayerBondEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

/-- On original complementary edges, the complete map uses exactly the
actual extra-word decoder and its original edge index transport. -/
theorem proposition72FullLayerBondEquiv_extra
    (edge : Proposition72LayerExtraEdge M layerM) :
    proposition72FullLayerBondEquiv M N layerM layerN same edge.1 =
      (proposition72ExtraCodeEdgeEquiv M N layerM layerN same edge).1 := by
  change proposition72FullLayerBondEquiv M N layerM layerN same
    (split M layerM (Sum.inr edge)) = _
  simp only [proposition72FullLayerBondEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

/-- Every original internal bond has its exact original port incidence
preserved and reflected by the complete decoded maps. -/
theorem proposition72FullLayerBondPort_edge_iff
    (edge : M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layerM))
    (port : Proposition72LayerPort M layerM) :
    N.data.incidence.portEdge (proposition72DecoratedLayerPortEquiv M N layerM layerN
        (coloredSame M N layerM layerN same) port).2.1 =
        (proposition72FullLayerBondEquiv M N layerM layerN same edge).1.1 ↔
      M.data.incidence.portEdge port.2.1 = edge.1.1 := by
  by_cases selected : edge ∈ (graph M layerM).spanningForestEdges
  · rw [proposition72FullLayerBondEquiv_forest M N layerM layerN same ⟨edge, selected⟩]
    exact proposition72DecoratedForestPort_edge_iff M N layerM layerN
      (coloredSame M N layerM layerN same) ⟨edge, selected⟩ port
  · have extra : edge ∈ Finset.univ \ (graph M layerM).spanningForestEdges := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, selected, not_false_eq_true]
    rw [proposition72FullLayerBondEquiv_extra M N layerM layerN same ⟨edge, extra⟩]
    exact proposition72ExtraCodePort_edge_iff M N layerM layerN same ⟨edge, extra⟩ port

/-- Both original physical side ports of every internal bond map onto the
corresponding side ports of that exact recovered bond. -/
theorem proposition72FullLayerBondPort_map
    (edge : M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layerM))
    (side : Side) :
    proposition72DecoratedLayerPortEquiv M N layerM layerN
        (coloredSame M N layerM layerN same) (proposition72LayerBondPort M layerM edge side) =
      proposition72LayerBondPort N layerN
        (proposition72FullLayerBondEquiv M N layerM layerN same edge) side := by
  apply proposition72LayerPort_raw_injective N layerN
  apply N.data.incidence.port_eq_of_portEdge_of_portSide N.wellFormed.linePathWellFormed
    (edge := (proposition72FullLayerBondEquiv M N layerM layerN same edge).1.1) (side := side)
  · exact (proposition72FullLayerBondPort_edge_iff M N layerM layerN same edge _).mpr
      (proposition72LayerBondPort_edge M layerM edge side)
  · exact (proposition72DecoratedLayerPortEquiv_side M N layerM layerN
      (coloredSame M N layerM layerN same) _).trans
      (M.wellFormed.bondOrientation.portSide_portOnSide edge.1 side)
  · exact proposition72LayerBondPort_edge N layerN _ side
  · exact N.wellFormed.bondOrientation.portSide_portOnSide _ side

end
end Boltzmann.HardSphere
