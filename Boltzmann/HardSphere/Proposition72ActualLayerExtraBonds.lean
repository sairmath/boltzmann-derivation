module

public import Boltzmann.Combinatorics.FiniteMultigraphSpanningForest
public import Boltzmann.Molecule.RecollisionMultigraph
public import Boltzmann.HardSphere.Proposition72NaturalCapCountingScope

/-!
# Actual layer forests and every remaining bond's two ports

Source: Proposition 7.2, proof part 2, printed p.63. Apply the explicit
spanning-forest construction to the ORIGINAL induced layer bond multigraph.
The complement has exactly the Definition-7.1 recollision number; enumerate
its actual bond identities and record BOTH incident ports. Decoding either
port recovers the same original edge, so parallel bonds are not collapsed.

The complete port-word carrier has cardinality (4*|M|)^(2*R). This retains
the two-endpoint cost; no forest encoding, graph reconstruction from this
partial word alone, root labeling or full P7.2 count is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule
noncomputable section

private abbrev layerGraph (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
    (M.data.layers.atomsAt layer)

/-- The actual layer bond graph is a forest after removing precisely its
canonical unused edge identities. All original layer atoms remain. -/
theorem proposition72ActualLayerSpanningForest (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    ((layerGraph M layer).edgeSubgraph (layerGraph M layer).spanningForestEdges).IsForest :=
  (layerGraph M layer).spanningForestEdges_isForest

/-- The number of remaining literal bonds is exactly the ORIGINAL layer
recollision number, with loops and repeated endpoint pairs retained. -/
theorem proposition72ActualLayerExtraBonds_card (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    (Finset.univ \ (layerGraph M layer).spanningForestEdges).card =
      (M.layerRecollisionNumber layer).toNat := by
  simpa only [layerGraph,
    RawIncidence.inducedBondMultigraph_circuitRank_eq_recollisionNumber,
    LabeledMolecule.layerRecollisionNumber] using
    (layerGraph M layer).spanningForestEdges_complement_card

/-- Every extra edge has one place in the word of length exactly R; the
equivalence keeps the original nested bond subtype and its identity. -/
def proposition72ActualLayerExtraBondEquiv (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Fin (M.layerRecollisionNumber layer).toNat ≃
      {edge : M.data.incidence.BondIn M.wellFormed.bondOrientation (M.data.layers.atomsAt layer) //
        edge ∈ Finset.univ \ (layerGraph M layer).spanningForestEdges} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, proposition72ActualLayerExtraBonds_card M layer])).symm

/-- Both original side ports of every enumerated extra bond. The word
counts two endpoints, including bonds with the same pair of atoms. -/
def proposition72ActualLayerExtraBondPortWord (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) :
    Fin (M.layerRecollisionNumber layer).toNat → M.data.incidence.Port × M.data.incidence.Port :=
  fun index =>
    let bond := (proposition72ActualLayerExtraBondEquiv M layer index).1.1
    (M.wellFormed.bondOrientation.portOnSide bond .bottom,
      M.wellFormed.bondOrientation.portOnSide bond .top)

/-- Decoding each endpoint gives the same original bond identity. -/
theorem proposition72ActualLayerExtraBondPortWord_decode (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (index : Fin (M.layerRecollisionNumber layer).toNat) :
    M.data.incidence.portEdge (proposition72ActualLayerExtraBondPortWord M layer index).1 =
        (proposition72ActualLayerExtraBondEquiv M layer index).1.1.1 ∧
      M.data.incidence.portEdge (proposition72ActualLayerExtraBondPortWord M layer index).2 =
        (proposition72ActualLayerExtraBondEquiv M layer index).1.1.1 :=
  ⟨M.wellFormed.bondOrientation.portEdge_portOnSide _ _,
    M.wellFormed.bondOrientation.portEdge_portOnSide _ _⟩

/-- Exact size of the complete ambient port-word carrier. This is the
two-endpoint cost for extra bonds, not a bound for complete layer graphs. -/
theorem proposition72LayerExtraBondPortWords_card (M : LabeledMolecule) (R : ℕ) :
    Nat.card (Fin R → M.data.incidence.Port × M.data.incidence.Port) =
      (4 * M.data.incidence.atomCount) ^ (2 * R) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Identity.card,
    M.data.incidence.portCount_eq_four_mul_atomCount
      M.wellFormed.atomsHaveTwoTopPorts M.wellFormed.atomsHaveTwoBottomPorts]
  rw [← pow_two, ← pow_mul]

end
end Boltzmann.HardSphere
