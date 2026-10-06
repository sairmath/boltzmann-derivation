module

public import Boltzmann.HardSphere.Proposition72ActualLayerExtraBonds
public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding

/-!
# Actual bounded child fibers for the layer spanning forest

Source: Proposition 7.2, proof part 2, printed p.63. The ranked forest
orientation is constructed from the original selected bond forest. Every
child edge maps injectively into the parent's actual four ports; its port
decodes to the same literal raw edge. Thus the bounded branching needed
by the existing plane-tree count is derived on the actual graph, with
both C and O atoms, without a degree or orientation oracle.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Combinatorics
noncomputable section

private abbrev graph (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  M.data.incidence.inducedBondMultigraph M.wellFormed.bondOrientation
    (M.data.layers.atomsAt layer)

private abbrev forest (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds) :=
  (graph M layer).edgeSubgraph (graph M layer).spanningForestEdges

/-- An actual rank-decreasing orientation of every selected forest edge. -/
def proposition72LayerForestOrientation (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds) : (forest M layer).RankedForestCertificate :=
  FiniteUndirectedMultigraph.rankedForestCertificateOfForest (forest M layer)
    (proposition72ActualLayerSpanningForest M layer)

/-- The complete fiber of literal forest edges directed from this vertex. -/
abbrev Proposition72LayerForestChildEdges (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) :=
  {edge : {bond : M.data.incidence.BondIn M.wellFormed.bondOrientation
      (M.data.layers.atomsAt layer) // bond ∈ (graph M layer).spanningForestEdges} //
    (proposition72LayerForestOrientation M layer).edgeParent edge = atom}

private def childPort (M : LabeledMolecule) (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer))
    (edge : Proposition72LayerForestChildEdges M layer atom) :
    M.data.incidence.portsAtAtom atom.1 := by
  let bond := edge.1.1.1
  by_cases bottom : M.wellFormed.bondOrientation.parentAtom bond = atom.1
  · refine ⟨M.wellFormed.bondOrientation.portOnSide bond .bottom, ?_⟩
    exact (M.data.incidence.mem_portsAtAtom _ _).mpr bottom
  · refine ⟨M.wellFormed.bondOrientation.portOnSide bond .top, ?_⟩
    apply (M.data.incidence.mem_portsAtAtom _ _).mpr
    have connection := (proposition72LayerForestOrientation M layer).connects edge.1
    change Sym2.mk _ _ = Sym2.mk _ _ at connection
    rw [edge.2] at connection
    rcases Sym2.eq_iff.mp connection with same | swapped
    · exact (bottom (congrArg Subtype.val same.1)).elim
    · exact congrArg Subtype.val swapped.2

private theorem childPort_decode (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer))
    (edge : Proposition72LayerForestChildEdges M layer atom) :
    M.data.incidence.portEdge (childPort M layer atom edge).1 = edge.1.1.1.1 := by
  unfold childPort
  dsimp only
  split <;> exact M.wellFormed.bondOrientation.portEdge_portOnSide _ _

/-- Each actual outgoing forest edge has a different ORIGINAL port at its
parent. The embedding retains edge identity, not just its neighboring atom. -/
def proposition72LayerForestChildPortEmbedding (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) :
    Proposition72LayerForestChildEdges M layer atom ↪ M.data.incidence.portsAtAtom atom.1 where
  toFun := childPort M layer atom
  inj' := by
    intro first second same
    have decoded := congrArg (fun port : M.data.incidence.portsAtAtom atom.1 =>
      M.data.incidence.portEdge port.1) same
    rw [childPort_decode, childPort_decode] at decoded
    exact Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext decoded)))

/-- The actual child fibers have size at most four, as required for a
bounded plane-forest encoding, for every original layer and vertex. -/
theorem proposition72LayerForestChildEdges_card_le_four (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer)) :
    Nat.card (Proposition72LayerForestChildEdges M layer atom) ≤ 4 := by
  have bound := Nat.card_le_card_of_injective
    (proposition72LayerForestChildPortEmbedding M layer atom)
    (proposition72LayerForestChildPortEmbedding M layer atom).injective
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe,
    M.data.incidence.card_portsAtAtom M.wellFormed.atomsHaveTwoTopPorts
      M.wellFormed.atomsHaveTwoBottomPorts] using bound

/-- The constructed parent-port embedding reads the same literal original
edge. This exposes the existing private readback for the actual decoder. -/
theorem proposition72LayerForestChildPortEmbedding_decode (M : LabeledMolecule)
    (layer : AtomLayer M.data.layers.bounds)
    (atom : M.data.incidence.AtomIn (M.data.layers.atomsAt layer))
    (edge : Proposition72LayerForestChildEdges M layer atom) :
    M.data.incidence.portEdge
        (proposition72LayerForestChildPortEmbedding M layer atom edge).1 = edge.1.1.1.1 :=
  childPort_decode M layer atom edge

end
end Boltzmann.HardSphere
