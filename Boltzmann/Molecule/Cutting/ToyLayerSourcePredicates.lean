module

public import Boltzmann.Molecule.Cutting.ToyLineCycle
public import Boltzmann.Molecule.Cutting.ToyLayerBottomTransport

/-!
# Definition 11.23 uses the original Definition 3.19 predicates

The counted crossing carrier is characterized pointwise by the existing
line-connected-to-another-line or line-connected-to-a-cycle predicates.
Both directions preserve the original crossing membership, atom set,
particle lines and actual component witnesses. No line-route or upper-atom
coverage hypothesis is added. This does not prove a cross-bond count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LayerData

open Boltzmann.Combinatorics

noncomputable section

variable {M : RawIncidence}

/-- Definition 3.19's original line-cycle witness yields positive circuit
rank in the same actual component met by that line. -/
private theorem toy_component_pos_of_lineConnectedToCycleWithin (data : LayerData M)
    (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)
    {line : M.Line} (hcycle : M.LineConnectedToCycleWithin orientation A line) :
    ∃ component : (M.inducedBondMultigraph orientation A).Component,
      data.LineMeetsToyComponent orientation A component line ∧
        0 < ((M.inducedBondMultigraph orientation A).componentSubgraph component).circuitRank := by
  classical
  obtain ⟨anchor, hline, hcycle⟩ := hcycle
  let G := M.inducedBondMultigraph orientation A
  let D := M.connectedComponentAtomsAt A anchor
  let component := G.componentOf anchor
  have hDA : D ⊆ A := M.connectedComponentAtomsAt_subset A anchor
  have component_mem (atom : M.AtomIn D) :
      G.componentOf ⟨atom.1, hDA atom.2⟩ = component := by
    obtain ⟨ha, hsame⟩ := (M.mem_connectedComponentAtomsAt A anchor atom.1).mp atom.2
    exact (G.componentOf_eq_iff _ _).mpr
      ((M.inducedBondMultigraph_sameComponent_iff orientation A _ _).mpr hsame.symm)
  let vertices : M.AtomIn D ↪ G.ComponentVertex component :=
    ⟨fun atom => ⟨⟨atom.1, hDA atom.2⟩, component_mem atom⟩,
      fun _ _ heq => Subtype.ext
        (congrArg (fun atom : G.ComponentVertex component => atom.1.1) heq)⟩
  have edge_mem (edge : M.BondIn orientation D) :
      G.EdgeInComponent component
        ⟨edge.1, (M.mem_bondsWithin orientation A edge.1).mpr
          ⟨hDA ((M.mem_bondsWithin orientation D edge.1).mp edge.2).1,
            hDA ((M.mem_bondsWithin orientation D edge.1).mp edge.2).2⟩⟩ := by
    intro atom hatom
    change atom ∈ Sym2.mk _ _ at hatom
    rcases Sym2.mem_iff.mp hatom with rfl | rfl
    · exact component_mem
        ⟨orientation.parentAtom edge.1, ((M.mem_bondsWithin orientation D edge.1).mp edge.2).1⟩
    · exact component_mem
        ⟨orientation.childAtom edge.1, ((M.mem_bondsWithin orientation D edge.1).mp edge.2).2⟩
  let edges : M.BondIn orientation D ↪ G.ComponentEdge component :=
    ⟨fun edge => ⟨⟨edge.1, (M.mem_bondsWithin orientation A edge.1).mpr
      ⟨hDA ((M.mem_bondsWithin orientation D edge.1).mp edge.2).1,
        hDA ((M.mem_bondsWithin orientation D edge.1).mp edge.2).2⟩⟩, edge_mem edge⟩,
      fun _ _ heq => Subtype.ext
        (congrArg (fun edge : G.ComponentEdge component => edge.1.1) heq)⟩
  refine ⟨component, ⟨anchor, rfl, hline⟩, ?_⟩
  by_contra hnot
  have hzero : (G.componentSubgraph component).circuitRank = 0 :=
    le_antisymm (le_of_not_gt hnot) (G.componentSubgraph component).circuitRank_nonneg
  have hforest : (G.componentSubgraph component).IsForest :=
    (G.componentSubgraph component).circuitRank_eq_zero_iff_isForest.mp hzero
  have hDforest : (M.inducedBondMultigraph orientation D).IsForest := by
    apply FiniteUndirectedMultigraph.toy_isForest_of_embeddings
      (M.inducedBondMultigraph orientation D) (G.componentSubgraph component) vertices edges
    · intro edge
      change Sym2.map (G.toComponentVertex component)
          (Sym2.mk
            ⟨orientation.parentAtom edge.1,
              hDA ((M.mem_bondsWithin orientation D edge.1).mp edge.2).1⟩
            ⟨orientation.childAtom edge.1,
              hDA ((M.mem_bondsWithin orientation D edge.1).mp edge.2).2⟩) =
        Sym2.map vertices (Sym2.mk
          ⟨orientation.parentAtom edge.1, ((M.mem_bondsWithin orientation D edge.1).mp edge.2).1⟩
          ⟨orientation.childAtom edge.1, ((M.mem_bondsWithin orientation D edge.1).mp edge.2).2⟩)
      rw [Sym2.map_mk, Sym2.map_mk,
        G.toComponentVertex_of_mem (component_mem
          ⟨orientation.parentAtom edge.1, ((M.mem_bondsWithin orientation D edge.1).mp edge.2).1⟩),
        G.toComponentVertex_of_mem (component_mem
          ⟨orientation.childAtom edge.1, ((M.mem_bondsWithin orientation D edge.1).mp edge.2).2⟩)]
      rfl
    · exact hforest
  have hDzero := (M.inducedBondMultigraph orientation D).circuitRank_eq_zero_iff_isForest.mpr hDforest
  rw [M.inducedBondMultigraph_circuitRank_eq_recollisionNumber] at hDzero
  change 0 < M.recollisionNumber orientation D at hcycle
  omega

/-- Definition 11.23(2) counts exactly the original crossing lines satisfying
Definition 3.19's connection to a different crossing or to a cycle in the
same atom carrier. The original outside membership test is retained. -/
theorem mem_toyConnectedCrossings_iff_definition319
    (data : LayerData M) (orientation : M.BondOrientationWellFormed)
    (A : Finset M.Atom) (crossings : Finset M.Line) (line : M.Line) :
    line ∈ data.toyConnectedCrossings orientation A crossings ↔
      line ∈ crossings ∧
        ((∃ other ∈ crossings, other ≠ line ∧ M.LinesConnectedVia A line other) ∨
          M.LineConnectedToCycleWithin orientation A line) := by
  constructor
  · intro hcounted
    obtain ⟨hcrossing, component, hmeets, hother | hcycle⟩ :=
      (data.mem_toyConnectedCrossings orientation A crossings line).mp hcounted
    · obtain ⟨other, hother, hne, hotherMeets⟩ := hother
      obtain ⟨first, hfirst, hfirstLine⟩ := hmeets
      obtain ⟨second, hsecond, hsecondLine⟩ := hotherMeets
      refine ⟨hcrossing, Or.inl ⟨other, hother, hne,
        first.1, second.1, first.2, second.2, hfirstLine, hsecondLine, ?_⟩⟩
      exact (M.inducedBondMultigraph_sameComponent_iff orientation A first second).mp
        (((M.inducedBondMultigraph orientation A).componentOf_eq_iff first second).mp
          (hfirst.trans hsecond.symm))
    · exact ⟨hcrossing, Or.inr
        (data.toy_lineConnectedToCycleWithin_of_component_pos orientation A hmeets hcycle)⟩
  · rintro ⟨hcrossing, hconnected | hcycle⟩
    · obtain ⟨other, hother, hne, hconnected⟩ := hconnected
      exact (data.mem_toyConnectedCrossings orientation A crossings line).mpr
        ⟨hcrossing, data.toyCrossingConnected_of_linesConnectedVia
          orientation A crossings hother hne hconnected⟩
    · obtain ⟨component, hmeets, hpos⟩ :=
        data.toy_component_pos_of_lineConnectedToCycleWithin orientation A hcycle
      exact (data.mem_toyConnectedCrossings orientation A crossings line).mpr
        ⟨hcrossing, component, hmeets, Or.inr hpos⟩

end
end Boltzmann.Molecule.LayerData
