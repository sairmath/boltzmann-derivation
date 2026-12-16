module

public import Boltzmann.Molecule.LayerCutMolecule
public import Boltzmann.Molecule.Definition320
public import Boltzmann.Combinatorics.FiniteMultigraphIso

/-!
# Literal initial-link graph of the actual bottom temporal cut

The actual cut at the original bottom layer retains the complete original
bottom occurring-line carrier, including isolated lines, and every original
initial-link identity. Each actual original link itself forces that bottom
physical index to be one; when it is not one the original carrier is empty.
No universal first-piece zero-link law or source positivity is assumed.

The full unordered endpoint map commutes with explicit vertex and edge
equivalences. Thus forest status and circuit rank agree through an actual
multigraph isomorphism, not merely through adjacency or support equality.
Loops and parallel edge identities are not collapsed. No forest is supplied
or inferred without the corresponding original forest condition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData

open Boltzmann.Combinatorics

noncomputable section

/-- Every original link is retained by the actual bottom cut, since that
very link witnesses original lowest layer one. -/
def layerCutBottomLinkEquiv (data : MoleculeData) (h : data.WellFormed) :
    data.incidence.Link ≃
      (data.layerCutMoleculeData h data.layers.bounds.bottom).incidence.Link :=
  (Equiv.mk
    (fun link => (⟨link, h.initialLinkWellFormed.ellLo_eq_one link⟩ :
      data.LayerCutInitialLink data.layers.bounds.bottom))
    Subtype.val (fun _ => rfl) (fun _ => Subtype.ext rfl)).trans
      (data.layerCutInitialLinkEquivIdentity data.layers.bounds.bottom)

/-- The link map names exactly the original link, with its proved retention. -/
@[simp] theorem layerCutBottomLinkEquiv_apply (data : MoleculeData)
    (h : data.WellFormed) (link : data.incidence.Link) :
    data.layerCutBottomLinkEquiv h link =
      data.layerCutInitialLinkEquivIdentity data.layers.bounds.bottom
        ⟨link, h.initialLinkWellFormed.ellLo_eq_one link⟩ := rfl

/-- The complete original bottom occurring-line carrier is equivalent to
the complete bottom-line carrier of its actual cut, including isolated lines. -/
def layerCutBottomLineEquiv (data : MoleculeData) (h : data.WellFormed) :
    data.BottomLayerLine ≃
      (data.layerCutMoleculeData h data.layers.bounds.bottom).BottomLayerLine where
  toFun line := ⟨data.layerCutLineEquivIdentity data.layers.bounds.bottom line, by
    apply (LayerData.mem_linesOccurringAt _ _ _).mpr
    exact data.layerCutLayerData_lineOccursAt_soleLayer h data.layers.bounds.bottom
      (data.layerCutInitialLinkCount data.layers.bounds.bottom) _⟩
  invFun line := (data.layerCutLineEquivIdentity data.layers.bounds.bottom).symm line.1
  left_inv line := (data.layerCutLineEquivIdentity data.layers.bounds.bottom).symm_apply_apply line
  right_inv line := by
    apply Subtype.ext
    exact (data.layerCutLineEquivIdentity data.layers.bounds.bottom).apply_symm_apply line.1

/-- The bottom vertex equivalence is exactly the fixed actual line naming. -/
@[simp] theorem layerCutBottomLineEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (line : data.BottomLayerLine) :
    (data.layerCutBottomLineEquiv h line).1 =
      data.layerCutLineEquivIdentity data.layers.bounds.bottom line := rfl

/-- Each original link joins precisely the corresponding actual bottom
vertices, preserving the complete unordered pair rather than mere support. -/
theorem layerCutBottomInitialLinkJoins_iff (data : MoleculeData)
    (h : data.WellFormed) (link : data.incidence.Link)
    (first second : data.BottomLayerLine) :
    (data.layerCutMoleculeData h data.layers.bounds.bottom).BottomInitialLinkJoins
        (data.layerCutMoleculeData_wellFormed h data.layers.bounds.bottom)
        (data.layerCutBottomLinkEquiv h link)
        (data.layerCutBottomLineEquiv h first)
        (data.layerCutBottomLineEquiv h second) ↔
      data.BottomInitialLinkJoins h link first second := by
  change (data.layerCutInitialLinkData h data.layers.bounds.bottom).linkLines
      (data.layerCutRawIncidence_lineEndWellFormed h data.layers.bounds.bottom
        (data.layerCutInitialLinkCount data.layers.bounds.bottom))
      (data.layerCutInitialLinkEquivIdentity data.layers.bounds.bottom
        ⟨link, h.initialLinkWellFormed.ellLo_eq_one link⟩) =
      Sym2.mk (data.layerCutLineEquivIdentity data.layers.bounds.bottom first)
        (data.layerCutLineEquivIdentity data.layers.bounds.bottom second) ↔ _
  rw [data.layerCutInitialLinkData_linkLines_naming]
  erw [← Sym2.map_mk,
    (Sym2.map.injective (data.layerCutLineEquivIdentity data.layers.bounds.bottom).injective).eq_iff]
  change _ ↔ data.links.linkLines h.lineEndWellFormed link = Sym2.mk first.1 second.1
  rw [← data.layerCutInitialLinkLinePair_forget h data.layers.bounds.bottom
    ⟨link, h.initialLinkWellFormed.ellLo_eq_one link⟩, ← Sym2.map_mk]
  exact (Sym2.map.injective Subtype.val_injective).eq_iff.symm

/-- Every literal bottom graph edge is transported through the full raw
link equivalence; no loop or duplicate endpoint presentation is deleted. -/
def layerCutBottomInitialLinkEdgeEquiv (data : MoleculeData)
    (h : data.WellFormed) :
    data.BottomInitialLinkEdge h ≃
      (data.layerCutMoleculeData h data.layers.bounds.bottom).BottomInitialLinkEdge
        (data.layerCutMoleculeData_wellFormed h data.layers.bounds.bottom) :=
  (data.layerCutBottomLinkEquiv h).subtypeEquiv fun link =>
    iff_of_true
      (data.isBottomInitialLinkEdge_of_ellLo_eq_one h
        (h.initialLinkWellFormed.ellLo_eq_one link) link)
      ((data.layerCutMoleculeData h data.layers.bounds.bottom).isBottomInitialLinkEdge_of_ellLo_eq_one
        (data.layerCutMoleculeData_wellFormed h data.layers.bounds.bottom)
        ((data.layerCutMoleculeData_wellFormed h data.layers.bounds.bottom).initialLinkWellFormed.ellLo_eq_one
          (data.layerCutBottomLinkEquiv h link)) _)

/-- The edge equivalence retains its original raw link identity transport. -/
@[simp] theorem layerCutBottomInitialLinkEdgeEquiv_val (data : MoleculeData)
    (h : data.WellFormed) (edge : data.BottomInitialLinkEdge h) :
    (data.layerCutBottomInitialLinkEdgeEquiv h edge).1 =
      data.layerCutBottomLinkEquiv h edge.1 := rfl

/-- A carrier-exact multigraph isomorphism, with all actual vertices and
edge identities and the full unordered endpoint square. -/
def layerCutBottomInitialLinkMultigraphIso (data : MoleculeData)
    (h : data.WellFormed) :
    FiniteUndirectedMultigraphIso (data.bottomInitialLinkMultigraph h)
      ((data.layerCutMoleculeData h data.layers.bounds.bottom).bottomInitialLinkMultigraph
        (data.layerCutMoleculeData_wellFormed h data.layers.bounds.bottom)) where
  vertexEquiv := data.layerCutBottomLineEquiv h
  edgeEquiv := data.layerCutBottomInitialLinkEdgeEquiv h
  endpoints_map edge := by
    change (data.layerCutMoleculeData h data.layers.bounds.bottom).bottomInitialLinkEndpoints
        (data.layerCutMoleculeData_wellFormed h data.layers.bounds.bottom)
        (data.layerCutBottomInitialLinkEdgeEquiv h edge) =
      Sym2.map (data.layerCutBottomLineEquiv h) (data.bottomInitialLinkEndpoints h edge)
    generalize endpoints : data.bottomInitialLinkEndpoints h edge = pair
    induction pair using Sym2.inductionOn with
    | _ first second =>
        rw [Sym2.map_mk]
        apply ((data.layerCutMoleculeData h data.layers.bounds.bottom).bottomInitialLinkEndpoints_eq_iff
          (data.layerCutMoleculeData_wellFormed h data.layers.bounds.bottom) _ _ _).mpr
        apply (data.layerCutBottomInitialLinkJoins_iff h edge.1 first second).mpr
        exact (data.bottomInitialLinkEndpoints_eq_iff h edge first second).mp endpoints

/-- Forest status is equivalent, not asserted, through the full multigraph isomorphism. -/
theorem layerCutBottomInitialLinkGraphIsForest_iff (data : MoleculeData)
    (h : data.WellFormed) :
    data.BottomInitialLinkGraphIsForest h ↔
      (data.layerCutMoleculeData h data.layers.bounds.bottom).BottomInitialLinkGraphIsForest
        (data.layerCutMoleculeData_wellFormed h data.layers.bounds.bottom) :=
  (data.layerCutBottomInitialLinkMultigraphIso h).isForest_iff

/-- The literal graph circuit ranks agree, including their component terms. -/
theorem layerCutBottomInitialLinkCircuitRank_eq (data : MoleculeData)
    (h : data.WellFormed) :
    data.bottomInitialLinkCircuitRank h =
      (data.layerCutMoleculeData h data.layers.bounds.bottom).bottomInitialLinkCircuitRank
        (data.layerCutMoleculeData_wellFormed h data.layers.bounds.bottom) :=
  (data.layerCutBottomInitialLinkMultigraphIso h).circuitRank_eq

end

end Boltzmann.Molecule.MoleculeData
