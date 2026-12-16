module

public import Boltzmann.Molecule.Definition73FreeEndRetag

/-!
# Exact layered molecule data after freeing end decorations

Locked source: arXiv:2408.07818v3, Definitions 3.1--3.2, printed
pages 25--26, and Definition 3.8, printed page 28.

The new full molecule changes only the fixed/free decoration of nonempty
ends. The five identity carriers, atom kinds, ports, line owners, physical
layer bounds, atom layers and line lifespans remain literal. Initial-link
identities are unchanged and their actual unordered endpoint pairs are
transported by `Sym2.map` of the explicit edge-preserving bottom-end
equivalence. Empty ends, diagonal pairs, and shared link endpoints remain
allowed exactly as in the source.

The existing molecule well-formedness certificate supplies all hypotheses;
there is no assumed structural or endpoint transport package. This creates
a new molecule without changing the original one. It is not an incidence
isomorphism preserving `edgeForm`, does not identify the two integrated-edge
carriers, and does not assert topological-reduction or integral transport.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical

noncomputable section

namespace LayerData

/-- Retain every actual layer assignment and lifespan on the unchanged
atom and line carriers of the free-end retag. -/
def definition73FreeEndRetag {M : RawIncidence} (layers : LayerData M) :
    LayerData M.definition73FreeEndRetag where
  bounds := layers.bounds
  atomLayer := layers.atomLayer
  startLayer := layers.startLayer
  finishLayer := layers.finishLayer

/-- The existing parent compatibility and atom-on-line lifespan conditions
remain valid after changing only end decorations. -/
theorem WellFormed.definition73FreeEndRetag {M : RawIncidence}
    {layers : LayerData M} (h : layers.WellFormed) :
    layers.definition73FreeEndRetag.WellFormed := by
  constructor
  · intro parent child hparent
    exact h.parentLayersMonotone
      ((M.definition73FreeEndRetag_parent_iff parent child).mp hparent)
  · intro atom line hatom
    exact h.atomsWithinLifespans hatom

end LayerData

namespace InitialLinkData

/-- Keep each link identity and map its actual unordered bottom-end pair
along the literal-edge bottom equivalence. -/
def definition73FreeEndRetag {M : RawIncidence} (links : InitialLinkData M) :
    InitialLinkData M.definition73FreeEndRetag where
  linkEnds link := Sym2.map M.definition73FreeEndRetagBottomEndEquiv
    (links.linkEnds link)

/-- The endpoint pair is the displayed `Sym2.map`, not a newly selected
pair of lines or an additional alignment hypothesis. -/
theorem definition73FreeEndRetag_linkEnds {M : RawIncidence}
    (links : InitialLinkData M) (link : M.Link) :
    links.definition73FreeEndRetag.linkEnds link =
      Sym2.map M.definition73FreeEndRetagBottomEndEquiv (links.linkEnds link) :=
  rfl

/-- Incidence at each corresponding literal bottom end is unchanged. -/
theorem definition73FreeEndRetag_endIncident_iff {M : RawIncidence}
    (links : InitialLinkData M) (link : M.Link) (endEdge : M.BottomEnd) :
    links.definition73FreeEndRetag.EndIncident link
        (M.definition73FreeEndRetagBottomEndEquiv endEdge) ↔
      links.EndIncident link endEdge := by
  change M.definition73FreeEndRetagBottomEndEquiv endEdge ∈
      Sym2.map M.definition73FreeEndRetagBottomEndEquiv (links.linkEnds link) ↔
    endEdge ∈ links.linkEnds link
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨other, hother, heq⟩
    exact M.definition73FreeEndRetagBottomEndEquiv.injective heq ▸ hother
  · intro hend
    exact ⟨endEdge, hend, rfl⟩

/-- The actual unordered pair of line owners agrees for any valid unique
end certificates on the original and retagged incidences. -/
theorem definition73FreeEndRetag_linkLines {M : RawIncidence}
    (links : InitialLinkData M) (ends : M.LineEndWellFormed)
    (retaggedEnds : M.definition73FreeEndRetag.LineEndWellFormed)
    (link : M.Link) :
    links.definition73FreeEndRetag.linkLines retaggedEnds link =
      links.linkLines ends link := by
  change Sym2.map (fun endEdge : M.definition73FreeEndRetag.BottomEnd ↦
      M.lineOfEdge endEdge.1)
      (Sym2.map M.definition73FreeEndRetagBottomEndEquiv (links.linkEnds link)) =
    Sym2.map (fun endEdge : M.BottomEnd ↦ M.lineOfEdge endEdge.1)
      (links.linkEnds link)
  induction links.linkEnds link using Sym2.inductionOn
  rfl

/-- Extensional link identities, the link-dependent lowest-layer condition,
and both actual endpoint start-layer conditions are transported exactly. -/
theorem WellFormed.definition73FreeEndRetag {M : RawIncidence}
    {links : InitialLinkData M} {layers : LayerData M}
    (h : links.WellFormed layers) :
    links.definition73FreeEndRetag.WellFormed layers.definition73FreeEndRetag := by
  refine
    { linkEnds_injective := ?_
      ellLo_eq_one := h.ellLo_eq_one
      endpoints_start_at_one := ?_ }
  · intro first second heq
    apply h.linkEnds_injective
    exact (Sym2.map.injective M.definition73FreeEndRetagBottomEndEquiv.injective) heq
  · intro link endEdge hend
    rcases M.definition73FreeEndRetagBottomEndEquiv.surjective endEdge with
      ⟨originalEnd, rfl⟩
    exact h.endpoints_start_at_one link originalEnd
      ((links.definition73FreeEndRetag_endIncident_iff link originalEnd).mp hend)

end InitialLinkData

namespace MoleculeData

/-- A new full molecule on the same identities, with literal layers and
the exact endpoint-pair transport of every original initial link. -/
def definition73FreeEndRetag (data : MoleculeData) : MoleculeData where
  incidence := data.incidence.definition73FreeEndRetag
  layers := data.layers.definition73FreeEndRetag
  links := data.links.definition73FreeEndRetag

/-- Freeing all nonempty end decorations makes the new molecule full. -/
theorem definition73FreeEndRetag_isFull (data : MoleculeData) :
    data.definition73FreeEndRetag.IsFull :=
  data.incidence.definition73FreeEndRetag_isFull

/-- Original collision/overlap kinds are retained, so the C-molecule
predicate is unchanged rather than imposed on the new object. -/
theorem definition73FreeEndRetag_isCMolecule_iff (data : MoleculeData) :
    data.definition73FreeEndRetag.IsCMolecule ↔ data.IsCMolecule :=
  Iff.rfl

/-- Every existing molecule well-formedness field is proved for the new
full object; no incidence, layer, or initial-link condition is added. -/
theorem WellFormed.definition73FreeEndRetag {data : MoleculeData}
    (h : data.WellFormed) : data.definition73FreeEndRetag.WellFormed := by
  have hparent : data.incidence.definition73FreeEndRetag.Parent =
      data.incidence.Parent := by
    funext parent child
    exact propext (data.incidence.definition73FreeEndRetag_parent_iff parent child)
  refine
    { linePathWellFormed := h.linePathWellFormed.definition73FreeEndRetag
      atomsHaveTwoTopPorts := h.atomsHaveTwoTopPorts
      atomsHaveTwoBottomPorts := h.atomsHaveTwoBottomPorts
      parentAcyclic := ?_
      layerWellFormed := h.layerWellFormed.definition73FreeEndRetag
      initialLinkWellFormed := h.initialLinkWellFormed.definition73FreeEndRetag }
  change ∀ atom : data.incidence.Atom,
    ¬ Relation.TransGen data.incidence.definition73FreeEndRetag.Parent atom atom
  rw [hparent]
  exact h.parentAcyclic

end MoleculeData

end

end Boltzmann.Molecule
