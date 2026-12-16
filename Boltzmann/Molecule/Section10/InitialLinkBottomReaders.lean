module

public import Boltzmann.Molecule.Section10.InitialLinkOriginalSupport
public import Boltzmann.Molecule.Section10.InitialLinkReplacementFamily

/-!
# Literal bottom-end readers for the new initial links

Locked source: arXiv:2408.07818v3, Proposition 10.1 and Proposition 10.4(8),
printed pages 95--97. A replacement has its OWN pair-identity carrier.
Its endpoints are actual bottom ends of the original supported lines, and
their physical labels are the original H0 labels. Endpoint injectivity,
exact support, and degrees one or two are proved after this transport.
No edge equivalence with the old initial-link forest is claimed or needed.
These readers work for every member of the position-independent family;
the product majorant must separately construct an appropriate member.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.HardSphere

noncomputable section

attribute [local instance] Classical.decEq

/-- The exact support labels embedded into their original raw lines. -/
def initialLinkReplacementLineEmbedding (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) :
    Equation571InitialVertex (initialLinkLabelSet M) ↪ M.data.incidence.Line :=
  (equation571InitialSupportBottomLineEmbedding M lowest).trans
    ⟨Subtype.val, Subtype.val_injective⟩

/-- The same supported lines embedded into their actual original bottom ends. -/
def initialLinkReplacementBottomEmbedding (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1) :
    Equation571InitialVertex (initialLinkLabelSet M) ↪ M.data.incidence.BottomEnd :=
  (initialLinkReplacementLineEmbedding M lowest).trans
    M.wellFormed.lineEndWellFormed.lineEquivBottomEnd.toEmbedding

@[simp] theorem initialLinkReplacementBottomEmbedding_label
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (vertex : Equation571InitialVertex (initialLinkLabelSet M)) :
    M.labels (M.data.incidence.lineOfEdge
      (initialLinkReplacementBottomEmbedding M lowest vertex).1) = vertex.1 := by
  change M.labels (M.data.incidence.lineOfEdge
    (M.wellFormed.lineEndWellFormed.bottomEndOf
      (equation571InitialSupportBottomLineEmbedding M lowest vertex).1).1) = vertex.1
  rw [M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
  exact equation571InitialSupportBottomLineEmbedding_label M lowest vertex

/-- The new identities are exactly the candidate's unordered pairs. -/
abbrev InitialLinkReplacementEdge (M : LabeledMolecule)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :=
  {pair // pair ∈ candidate.pairs}

/-- The actual bottom-end pair of a NEW link identity. -/
def initialLinkReplacementBottomEndpoints (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (edge : InitialLinkReplacementEdge M candidate) : Sym2 M.data.incidence.BottomEnd :=
  Sym2.map (initialLinkReplacementBottomEmbedding M lowest) edge.1

/-- The new endpoint reader is injective, so literal pairs are not duplicated. -/
theorem initialLinkReplacementBottomEndpoints_injective
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
    Function.Injective (initialLinkReplacementBottomEndpoints M lowest candidate) := by
  intro first second same
  exact Subtype.ext
    (Sym2.map.injective (initialLinkReplacementBottomEmbedding M lowest).injective same)

/-- Physical labels commute pointwise with the new bottom-end reader. -/
theorem initialLinkReplacementBottomEndpoints_labels
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (edge : InitialLinkReplacementEdge M candidate) :
    Sym2.map (fun bottom : M.data.incidence.BottomEnd =>
      M.labels (M.data.incidence.lineOfEdge bottom.1))
      (initialLinkReplacementBottomEndpoints M lowest candidate edge) =
        Sym2.map Subtype.val edge.1 := by
  simp only [initialLinkReplacementBottomEndpoints, Sym2.map_map, Function.comp_def,
    initialLinkReplacementBottomEmbedding_label]

/-- New links remain loop-free on actual bottom-end identities. -/
theorem initialLinkReplacementBottomEndpoints_not_diag
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (edge : InitialLinkReplacementEdge M candidate) :
    ¬ (initialLinkReplacementBottomEndpoints M lowest candidate edge).IsDiag := by
  exact fun diagonal => candidate.loopFree edge.1 edge.2
    ((Sym2.isDiag_map (initialLinkReplacementBottomEmbedding M lowest).injective).mp diagonal)

/-- All new unordered bottom-end pairs, retaining literal original endpoints. -/
def initialLinkReplacementBottomPairs (M : LabeledMolecule)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
    Finset (Sym2 M.data.incidence.BottomEnd) := by
  classical
  exact candidate.pairs.image (Sym2.map (initialLinkReplacementBottomEmbedding M lowest))

/-- Proposition 10.4(8) for each supported bottom end of a replacement:
the count is of actual new unordered bottom-end pairs. -/
theorem initialLinkReplacementBottomPairs_degree
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (vertex : Equation571InitialVertex (initialLinkLabelSet M)) :
    ((initialLinkReplacementBottomPairs M lowest candidate).filter
      (fun pair => initialLinkReplacementBottomEmbedding M lowest vertex ∈ pair)).card = 1 ∨
    ((initialLinkReplacementBottomPairs M lowest candidate).filter
      (fun pair => initialLinkReplacementBottomEmbedding M lowest vertex ∈ pair)).card = 2 := by
  classical
  let embedding := initialLinkReplacementBottomEmbedding M lowest
  have image : (initialLinkReplacementBottomPairs M lowest candidate).filter
      (fun pair => embedding vertex ∈ pair) =
      (candidate.pairs.filter (fun pair => vertex ∈ pair)).image (Sym2.map embedding) := by
    ext pair
    simp only [initialLinkReplacementBottomPairs, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨source, belongs, rfl⟩, incident⟩
      obtain ⟨sourceVertex, sourceIncident, same⟩ := Sym2.mem_map.mp incident
      exact ⟨source, ⟨belongs, embedding.injective same ▸ sourceIncident⟩, rfl⟩
    · rintro ⟨source, ⟨belongs, incident⟩, rfl⟩
      exact ⟨⟨source, belongs, rfl⟩, Sym2.mem_map.mpr ⟨vertex, incident, rfl⟩⟩
  have count : ((initialLinkReplacementBottomPairs M lowest candidate).filter
      (fun pair => embedding vertex ∈ pair)).card =
      (candidate.pairs.filter (fun pair => vertex ∈ pair)).card := by
    rw [image, Finset.card_image_of_injective _ (Sym2.map.injective embedding.injective)]
  have normalized : (candidate.pairs.filter (fun pair => vertex ∈ pair)).card =
      (initialLinkNeighbors candidate.pairs vertex).card := by
    convert candidate.incidentPairs_card vertex using 1
    congr 1
    ext pair
    simp only [Finset.mem_filter]
  change ((initialLinkReplacementBottomPairs M lowest candidate).filter
      (fun pair => embedding vertex ∈ pair)).card = 1 ∨
    ((initialLinkReplacementBottomPairs M lowest candidate).filter
      (fun pair => embedding vertex ∈ pair)).card = 2
  rw [count, normalized]
  exact candidate.degree vertex

/-- Exact support in physical labels, in both directions. Empty support
creates no bottom-end pair, and no unsupported line is introduced. -/
theorem initialLinkReplacementBottomPairs_support_iff
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (bottom : M.data.incidence.BottomEnd) :
    (∃ pair ∈ initialLinkReplacementBottomPairs M lowest candidate, bottom ∈ pair) ↔
      M.labels (M.data.incidence.lineOfEdge bottom.1) ∈ initialLinkLabelSet M := by
  classical
  constructor
  · rintro ⟨pair, belongs, incident⟩
    obtain ⟨source, _, rfl⟩ := Finset.mem_image.mp belongs
    obtain ⟨vertex, _, same⟩ := Sym2.mem_map.mp incident
    rw [← same, initialLinkReplacementBottomEmbedding_label]
    exact vertex.2
  · intro supported
    let vertex : Equation571InitialVertex (initialLinkLabelSet M) := ⟨_, supported⟩
    have same : initialLinkReplacementBottomEmbedding M lowest vertex = bottom := by
      apply M.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
      apply M.labels.injective
      exact initialLinkReplacementBottomEmbedding_label M lowest vertex
    obtain ⟨other, _, linked⟩ := candidate.exists_other vertex
    refine ⟨Sym2.map (initialLinkReplacementBottomEmbedding M lowest) (Sym2.mk vertex other),
      Finset.mem_image.mpr ⟨Sym2.mk vertex other, linked, rfl⟩, ?_⟩
    exact Sym2.mem_map.mpr ⟨vertex, Sym2.mem_mk_left _ _, same⟩

/-- The source's initial-link alternative is invariant under replacement
because the actual bottom-end support is identical. This is a pointwise
predicate transport, not an old/new link-identity correspondence. -/
theorem formsInitialLinkWithin_iff_replacement_bottom_pairs
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (atoms : Finset M.data.incidence.Atom) (line : M.data.incidence.Line) :
    M.data.FormsInitialLinkWithin M.wellFormed atoms line ↔
      ∃ linked : M.data.incidence.Line,
        (linked = line ∨ M.data.incidence.LinesConnectedVia atoms line linked) ∧
        ∃ pair ∈ initialLinkReplacementBottomPairs M lowest candidate,
          M.wellFormed.lineEndWellFormed.bottomEndOf linked ∈ pair := by
  have incidence (linked : M.data.incidence.Line) :
      M.data.LineHasInitialLink M.wellFormed linked ↔
        ∃ pair ∈ initialLinkReplacementBottomPairs M lowest candidate,
          M.wellFormed.lineEndWellFormed.bottomEndOf linked ∈ pair := by
    rw [initialLinkReplacementBottomPairs_support_iff,
      M.wellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
    constructor
    · intro linkedAtBottom
      exact (mem_initialLinkLabelSet M (M.labels linked)).mpr ⟨linked, linkedAtBottom, rfl⟩
    · intro supported
      obtain ⟨other, incident, sameLabel⟩ :=
        (mem_initialLinkLabelSet M (M.labels linked)).mp supported
      exact M.labels.injective sameLabel ▸ incident
  unfold MoleculeData.FormsInitialLinkWithin
  simp_rw [incidence]

end
end Boltzmann.Molecule.Section10
