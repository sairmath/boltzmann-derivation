module

public import Boltzmann.HardSphere.Equation588InitialForestSummandBridge
public import Boltzmann.Combinatorics.FiniteMultigraphForestReflection

/-!
# Canonical initial forest from the complete actual initial-link graph

Source: Definition 3.1(3), printed page 26; equation (5.71), printed
page 54; and the initial links in (5.87)--(5.88), printed pages 57--58,
of the locked arXiv:2408.07818v3 paper.

Restricting each actual unordered label pair to its exact incident-label
support preserves its erasure. Actual raw links are equivalent to all
canonical pair edges. At lowest layer one, that edge carrier is equivalent
to every bottom initial-link edge. The support embeds into all bottom
lines; the complete endpoint law reflects the full bottom forest while
retaining every extra isolated bottom line. Full support is derived from
actual incidence, not inserted as a new assumption.

The canonical forest realizes the original molecule on its exact support.
Its construction retains the displayed lowest-layer and actual bottom-
forest hypotheses. It asserts no arbitrary-H0 existence or source-quotient
compatibility.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Combinatorics

noncomputable section

theorem equation571InitialLinkLabelPair_member_support
    (M : LabeledMolecule) (link : M.data.incidence.Link)
    (label : ℕ) (belongs : label ∈ equation571InitialLinkLabelPair M link) :
    label ∈ initialLinkLabelSet M := by
  obtain ⟨line, incident, naming⟩ := Sym2.mem_map.mp belongs
  exact (mem_initialLinkLabelSet M label).mpr ⟨line, ⟨link, incident⟩, naming⟩

/-- The actual label endpoint pair, restricted to its exact initial-link
support. Attaching subtype witnesses changes neither order nor identity. -/
def equation571CanonicalInitialLinkPair
    (M : LabeledMolecule) (link : M.data.incidence.Link) :
    Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) :=
  (equation571InitialLinkLabelPair M link).attachWith
    (equation571InitialLinkLabelPair_member_support M link)

@[simp] theorem equation571CanonicalInitialLinkPair_map_value
    (M : LabeledMolecule) (link : M.data.incidence.Link) :
    Sym2.map Subtype.val (equation571CanonicalInitialLinkPair M link) =
      equation571InitialLinkLabelPair M link :=
  Sym2.attachWith_map_subtypeVal _

theorem equation571CanonicalInitialLinkPair_injective (M : LabeledMolecule) :
    Function.Injective (equation571CanonicalInitialLinkPair M) := by
  intro first second equal
  apply equation571InitialLinkLabelPair_injective M
  have naming := congrArg (Sym2.map Subtype.val) equal
  simpa only [equation571CanonicalInitialLinkPair_map_value] using naming

def equation571CanonicalInitialLinkPairs (M : LabeledMolecule) :
    Finset (Sym2 (Equation571InitialVertex (initialLinkLabelSet M))) :=
  M.data.incidence.linkFinset.image (equation571CanonicalInitialLinkPair M)

/-- The canonical finite pair carrier retains every actual raw link
identity. Well-formedness, not a cardinality assumption, proves injectivity. -/
def equation571RawLinkEquivCanonicalInitialPair
    (M : LabeledMolecule) :
    M.data.incidence.Link ≃
      {pair : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) //
        pair ∈ equation571CanonicalInitialLinkPairs M} :=
  Equiv.ofBijective
    (fun link => ⟨equation571CanonicalInitialLinkPair M link,
      Finset.mem_image.mpr ⟨link, M.data.incidence.mem_linkFinset link, rfl⟩⟩)
    ⟨by
      intro first second equal
      exact equation571CanonicalInitialLinkPair_injective M (congrArg Subtype.val equal), by
      intro edge
      obtain ⟨link, _mem, equal⟩ := Finset.mem_image.mp edge.2
      exact ⟨link, Subtype.ext equal⟩⟩

@[simp] theorem equation571RawLinkEquivCanonicalInitialPair_value
    (M : LabeledMolecule) (link : M.data.incidence.Link) :
    (equation571RawLinkEquivCanonicalInitialPair M link).1 =
      equation571CanonicalInitialLinkPair M link := rfl

theorem equation571CanonicalInitialLinkPairs_labelImage
    (M : LabeledMolecule) :
    (equation571CanonicalInitialLinkPairs M).image (Sym2.map Subtype.val) =
      equation571InitialLinkLabelPairs M := by
  unfold equation571CanonicalInitialLinkPairs equation571InitialLinkLabelPairs
  rw [Finset.image_image]
  congr 1
  funext link
  exact equation571CanonicalInitialLinkPair_map_value M link

theorem equation571CanonicalInitialLinkPairs_fullSupport
    (M : LabeledMolecule)
    (vertex : Equation571InitialVertex (initialLinkLabelSet M)) :
    ∃ pair ∈ equation571CanonicalInitialLinkPairs M, vertex ∈ pair := by
  obtain ⟨line, ⟨link, incident⟩, labelEqual⟩ :=
    (mem_initialLinkLabelSet M vertex.1).mp vertex.2
  refine ⟨equation571CanonicalInitialLinkPair M link,
    Finset.mem_image.mpr ⟨link, M.data.incidence.mem_linkFinset link, rfl⟩, ?_⟩
  have labelIncident : vertex.1 ∈
      Sym2.map Subtype.val (equation571CanonicalInitialLinkPair M link) := by
    rw [equation571CanonicalInitialLinkPair_map_value]
    exact Sym2.mem_map.mpr ⟨line, incident, labelEqual⟩
  obtain ⟨sourceVertex, belongs, equal⟩ := Sym2.mem_map.mp labelIncident
  have vertexEqual : sourceVertex = vertex := Subtype.ext equal
  rwa [vertexEqual] at belongs

def equation571InitialSupportBottomLineEmbedding
    (M : LabeledMolecule) (hLo : M.data.layers.bounds.ellLo = 1) :
    Equation571InitialVertex (initialLinkLabelSet M) ↪ M.data.BottomLayerLine where
  toFun vertex := by
    let line := (M.labels.linesLabeledByEquiv (initialLinkLabelSet M)
      (initialLinkLabelSet_subset_labelSet M)).symm vertex
    have linked : M.data.LineHasInitialLink M.wellFormed line.1 := by
      apply (mem_linesWithInitialLink M line.1).mp
      simpa only [linesLabeledBy_initialLinkLabelSet] using line.2
    refine ⟨line.1, ?_⟩
    obtain ⟨link, incident⟩ := linked
    exact M.data.line_mem_bottomLayer_of_initialLinkIncident_of_ellLo_eq_one
      M.wellFormed hLo link line.1 incident
  inj' := by
    intro first second equal
    apply (M.labels.linesLabeledByEquiv (initialLinkLabelSet M)
      (initialLinkLabelSet_subset_labelSet M)).symm.injective
    exact Subtype.ext (congrArg (fun line : M.data.BottomLayerLine => line.1) equal)

@[simp] theorem equation571InitialSupportBottomLineEmbedding_label
    (M : LabeledMolecule) (hLo : M.data.layers.bounds.ellLo = 1)
    (vertex : Equation571InitialVertex (initialLinkLabelSet M)) :
    M.labels (equation571InitialSupportBottomLineEmbedding M hLo vertex).1 = vertex.1 :=
  M.labels.linesLabeledByEquiv_symm_label (initialLinkLabelSet M)
    (initialLinkLabelSet_subset_labelSet M) vertex

theorem equation571CanonicalInitialLinkPair_map_line
    (M : LabeledMolecule) (hLo : M.data.layers.bounds.ellLo = 1)
    (link : M.data.incidence.Link) :
    M.data.links.linkLines M.wellFormed.lineEndWellFormed link =
      Sym2.map (fun vertex => (equation571InitialSupportBottomLineEmbedding M hLo vertex).1)
        (equation571CanonicalInitialLinkPair M link) := by
  apply Sym2.map.injective M.labels.injective
  change equation571InitialLinkLabelPair M link = _
  rw [Sym2.map_map]
  have functionsEqual :
      (fun vertex : Equation571InitialVertex (initialLinkLabelSet M) =>
        M.labels (equation571InitialSupportBottomLineEmbedding M hLo vertex).1) = Subtype.val := by
    funext vertex
    exact equation571InitialSupportBottomLineEmbedding_label M hLo vertex
  change equation571InitialLinkLabelPair M link =
    Sym2.map (fun vertex => M.labels (equation571InitialSupportBottomLineEmbedding M hLo vertex).1)
      (equation571CanonicalInitialLinkPair M link)
  rw [functionsEqual, equation571CanonicalInitialLinkPair_map_value]

def equation571CanonicalInitialPairEquivBottomLink
    (M : LabeledMolecule) (hLo : M.data.layers.bounds.ellLo = 1) :
    {pair : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) //
        pair ∈ equation571CanonicalInitialLinkPairs M} ≃
      M.data.BottomInitialLinkEdge M.wellFormed :=
  (equation571RawLinkEquivCanonicalInitialPair M).symm.trans
    (equation571BottomInitialLinkEquivOfLowestOne M hLo)

theorem equation571CanonicalInitialPairEquivBottomLink_endpoints
    (M : LabeledMolecule) (hLo : M.data.layers.bounds.ellLo = 1)
    (edge : {pair : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) //
      pair ∈ equation571CanonicalInitialLinkPairs M}) :
    M.data.bottomInitialLinkEndpoints M.wellFormed
        (equation571CanonicalInitialPairEquivBottomLink M hLo edge) =
      Sym2.map (equation571InitialSupportBottomLineEmbedding M hLo) edge.1 := by
  apply Sym2.map.injective Subtype.val_injective
  rw [equation571BottomInitialLinkEndpoints_map_value, Sym2.map_map]
  change M.data.links.linkLines M.wellFormed.lineEndWellFormed
      ((equation571RawLinkEquivCanonicalInitialPair M).symm edge) = _
  rw [equation571CanonicalInitialLinkPair_map_line M hLo]
  have pairEqual := congrArg Subtype.val
    ((equation571RawLinkEquivCanonicalInitialPair M).apply_symm_apply edge)
  change equation571CanonicalInitialLinkPair M
    ((equation571RawLinkEquivCanonicalInitialPair M).symm edge) = edge.1 at pairEqual
  rw [pairEqual]
  rfl

theorem equation571CanonicalInitialLinkPairs_isForest
    (M : LabeledMolecule) (hLo : M.data.layers.bounds.ellLo = 1)
    (hforest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) :
    (equation571InitialPairGraph (equation571CanonicalInitialLinkPairs M)).IsForest := by
  exact FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv_reverse
    (equation571InitialPairGraph (equation571CanonicalInitialLinkPairs M))
    (M.data.bottomInitialLinkMultigraph M.wellFormed)
    (equation571InitialSupportBottomLineEmbedding M hLo)
    (equation571CanonicalInitialPairEquivBottomLink M hLo)
    (equation571CanonicalInitialPairEquivBottomLink_endpoints M hLo) hforest

/-- The source forest summand is reconstructed from the actual bottom
forest on its exact incident-label support. No unrelated forest is chosen. -/
def equation571CanonicalInitialForest
    (M : LabeledMolecule) (hLo : M.data.layers.bounds.ellLo = 1)
    (hforest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) :
    Equation571InitialForestSummand (initialLinkLabelSet M) where
  pairs := equation571CanonicalInitialLinkPairs M
  forest := equation571CanonicalInitialLinkPairs_isForest M hLo hforest
  fullSupport := equation571CanonicalInitialLinkPairs_fullSupport M

@[simp] theorem equation571CanonicalInitialForest_pairs
    (M : LabeledMolecule) (hLo : M.data.layers.bounds.ellLo = 1)
    (hforest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) :
    (equation571CanonicalInitialForest M hLo hforest).pairs =
      equation571CanonicalInitialLinkPairs M := rfl

theorem equation571CanonicalInitialForest_realizes
    (M : LabeledMolecule) (hLo : M.data.layers.bounds.ellLo = 1)
    (hforest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) :
    (equation571CanonicalInitialForest M hLo hforest).Realizes M :=
  (equation571CanonicalInitialLinkPairs_labelImage M).symm

end

end Boltzmann.HardSphere
