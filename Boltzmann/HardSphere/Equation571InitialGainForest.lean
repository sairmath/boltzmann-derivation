module

public import Boltzmann.HardSphere.Equation588InitialForestSummandBridge
public import Boltzmann.Estimates.Proposition518Equation579UnorderedPenroseConstruction

/-!
# Initial forests with the author's isolated-vertex gain

The corrected initial forest has exactly the old unordered edge carrier,
but permits isolated vertices. Its gain set is derived from those edges.
The original no-isolated forest embeds without changing any edge. The
equation-(5.79) constructor retains precisely the selected `L2` edges on
`H1 ∪ p(L2)`; its isolated vertices are exactly `H1`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Combinatorics Boltzmann.Molecule Boltzmann.Estimates

noncomputable section

/-- The corrected initial forest. Isolated vertices are permitted, loops
are excluded by the unchanged literal forest predicate. -/
structure Equation571InitialGainForest (H0 : Finset ℕ) where
  pairs : Finset (Sym2 (Equation571InitialVertex H0))
  forest : (equation571InitialPairGraph pairs).IsForest

namespace Equation571InitialGainForest

abbrev Edge {H0 : Finset ℕ} (forest : Equation571InitialGainForest H0) :=
  {pair : Sym2 (Equation571InitialVertex H0) // pair ∈ forest.pairs}

/-- Natural labels of the actual isolated vertices, not additional data. -/
def gainSet {H0 : Finset ℕ} (forest : Equation571InitialGainForest H0) : Finset ℕ := by
  classical
  exact H0.filter fun label =>
    ¬ ∃ edge : forest.Edge, label ∈ Sym2.map Subtype.val edge.1

theorem mem_gainSet_iff {H0 : Finset ℕ} (forest : Equation571InitialGainForest H0)
    (label : ℕ) : label ∈ forest.gainSet ↔
      label ∈ H0 ∧ ¬ ∃ edge : forest.Edge, label ∈ Sym2.map Subtype.val edge.1 := by
  classical
  exact Finset.mem_filter

instance finite (H0 : Finset ℕ) : Finite (Equation571InitialGainForest H0) := by
  apply Finite.of_injective (fun forest : Equation571InitialGainForest H0 => forest.pairs)
  intro first second equal
  cases first
  cases second
  cases equal
  rfl

theorem edge_not_isDiag {H0 : Finset ℕ} (forest : Equation571InitialGainForest H0)
    (edge : forest.Edge) : ¬ edge.1.IsDiag := by
  classical
  let certificate := FiniteUndirectedMultigraph.rankedForestCertificateOfForest
    (equation571InitialPairGraph forest.pairs) forest.forest
  have endpoints : edge.1 =
      s(certificate.edgeParent edge, certificate.edgeChild edge) := certificate.connects edge
  rw [endpoints, Sym2.mk_isDiag_iff]
  intro equal
  have smaller := certificate.rank_decreases edge
  rw [equal] at smaller
  exact (Nat.lt_irrefl _) smaller

/-- The old no-isolated source is the empty-gain special case, with its
edge subtype definitionally unchanged. -/
def ofForest {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0) :
    Equation571InitialGainForest H0 :=
  ⟨forest.pairs, forest.forest⟩

theorem ofForest_gainSet {H0 : Finset ℕ} (forest : Equation571InitialForestSummand H0) :
    (ofForest forest).gainSet = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro label member
  obtain ⟨inH0, isolated⟩ := (mem_gainSet_iff _ _).mp member
  obtain ⟨pair, selected, incident⟩ := forest.fullSupport ⟨label, inH0⟩
  exact isolated ⟨⟨pair, selected⟩,
    Sym2.mem_map.mpr ⟨⟨label, inH0⟩, incident, rfl⟩⟩

private abbrev PenroseOutput {s : ℕ} (H1 : PaperLabelSubset s) :=
  {output : Equation579UnorderedPenroseForest H1 //
    output ∈ (equation579UnorderedPenroseSpecification H1).range
      (equation579UnorderedPenrosePossibleEdges H1)}

private abbrev SelectedEdge {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1) :=
  {edge : Equation579UnorderedPenroseEdge H1 //
    edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1}

private abbrev initialLabels {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1) :=
  ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
    (equation579UnorderedPenroseSpecification H1) F).1

private def rawPair {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1)
    (edge : SelectedEdge H1 F) : Sym2 ℕ :=
  Sym2.map Subtype.val edge.1.1

private theorem support_iff {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1)
    (label : ℕ) :
    label ∈ (equation579UnorderedPenroseEdgeRealization H1).particleSupport
      (equation579UnorderedPenroseSpecification H1) F ↔
    ∃ edge : SelectedEdge H1 F, label ∈ rawPair H1 F edge := by
  classical
  change label ∈ (Finset.univ : Finset (SelectedEdge H1 F)).biUnion
      (fun edge => edge.1.1.toFinset.image Subtype.val) ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Sym2.mem_toFinset, rawPair, Sym2.mem_map]

private theorem rawPair_mem {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1)
    (edge : SelectedEdge H1 F) (label : ℕ) (member : label ∈ rawPair H1 F edge) :
    label ∈ initialLabels H1 F := by
  exact Finset.mem_union_right _ ((support_iff H1 F label).mpr ⟨edge, member⟩)

private def attachedPair {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1)
    (edge : SelectedEdge H1 F) : Sym2 (Equation571InitialVertex (initialLabels H1 F)) :=
  (rawPair H1 F edge).attachWith (rawPair_mem H1 F edge)

private theorem attachedPair_map {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1)
    (edge : SelectedEdge H1 F) :
    Sym2.map Subtype.val (attachedPair H1 F edge) = rawPair H1 F edge :=
  Sym2.attachWith_map_subtypeVal _

private theorem attachedPair_injective {s : ℕ} (H1 : PaperLabelSubset s)
    (F : PenroseOutput H1) : Function.Injective (attachedPair H1 F) := by
  intro first second equal
  have rawEqual := congrArg (Sym2.map Subtype.val) equal
  rw [attachedPair_map, attachedPair_map] at rawEqual
  exact Subtype.ext (Subtype.ext (Sym2.map.injective Subtype.val_injective rawEqual))

private def selectedPairs {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1) :
    Finset (Sym2 (Equation571InitialVertex (initialLabels H1 F))) := by
  classical
  exact Finset.univ.image (attachedPair H1 F)

private def selectedEdgeEquiv {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1) :
    SelectedEdge H1 F ≃ {pair // pair ∈ selectedPairs H1 F} := by
  classical
  apply Equiv.ofBijective
    (fun edge => ⟨attachedPair H1 F edge, Finset.mem_image.mpr ⟨edge, Finset.mem_univ _, rfl⟩⟩)
  constructor
  · intro first second equal
    exact attachedPair_injective H1 F (congrArg Subtype.val equal)
  · intro pair
    obtain ⟨edge, _, equal⟩ := Finset.mem_image.mp pair.2
    exact ⟨edge, Subtype.ext equal⟩

private def selectedCertificate {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1) :=
  FiniteUndirectedMultigraph.rankedForestCertificateOfForest
    ((equation579UnorderedPenroseData H1).graphAt
      ((equation579UnorderedPenroseSpecification H1).selected F.1))
    (equation579UnorderedPenrose_specification_output_forest H1 F)

private def targetVertex {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1)
    (edge : SelectedEdge H1 F) (vertex : Equation579UnorderedPenroseVertex H1)
    (incident : vertex ∈ edge.1.1) : Equation571InitialVertex (initialLabels H1 F) :=
  ⟨vertex.1, rawPair_mem H1 F edge vertex.1 (Sym2.mem_map.mpr ⟨vertex, incident, rfl⟩)⟩

private def targetParent {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1)
    (edge : SelectedEdge H1 F) : Equation571InitialVertex (initialLabels H1 F) :=
  targetVertex H1 F edge ((selectedCertificate H1 F).edgeParent edge) (by
    change _ ∈ ((equation579UnorderedPenroseData H1).graphAt
      ((equation579UnorderedPenroseSpecification H1).selected F.1)).endpoints edge
    rw [(selectedCertificate H1 F).connects]
    exact Sym2.mem_mk_left _ _)

private def targetChild {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1)
    (edge : SelectedEdge H1 F) : Equation571InitialVertex (initialLabels H1 F) :=
  targetVertex H1 F edge ((selectedCertificate H1 F).edgeChild edge) (by
    change _ ∈ ((equation579UnorderedPenroseData H1).graphAt
      ((equation579UnorderedPenroseSpecification H1).selected F.1)).endpoints edge
    rw [(selectedCertificate H1 F).connects]
    exact Sym2.mem_mk_right _ _)

private def targetRank {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1)
    (vertex : Equation571InitialVertex (initialLabels H1 F)) : ℕ := by
  classical
  exact if existsVertex : ∃ source : Equation579UnorderedPenroseVertex H1,
      source.1 = vertex.1 then
    (selectedCertificate H1 F).rank (Classical.choose existsVertex)
  else 0

private theorem targetRank_read {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1)
    (edge : SelectedEdge H1 F) (vertex : Equation579UnorderedPenroseVertex H1)
    (incident : vertex ∈ edge.1.1) :
    targetRank H1 F (targetVertex H1 F edge vertex incident) =
      (selectedCertificate H1 F).rank vertex := by
  classical
  have existsVertex : ∃ source : Equation579UnorderedPenroseVertex H1,
      source.1 = (targetVertex H1 F edge vertex incident).1 := ⟨vertex, rfl⟩
  rw [targetRank, dite_eq_left existsVertex]
  exact congrArg _ (Subtype.ext (Classical.choose_spec existsVertex))

private theorem selectedPairs_forest {s : ℕ} (H1 : PaperLabelSubset s)
    (F : PenroseOutput H1) : (equation571InitialPairGraph (selectedPairs H1 F)).IsForest := by
  classical
  let equivalence := selectedEdgeEquiv H1 F
  apply FiniteUndirectedMultigraph.isForest_of_rankedCertificate
  exact {
    rank := targetRank H1 F
    edgeParent := fun edge => targetParent H1 F (equivalence.symm edge)
    edgeChild := fun edge => targetChild H1 F (equivalence.symm edge)
    connects := by
      intro edge
      apply Sym2.map.injective Subtype.val_injective
      have naming : rawPair H1 F (equivalence.symm edge) =
          Sym2.map Subtype.val edge.1 :=
        (attachedPair_map H1 F (equivalence.symm edge)).symm.trans
          (congrArg (fun pair => Sym2.map Subtype.val pair.1)
            (equivalence.apply_symm_apply edge))
      change Sym2.map Subtype.val edge.1 = _
      rw [← naming]
      have sourceEnds := (selectedCertificate H1 F).connects (equivalence.symm edge)
      change (equivalence.symm edge).1.1 = _ at sourceEnds
      rw [rawPair, sourceEnds]
      rfl
    rank_decreases := by
      intro edge
      change targetRank H1 F (targetVertex H1 F _ _ _) <
        targetRank H1 F (targetVertex H1 F _ _ _)
      rw [targetRank_read, targetRank_read]
      exact (selectedCertificate H1 F).rank_decreases (equivalence.symm edge)
    edgeChild_injective := by
      intro first second equal
      apply equivalence.symm.injective
      apply (selectedCertificate H1 F).edgeChild_injective
      have names : (targetChild H1 F (equivalence.symm first)).1 =
          (targetChild H1 F (equivalence.symm second)).1 :=
        congrArg (fun vertex : Equation571InitialVertex (initialLabels H1 F) => vertex.1) equal
      exact Subtype.ext names }

/-- The actual `(H1,L2)` source, retaining exactly the selected original
edges and adding the vertices of `H1` as isolated vertices. -/
def ofPenrose {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1) :
    Equation571InitialGainForest (initialLabels H1 F) :=
  ⟨selectedPairs H1 F, selectedPairs_forest H1 F⟩

/-- Every selected `L2` edge occurs exactly once in the corrected forest. -/
def ofPenroseEdgeEquiv {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1) :
    SelectedEdge H1 F ≃ (ofPenrose H1 F).Edge :=
  selectedEdgeEquiv H1 F

theorem ofPenroseEdgeEquiv_labelPair {s : ℕ} (H1 : PaperLabelSubset s)
    (F : PenroseOutput H1) (edge : SelectedEdge H1 F) :
    Sym2.map Subtype.val (ofPenroseEdgeEquiv H1 F edge).1 =
      Sym2.map Subtype.val edge.1.1 :=
  attachedPair_map H1 F edge

theorem ofPenrose_gainSet {s : ℕ} (H1 : PaperLabelSubset s) (F : PenroseOutput H1) :
    (ofPenrose H1 F).gainSet = H1.1 := by
  classical
  have incident (label : ℕ) :
      (∃ edge : (ofPenrose H1 F).Edge, label ∈ Sym2.map Subtype.val edge.1) ↔
      label ∈ (equation579UnorderedPenroseEdgeRealization H1).particleSupport
        (equation579UnorderedPenroseSpecification H1) F := by
    rw [support_iff]
    constructor
    · rintro ⟨edge, member⟩
      refine ⟨(ofPenroseEdgeEquiv H1 F).symm edge, ?_⟩
      have naming := ofPenroseEdgeEquiv_labelPair H1 F
        ((ofPenroseEdgeEquiv H1 F).symm edge)
      rw [Equiv.apply_symm_apply] at naming
      change label ∈ Sym2.map Subtype.val ((ofPenroseEdgeEquiv H1 F).symm edge).1.1
      exact naming ▸ member
    · rintro ⟨edge, member⟩
      refine ⟨ofPenroseEdgeEquiv H1 F edge, ?_⟩
      exact (ofPenroseEdgeEquiv_labelPair H1 F edge).symm ▸ member
  have disjoint := (equation579UnorderedPenroseEdgeRealization H1).disjoint_H1_particleSupport
    (equation579UnorderedPenroseSpecification H1) F
  ext label
  rw [mem_gainSet_iff, incident]
  change (label ∈ H1.1 ∪ _ ∧ _) ↔ _
  constructor
  · rintro ⟨member, absent⟩
    exact (Finset.mem_union.mp member).resolve_right absent
  · intro member
    exact ⟨Finset.mem_union_left _ member, (Finset.disjoint_left.mp disjoint) member⟩

end Equation571InitialGainForest
end
end Boltzmann.HardSphere
