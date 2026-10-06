module

public import Boltzmann.Molecule.InitialGainWeight
public import Boltzmann.Molecule.Section10.Proposition101Molecule
public import Boltzmann.Combinatorics.FiniteMultigraphForestEmbedding

/-!
# Propositions 10.1 and 10.4(8) with the original singleton gains

Replacement acts on the old linked support, which is exactly H0 minus
the selected initial-gain labels. Every gain keeps its original bottom
identity and scalar; it is not given a partner. The constructed graph on
all of H0 is a forest with these gain vertices isolated, and the same
candidate both majorizes the complete factor and supplies clause (8).

The old finite-size smallness and actual bottom forest assumptions are
retained. No new source estimate or terminal count is a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10.InitialGainNormalization

open Classical Boltzmann.HardSphere Boltzmann.Combinatorics
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The label of an original marked bottom end remembers that exact end. -/
theorem mem_gain_labels_iff (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (bottom : M.data.incidence.BottomEnd) :
    M.labels (M.data.incidence.lineOfEdge bottom.1) ∈ gain.labelSet M ↔
      bottom ∈ gain.ends := by
  constructor
  · intro member
    obtain ⟨original, belongs, sameLabel⟩ := Finset.mem_image.mp member
    have same : original = bottom := by
      apply M.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
      exact M.labels.injective sameLabel
    exact same ▸ belongs
  · intro member
    exact Finset.mem_image.mpr ⟨bottom, member, rfl⟩

theorem gain_label_not_linked (M : LabeledMolecule) (gain : InitialGainSet M.data)
    {bottom : M.data.incidence.BottomEnd} (marked : bottom ∈ gain.ends) :
    M.labels (M.data.incidence.lineOfEdge bottom.1) ∉ initialLinkLabelSet M := by
  intro supported
  obtain ⟨line, incident, sameLabel⟩ :=
    (mem_initialLinkLabelSet M (M.labels (M.data.incidence.lineOfEdge bottom.1))).mp supported
  have sameLine : line = M.data.incidence.lineOfEdge bottom.1 := M.labels.injective sameLabel
  have hasGain : gain.LineHasGain M.wellFormed (M.data.incidence.lineOfEdge bottom.1) := by
    simpa only [InitialGainSet.LineHasGain,
      M.wellFormed.lineEndWellFormed.bottomEndOf_lineOfEdge] using marked
  exact gain.not_linked_of_gain M.wellFormed _ hasGain (sameLine ▸ incident)

/-- The old link support and selected singleton labels are disjoint. -/
theorem support_disjoint (M : LabeledMolecule) (gain : InitialGainSet M.data) :
    Disjoint (initialLinkLabelSet M) (gain.labelSet M) := by
  apply Finset.disjoint_left.mpr
  intro label linked marked
  obtain ⟨bottom, belongs, rfl⟩ := Finset.mem_image.mp marked
  exact gain_label_not_linked M gain belongs linked

/-- This is the precise H0\G on which the old replacement is performed. -/
theorem support_sdiff_gain (M : LabeledMolecule) (gain : InitialGainSet M.data) :
    gain.supportLabelSet M \ gain.labelSet M = initialLinkLabelSet M := by
  ext label
  simp only [InitialGainSet.supportLabelSet, Finset.mem_sdiff, Finset.mem_union]
  have apart := Finset.disjoint_left.mp (support_disjoint M gain)
  aesop

/-- No replacement pair is incident to an originally selected gain. -/
theorem gain_not_incident (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {bottom : M.data.incidence.BottomEnd} (marked : bottom ∈ gain.ends) :
    ¬ ∃ pair ∈ initialLinkReplacementBottomPairs M lowest candidate, bottom ∈ pair := by
  rw [initialLinkReplacementBottomPairs_support_iff]
  exact gain_label_not_linked M gain marked

theorem gain_degree_zero (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    {bottom : M.data.incidence.BottomEnd} (marked : bottom ∈ gain.ends) :
    ((initialLinkReplacementBottomPairs M lowest candidate).filter
      (fun pair => bottom ∈ pair)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro pair member
  exact gain_not_incident M gain lowest candidate marked
    ⟨pair, (Finset.mem_filter.mp member).1, (Finset.mem_filter.mp member).2⟩

/-- Actual H0 support is unchanged by the edge normalization, including
the original singleton identities that are kept outside its edge family. -/
theorem normalized_support_iff (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (bottom : M.data.incidence.BottomEnd) :
    (bottom ∈ gain.ends ∨
      ∃ pair ∈ initialLinkReplacementBottomPairs M lowest candidate, bottom ∈ pair) ↔
      M.labels (M.data.incidence.lineOfEdge bottom.1) ∈ gain.supportLabelSet M := by
  rw [initialLinkReplacementBottomPairs_support_iff, InitialGainSet.supportLabelSet,
    Finset.mem_union, mem_gain_labels_iff]
  exact or_comm

/-- Author-corrected Proposition 10.4(8): a supported original bottom end
either keeps its gain or has exactly one or two actual replacement links. -/
theorem clause_eight (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (bottom : M.data.incidence.BottomEnd)
    (supported : M.labels (M.data.incidence.lineOfEdge bottom.1) ∈ gain.supportLabelSet M) :
    bottom ∈ gain.ends ∨
      ((initialLinkReplacementBottomPairs M lowest candidate).filter
        (fun pair => bottom ∈ pair)).card = 1 ∨
      ((initialLinkReplacementBottomPairs M lowest candidate).filter
        (fun pair => bottom ∈ pair)).card = 2 := by
  rcases Finset.mem_union.mp supported with linked | marked
  · let vertex : Equation571InitialVertex (initialLinkLabelSet M) := ⟨_, linked⟩
    have same : initialLinkReplacementBottomEmbedding M lowest vertex = bottom := by
      apply M.wellFormed.lineEndWellFormed.lineEquivBottomEnd.symm.injective
      apply M.labels.injective
      exact initialLinkReplacementBottomEmbedding_label M lowest vertex
    exact Or.inr (same ▸ initialLinkReplacementBottomPairs_degree M lowest candidate vertex)
  · exact Or.inl ((mem_gain_labels_iff M gain bottom).mp marked)

/-- Inclusion of the linked support into the complete corrected H0. -/
def supportEmbedding (M : LabeledMolecule) (gain : InitialGainSet M.data) :
    Equation571InitialVertex (initialLinkLabelSet M) ↪
      Equation571InitialVertex (gain.supportLabelSet M) where
  toFun vertex := ⟨vertex.1, Finset.mem_union_left _ vertex.2⟩
  inj' := by
    intro first second equal
    apply Subtype.ext
    exact congrArg (fun vertex : Equation571InitialVertex (gain.supportLabelSet M) =>
      vertex.1) equal

/-- The actual normalized edge identities on all of H0. The gain vertices
are present as vertices; no diagonal or virtual edge is added for them. -/
def graph (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) :
    FiniteUndirectedMultigraph (Equation571InitialVertex (gain.supportLabelSet M))
      {pair // pair ∈ candidate.pairs} where
  endpoints edge := Sym2.map (supportEmbedding M gain) edge.1

theorem graph_isForest (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)))
    (forest : candidate.graph.IsForest) : (graph M gain candidate).IsForest := by
  exact FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv
    candidate.graph (graph M gain candidate) (supportEmbedding M gain)
    (Equiv.refl _) (fun _ => rfl) forest

/-- The old physical pair factor times the very same original gain scalar. -/
def factor (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (labels : NormalizedLineLabeling M.data.incidence)
    (boundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
      InitialLinkBoundaryConvention)
    {d : ℕ} (epsilon : ℝ) (z : Boltzmann.Configuration d M.data.incidence.lineCount)
    (candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M))) : ℝ :=
  gain.factor d epsilon * initialLinkReplacementFactor M lowest labels boundary epsilon z candidate

/-- One constructed candidate simultaneously has the whole-H0 forest,
unchanged linked components, exact degree branch and complete-factor majorant. -/
theorem exists_normalization (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (labels : NormalizedLineLabeling M.data.incidence)
    (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
      InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet M).card)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    ∃ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
      (graph M gain candidate).IsForest ∧
      (∀ first second, candidate.graph.SameComponent first second ↔
        (equation571InitialPairGraph (equation571CanonicalInitialLinkPairs M)).SameComponent
          first second) ∧
      (∀ bottom : M.data.incidence.BottomEnd,
        M.labels (M.data.incidence.lineOfEdge bottom.1) ∈ gain.supportLabelSet M →
          bottom ∈ gain.ends ∨
          ((initialLinkReplacementBottomPairs M lowest candidate).filter
            (fun pair => bottom ∈ pair)).card = 1 ∨
          ((initialLinkReplacementBottomPairs M lowest candidate).filter
            (fun pair => bottom ∈ pair)).card = 2) ∧
      gain.fullInitialFactor M.wellFormed labels oldBoundary epsilon z ≤
        factor M gain lowest labels newBoundary epsilon z candidate := by
  obtain ⟨candidate, acyclic, components, majorant⟩ :=
    exists_initialLinkReplacementFactor_majorant M lowest forest labels oldBoundary
      newBoundary positive small supportSmall z
  refine ⟨candidate, graph_isForest M gain candidate acyclic, components,
    clause_eight M gain lowest candidate, ?_⟩
  exact mul_le_mul_of_nonneg_left majorant (gain.factor_pos d positive).le

/-- Equation (10.1) keeps the same finite replacement family and all
original singleton factors, so its counting bound needs no extra choices. -/
theorem full_factor_le_replacement_sum
    (M : LabeledMolecule) (gain : InitialGainSet M.data)
    (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (labels : NormalizedLineLabeling M.data.incidence)
    (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
      InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet M).card)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    gain.fullInitialFactor M.wellFormed labels oldBoundary epsilon z ≤
      ∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
        factor M gain lowest labels newBoundary epsilon z candidate := by
  have majorant := initialLinkFactor_le_replacement_sum M lowest forest labels oldBoundary
    newBoundary positive small supportSmall z
  unfold InitialGainSet.fullInitialFactor factor
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left majorant (gain.factor_pos d positive).le

end
end Boltzmann.Molecule.Section10.InitialGainNormalization
