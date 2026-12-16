module

public import Boltzmann.Molecule.Section10.InitialGainNormalization
public import Boltzmann.Estimates.Prop1217EffectiveLinkEndpointDegree
public import Boltzmann.Molecule.Cutting.Prop123Count

/-!
# The actual same-incidence molecule of a forest replacement

Only forest replacements with the original component partition are used.
Their edge count equals the original link identity count. Thus relinking
changes only InitialLinkData; the incidence, layers, clocks, collision
source, and epsilon normalizer retain their literal original carriers.
The original selected gains remain unlinked. Exact F membership and the
relaxed-distance analytic input must still be connected separately.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92InitialLinkCandidateData

open Classical Boltzmann.Molecule Boltzmann.Molecule.Section10 Boltzmann.HardSphere
open Boltzmann.Combinatorics

noncomputable section

/-- The actual 10.1 candidates compatible with the original source forest. -/
def Candidate (M : LabeledMolecule) :=
  {candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)) //
    candidate.graph.IsForest ∧ ∀ first second,
      candidate.graph.SameComponent first second ↔
        (equation571InitialPairGraph (equation571CanonicalInitialLinkPairs M)).SameComponent
          first second}

instance candidateFintype (M : LabeledMolecule) : Fintype (Candidate M) := by
  unfold Candidate
  exact Fintype.ofFinite _

/-- Equal component partitions in two forests force equal actual edge counts. -/
theorem card_replacement_edges_eq_original
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) (candidate : Candidate M) :
    Fintype.card (InitialLinkReplacementEdge M candidate.1) =
      Fintype.card M.data.incidence.Link := by
  let old := equation571InitialPairGraph (equation571CanonicalInitialLinkPairs M)
  have sameComponents : Fintype.card candidate.1.graph.Component = Fintype.card old.Component :=
    Fintype.card_congr (Quotient.congrRight candidate.2.2)
  have newZero := candidate.1.graph.circuitRank_eq_zero_iff_isForest.mpr candidate.2.1
  have oldZero := old.circuitRank_eq_zero_iff_isForest.mpr
    (equation571CanonicalInitialLinkPairs_isForest M lowest forest)
  have oldEdges := Fintype.card_congr (equation571RawLinkEquivCanonicalInitialPair M)
  unfold FiniteUndirectedMultigraph.circuitRank at newZero oldZero
  change (Fintype.card (InitialLinkReplacementEdge M candidate.1) : ℤ) -
    (Fintype.card (Equation571InitialVertex (initialLinkLabelSet M)) : ℤ) +
    (Fintype.card candidate.1.graph.Component : ℤ) = 0 at newZero
  change (Fintype.card {pair : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) //
    pair ∈ equation571CanonicalInitialLinkPairs M} : ℤ) -
    (Fintype.card (Equation571InitialVertex (initialLinkLabelSet M)) : ℤ) +
    (Fintype.card old.Component : ℤ) = 0 at oldZero
  omega

/-- Choose only an identity enumeration of the new links; no old/new
endpoint preservation is asserted. -/
def linkEquiv (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) (candidate : Candidate M) :
    M.data.incidence.Link ≃ InitialLinkReplacementEdge M candidate.1 :=
  Fintype.equivOfCardEq (card_replacement_edges_eq_original M lowest forest candidate).symm

/-- Relink on the unchanged raw incidence and unchanged physical layers. -/
def data (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) (candidate : Candidate M) :
    MoleculeData where
  incidence := M.data.incidence
  layers := M.data.layers
  links := ⟨fun link => initialLinkReplacementBottomEndpoints M lowest candidate.1
    (linkEquiv M lowest forest candidate link)⟩

private theorem replacement_bottom_starts_at_one
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (vertex : Equation571InitialVertex (initialLinkLabelSet M)) :
    (M.data.layers.startLayerOfBottomEnd
      (initialLinkReplacementBottomEmbedding M lowest vertex)).1 = 1 := by
  let bottom := initialLinkReplacementBottomEmbedding M lowest vertex
  have supported : M.labels (M.data.incidence.lineOfEdge bottom.1) ∈ initialLinkLabelSet M := by
    rw [initialLinkReplacementBottomEmbedding_label]
    exact vertex.2
  obtain ⟨line, incident, same⟩ := (mem_initialLinkLabelSet M _).mp supported
  have equal : line = M.data.incidence.lineOfEdge bottom.1 := M.labels.injective same
  rw [equal] at incident
  obtain ⟨link, atLine⟩ := incident
  simpa only [LayerData.startLayerOfBottomEnd] using
    M.wellFormed.initialLinkWellFormed.startLayer_eq_one_of_lineIncident
      M.wellFormed.lineEndWellFormed atLine

/-- All physical and geometric certificates are reused; only the original
initial-link certificate is rederived from the true replacement endpoints. -/
theorem wellFormed (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) (candidate : Candidate M) :
    (data M lowest forest candidate).WellFormed where
  linePathWellFormed := M.wellFormed.linePathWellFormed
  atomsHaveTwoTopPorts := M.wellFormed.atomsHaveTwoTopPorts
  atomsHaveTwoBottomPorts := M.wellFormed.atomsHaveTwoBottomPorts
  parentAcyclic := M.wellFormed.parentAcyclic
  layerWellFormed := M.wellFormed.layerWellFormed
  initialLinkWellFormed :=
    { linkEnds_injective :=
        (initialLinkReplacementBottomEndpoints_injective M lowest candidate.1).comp
          (linkEquiv M lowest forest candidate).injective
      ellLo_eq_one := fun _ => lowest
      endpoints_start_at_one := by
        intro link bottom incident
        obtain ⟨vertex, _belongs, same⟩ := Sym2.mem_map.mp incident
        exact same ▸ replacement_bottom_starts_at_one M lowest vertex }

/-- The reset raw link identities satisfy the degree bound required by I2. -/
theorem atMostTwoLinksPerEnd
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) (candidate : Candidate M) :
    (data M lowest forest candidate).AtMostTwoLinksPerEnd := by
  intro bottom
  let target := data M lowest forest candidate
  let endpoints := fun link => target.links.linkEnds link
  have injective : Function.Injective endpoints :=
    (wellFormed M lowest forest candidate).initialLinkWellFormed.linkEnds_injective
  have image : (target.linksAt bottom).image endpoints =
      (initialLinkReplacementBottomPairs M lowest candidate.1).filter
        (fun pair => bottom ∈ pair) := by
    ext pair
    constructor
    · intro member
      obtain ⟨link, belongs, rfl⟩ := Finset.mem_image.mp member
      refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp belongs).2⟩
      exact Finset.mem_image.mpr
        ⟨(linkEquiv M lowest forest candidate link).1,
          (linkEquiv M lowest forest candidate link).2, rfl⟩
    · intro member
      obtain ⟨belongs, incident⟩ := Finset.mem_filter.mp member
      obtain ⟨original, originalMember, rfl⟩ := Finset.mem_image.mp belongs
      let edge : InitialLinkReplacementEdge M candidate.1 := ⟨original, originalMember⟩
      let link := (linkEquiv M lowest forest candidate).symm edge
      have read : endpoints link = initialLinkReplacementBottomEndpoints M lowest candidate.1 edge := by
        dsimp only [endpoints, target, data, link]
        rw [Equiv.apply_symm_apply]
      refine Finset.mem_image.mpr ⟨link, ?_, read⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change bottom ∈ endpoints link
      rw [read]
      exact incident
  have bound := q1217_effective_bottom_degree_le_two M lowest candidate.1 bottom
  have cardImage := congrArg Finset.card image
  rw [Finset.card_image_of_injective _ injective] at cardImage
  exact cardImage.le.trans bound

/-- The same selected original gains on the relinked source. No new mark,
partner or factor is introduced by the link normalization. -/
def gain (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) (candidate : Candidate M)
    (original : InitialGainSet M.data) : InitialGainSet (data M lowest forest candidate) where
  ends := original.ends
  lowestLayer := original.lowestLayer
  startsAtOne := original.startsAtOne
  unlinked := by
    intro bottom marked link incident
    exact InitialGainNormalization.gain_not_incident M original lowest candidate.1 marked
      ⟨initialLinkReplacementBottomEndpoints M lowest candidate.1
        (linkEquiv M lowest forest candidate link),
        Finset.mem_image.mpr
          ⟨(linkEquiv M lowest forest candidate link).1,
            (linkEquiv M lowest forest candidate link).2, rfl⟩,
        incident⟩

/-- The original scalar is preserved literally, so later consumers still
pay each selected gain only once. -/
theorem gain_factor_eq_original
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) (candidate : Candidate M)
    (original : InitialGainSet M.data) (d : ℕ) (epsilon : ℝ) :
    (gain M lowest forest candidate original).factor d epsilon = original.factor d epsilon := rfl

/-- The normalized literal labeled molecule preserves every original label. -/
def molecule (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) (candidate : Candidate M) :
    LabeledMolecule :=
  ⟨data M lowest forest candidate, wellFormed M lowest forest candidate, M.labels⟩

private def replacementForest (M : LabeledMolecule) (candidate : Candidate M) :
    Equation571InitialForestSummand (initialLinkLabelSet M) where
  pairs := candidate.1.pairs
  forest := candidate.2.1
  fullSupport := by
    intro vertex
    obtain ⟨other, _different, member⟩ := candidate.1.exists_other vertex
    exact ⟨Sym2.mk vertex other, member, Sym2.mem_mk_left _ _⟩

private theorem normalized_label_pair
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) (candidate : Candidate M)
    (link : M.data.incidence.Link) :
    equation571InitialLinkLabelPair (molecule M lowest forest candidate) link =
      Sym2.map Subtype.val (linkEquiv M lowest forest candidate link).1 := by
  have read (pair : Sym2 M.data.incidence.BottomEnd) :
      Sym2.map M.labels
        ((wellFormed M lowest forest candidate).lineEndWellFormed.bottomEndPairEquivLinePair
          pair) =
        Sym2.map (fun bottom => M.labels (M.data.incidence.lineOfEdge bottom.1)) pair := by
    induction pair using Sym2.inductionOn
    rfl
  change Sym2.map M.labels
    ((wellFormed M lowest forest candidate).lineEndWellFormed.bottomEndPairEquivLinePair
      (initialLinkReplacementBottomEndpoints M lowest candidate.1
        (linkEquiv M lowest forest candidate link))) = _
  rw [read]
  exact initialLinkReplacementBottomEndpoints_labels M lowest candidate.1
    (linkEquiv M lowest forest candidate link)

private theorem replacement_realizes
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) (candidate : Candidate M) :
    (replacementForest M candidate).Realizes (molecule M lowest forest candidate) := by
  ext pair
  constructor
  · intro member
    obtain ⟨link, _all, rfl⟩ := Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨(linkEquiv M lowest forest candidate link).1,
      (linkEquiv M lowest forest candidate link).2,
      (normalized_label_pair M lowest forest candidate link).symm⟩
  · intro member
    obtain ⟨original, belongs, rfl⟩ := Finset.mem_image.mp member
    let edge : InitialLinkReplacementEdge M candidate.1 := ⟨original, belongs⟩
    let link := (linkEquiv M lowest forest candidate).symm edge
    refine Finset.mem_image.mpr ⟨link, Finset.mem_univ _, ?_⟩
    rw [normalized_label_pair, show linkEquiv M lowest forest candidate link = edge from
      (linkEquiv M lowest forest candidate).apply_symm_apply edge]

/-- Every selected forest replacement is a genuine bottom forest on the
original complete bottom-line carrier, including unsupported isolated lines. -/
theorem bottomInitialLinkGraphIsForest
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) (candidate : Candidate M) :
    (data M lowest forest candidate).BottomInitialLinkGraphIsForest
      (wellFormed M lowest forest candidate) :=
  (replacementForest M candidate).bottomInitialLinkGraphIsForest_of_realizes
    (molecule M lowest forest candidate) (replacement_realizes M lowest forest candidate) lowest

/-- The linked support labels are preserved by the actual relinking. -/
theorem initialLinkLabelSet_eq_original
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed) (candidate : Candidate M) :
    initialLinkLabelSet (molecule M lowest forest candidate) = initialLinkLabelSet M :=
  (replacementForest M candidate).initialLinkLabelSet_eq_of_realizes
    (molecule M lowest forest candidate) (replacement_realizes M lowest forest candidate)

/-- The existing true 10.1 producer selects an element of this fixed family;
its original complete gain weight has the same real pointwise majorant. -/
theorem exists_candidate_majorant
    (M : LabeledMolecule) (lowest : M.data.layers.bounds.ellLo = 1)
    (forest : M.data.BottomInitialLinkGraphIsForest M.wellFormed)
    (original : InitialGainSet M.data) (labels : NormalizedLineLabeling M.data.incidence)
    (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
    (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
      InitialLinkBoundaryConvention)
    {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (supportSmall : InitialLinkSupportSmall d epsilon (initialLinkLabelSet M).card)
    (z : Boltzmann.Configuration d M.data.incidence.lineCount) :
    ∃ candidate : Candidate M,
      original.fullInitialFactor M.wellFormed labels oldBoundary epsilon z ≤
        InitialGainNormalization.factor M original lowest labels newBoundary epsilon z candidate.1 := by
  obtain ⟨candidate, acyclic, components, majorant⟩ :=
    exists_initialLinkReplacementFactor_majorant M lowest forest labels oldBoundary newBoundary
      positive small supportSmall z
  exact ⟨⟨candidate, acyclic, components⟩,
    mul_le_mul_of_nonneg_left majorant (original.factor_pos d positive).le⟩

end

end Boltzmann.Estimates.Section92InitialLinkCandidateData
