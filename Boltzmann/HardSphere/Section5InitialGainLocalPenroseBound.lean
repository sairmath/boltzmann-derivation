module

public import Boltzmann.HardSphere.Section5InitialGainLocalGraphBound
public import Boltzmann.Combinatorics.RootedTruncatedPenroseBridge
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The fixed-tail signed graph sum and its actual Penrose forest bound

The graph gain set is its literal set of isolated head labels. The concrete
all-roots Penrose map is used above its finite vertex count, so it preserves
every component and therefore every isolated vertex. Consequently the
condition that the isolated set equals the fixed tail-hit set is constant
on each Penrose fiber. The exact signed fiber sum has absolute value at
most one. Distinct outputs retain distinct original pair sets.

This is finite algebra before the normalized tail integral. In particular
no termwise absolute-value bound over the original graphs is substituted
for the signed Penrose fiber sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainLocalPenroseBound

open Classical Boltzmann.Combinatorics Section5InitialGainLocalGraphBound
open scoped BigOperators

noncomputable section

variable {H0 : Finset ℕ}

private abbrev Vertex := Equation571InitialVertex H0

/-- Labels incident to an actual head-head graph edge. -/
def initialGraphSupport (G : Finset (Sym2 (Vertex (H0 := H0)))) : Finset ℕ :=
  G.biUnion fun pair => pair.toFinset.image Subtype.val

/-- Isolated vertices on the whole original head set. -/
def initialGraphGainSet (G : Finset (Sym2 (Vertex (H0 := H0)))) : Finset ℕ :=
  H0 \ initialGraphSupport G

/-- The actual local finite-subset polynomial after factoring the tail
non-overlap indicator and the common initial density tensor. -/
def localSubsetPolynomial (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ) : ℝ :=
  ∑ J ∈ H0.powerset, (-1 : ℝ) ^ (H0 \ J).card *
    if Disjoint J B ∧ (∀ pair ∈ A, ¬ ∀ vertex ∈ pair, vertex.1 ∈ J) then 1 else 0

/-- The graph expansion with the exact fixed-tail hit set. The subset
polynomial equals this expression times `(-1)^|B|` when `B ⊆ H0`. -/
def localFullSupportSignedSum (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ) : ℝ :=
  ∑ G ∈ A.powerset, if initialGraphGainSet G = B then (-1 : ℝ) ^ G.card else 0

private theorem support_subset (G : Finset (Sym2 (Vertex (H0 := H0)))) :
    initialGraphSupport G ⊆ H0 := by
  intro label member
  obtain ⟨pair, _, incident⟩ := Finset.mem_biUnion.mp member
  obtain ⟨vertex, _, equal⟩ := Finset.mem_image.mp incident
  exact equal ▸ vertex.2

private theorem mem_support (G : Finset (Sym2 (Vertex (H0 := H0))))
    (vertex : Vertex (H0 := H0)) :
    vertex.1 ∈ initialGraphSupport G ↔ ∃ pair ∈ G, vertex ∈ pair := by
  constructor
  · intro member
    obtain ⟨pair, selected, incident⟩ := Finset.mem_biUnion.mp member
    obtain ⟨other, belongs, equal⟩ := Finset.mem_image.mp incident
    have same : other = vertex := Subtype.ext equal
    exact ⟨pair, selected, same ▸ Sym2.mem_toFinset.mp belongs⟩
  · rintro ⟨pair, selected, incident⟩
    exact Finset.mem_biUnion.mpr ⟨pair, selected,
      Finset.mem_image.mpr ⟨vertex, Sym2.mem_toFinset.mpr incident, rfl⟩⟩

private abbrev Edge (A : Finset (Sym2 (Vertex (H0 := H0)))) := {pair // pair ∈ A}

private noncomputable instance edgeOrder (A : Finset (Sym2 (Vertex (H0 := H0)))) :
    LinearOrder (Edge A) := (Fintype.equivFin (Edge A)).linearOrder

private def data (A : Finset (Sym2 (Vertex (H0 := H0)))) :
    RootedTruncatedPenroseData (Vertex (H0 := H0)) (Edge A) (Vertex (H0 := H0)) where
  clusterGraph := { endpoints := fun edge => edge.1 }
  rootCluster := id

private def threshold : ℕ := Fintype.card (Vertex (H0 := H0)) + 2

private theorem certificate (A : Finset (Sym2 (Vertex (H0 := H0)))) :
    RootedTruncatedPenroseData.RootedTruncatedPenroseCertificate (data A)
      (threshold (H0 := H0)) := ⟨by unfold threshold; omega⟩

private abbrev Output (A : Finset (Sym2 (Vertex (H0 := H0)))) :=
  (data A).SelectionForest (threshold (H0 := H0)) Finset.univ

private def specification (A : Finset (Sym2 (Vertex (H0 := H0)))) :
    PenroseMapSpecification (Finset.univ : Finset (Edge A)) (Output A) :=
  (certificate A).toPenroseMapSpecification

private def rawPairs {A : Finset (Sym2 (Vertex (H0 := H0)))} (G : Finset (Edge A)) :
    Finset (Sym2 (Vertex (H0 := H0))) := G.image Subtype.val

private theorem rawPairs_injective (A : Finset (Sym2 (Vertex (H0 := H0)))) :
    Function.Injective (rawPairs (A := A)) := by
  intro first second equal
  ext edge
  have membership := Iff.of_eq (congrArg (fun pairs => edge.1 ∈ pairs) equal)
  simpa only [rawPairs, Finset.mem_image, Subtype.val_inj, exists_eq_right] using membership

private theorem rawPairs_subset {A : Finset (Sym2 (Vertex (H0 := H0)))}
    (G : Finset (Edge A)) : rawPairs G ⊆ A := by
  intro pair member
  obtain ⟨edge, _, equal⟩ := Finset.mem_image.mp member
  exact equal ▸ edge.2

private theorem rawPairs_powerset (A : Finset (Sym2 (Vertex (H0 := H0)))) :
    (Finset.univ.powerset.image (rawPairs (A := A))) = A.powerset := by
  ext G
  constructor
  · intro member
    obtain ⟨source, _, equal⟩ := Finset.mem_image.mp member
    exact Finset.mem_powerset.mpr (equal ▸ rawPairs_subset source)
  · intro member
    have included := Finset.mem_powerset.mp member
    let source : Finset (Edge A) := Finset.univ.filter fun edge => edge.1 ∈ G
    refine Finset.mem_image.mpr ⟨source, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    ext pair
    constructor
    · intro belongs
      obtain ⟨edge, kept, equal⟩ := Finset.mem_image.mp belongs
      exact equal ▸ (Finset.mem_filter.mp kept).2
    · intro belongs
      exact Finset.mem_image.mpr ⟨⟨pair, included belongs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, belongs⟩, rfl⟩

private theorem fullSupportSum_edgeCarrier (A : Finset (Sym2 (Vertex (H0 := H0))))
    (B : Finset ℕ) : localFullSupportSignedSum A B =
      ∑ G ∈ (Finset.univ : Finset (Edge A)).powerset,
        if initialGraphGainSet (rawPairs G) = B then (-1 : ℝ) ^ G.card else 0 := by
  rw [localFullSupportSignedSum, ← rawPairs_powerset A,
    Finset.sum_image (fun first _ second _ equal => rawPairs_injective A equal)]
  apply Finset.sum_congr rfl
  intro G _
  have card : (rawPairs G).card = G.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  rw [card]

private theorem incident_iff_reachable_ne
    {V E : Type*} [Fintype V] [Fintype E]
    (G : FiniteUndirectedMultigraph V E)
    (loopFree : ∀ edge, ¬ (G.endpoints edge).IsDiag) (vertex : V) :
    (∃ edge, vertex ∈ G.endpoints edge) ↔
      ∃ other, vertex ≠ other ∧ G.simpleGraph.Reachable vertex other := by
  constructor
  · rintro ⟨edge, incident⟩
    obtain ⟨other, endpoints⟩ := Sym2.mem_iff_exists.mp incident
    have distinct : vertex ≠ other := by
      intro equal
      apply loopFree edge
      rw [endpoints, equal]
      exact Sym2.mk_isDiag_iff.mpr rfl
    exact ⟨other, distinct,
      ((G.simpleGraph_adj vertex other).mpr ⟨distinct, edge, endpoints⟩).reachable⟩
  · rintro ⟨other, distinct, ⟨path⟩⟩
    have adjacent := path.adj_snd (SimpleGraph.Walk.not_nil_of_ne distinct)
    obtain ⟨_, edge, endpoints⟩ := (G.simpleGraph_adj vertex path.snd).mp adjacent
    refine ⟨edge, ?_⟩
    rw [endpoints]
    exact Sym2.mem_mk_left _ _

private theorem graph_support (A : Finset (Sym2 (Vertex (H0 := H0))))
    (G : Finset (Edge A)) (vertex : Vertex (H0 := H0)) :
    vertex.1 ∈ initialGraphSupport (rawPairs G) ↔
      ∃ edge, vertex ∈ ((data A).graphAt G).endpoints edge := by
  rw [mem_support]
  constructor
  · rintro ⟨pair, member, incident⟩
    obtain ⟨edge, selected, equal⟩ := Finset.mem_image.mp member
    refine ⟨⟨edge, selected⟩, ?_⟩
    change vertex ∈ edge.1
    rw [equal]
    exact incident
  · rintro ⟨edge, incident⟩
    exact ⟨edge.1.1, Finset.mem_image.mpr ⟨edge.1, edge.2, rfl⟩, incident⟩

private theorem component_selection_eq (A : Finset (Sym2 (Vertex (H0 := H0))))
    (G : Finset (Edge A)) (vertex : Vertex (H0 := H0)) :
    (data A).rootComponentVertices ((data A).selection (threshold (H0 := H0)) G) vertex =
      (data A).rootComponentVertices G vertex := by
  apply (data A).rootComponent_selection_eq_of_no_oversized
  intro candidate oversized
  have bounded : ((data A).rootComponentVertices G candidate).card ≤
      Fintype.card (Vertex (H0 := H0)) := by
    simpa using Finset.card_le_univ ((data A).rootComponentVertices G candidate)
  have lower := oversized.2
  unfold threshold at lower
  omega

private theorem selection_reachable_iff (A : Finset (Sym2 (Vertex (H0 := H0))))
    (G : Finset (Edge A)) (first second : Vertex (H0 := H0)) :
    ((data A).graphAt ((data A).selection (threshold (H0 := H0)) G)).simpleGraph.Reachable
        first second ↔ ((data A).graphAt G).simpleGraph.Reachable first second := by
  rw [FiniteUndirectedMultigraph.simpleGraph_reachable_iff,
    FiniteUndirectedMultigraph.simpleGraph_reachable_iff]
  have selected := (data A).mem_rootComponentVertices_iff
    ((data A).selection (threshold (H0 := H0)) G) first second
  have original := (data A).mem_rootComponentVertices_iff G first second
  rw [component_selection_eq A G first] at selected
  exact selected.symm.trans original

private theorem selection_gainSet_eq (A : Finset (Sym2 (Vertex (H0 := H0))))
    (loopFree : ∀ pair ∈ A, ¬ pair.IsDiag) (G : Finset (Edge A)) :
    initialGraphGainSet (rawPairs ((data A).selection (threshold (H0 := H0)) G)) =
      initialGraphGainSet (rawPairs G) := by
  have supportEq : initialGraphSupport (rawPairs ((data A).selection (threshold (H0 := H0)) G)) =
      initialGraphSupport (rawPairs G) := by
    ext label
    by_cases member : label ∈ H0
    · let vertex : Vertex (H0 := H0) := ⟨label, member⟩
      change vertex.1 ∈ _ ↔ vertex.1 ∈ _
      rw [graph_support, graph_support,
        incident_iff_reachable_ne _ (fun edge => loopFree _ edge.1.2),
        incident_iff_reachable_ne _ (fun edge => loopFree _ edge.1.2)]
      exact exists_congr fun other => and_congr_right fun _ => selection_reachable_iff A G vertex other
    · exact iff_of_false (fun present => member (support_subset _ present))
        (fun present => member (support_subset _ present))
  exact congrArg (fun support => H0 \ support) supportEq

private def outputEdgeEquiv (A : Finset (Sym2 (Vertex (H0 := H0))))
    (G : Finset (Edge A)) :
    {edge // edge ∈ G} ≃ {pair // pair ∈ rawPairs G} := by
  apply Equiv.ofBijective
    (fun edge => ⟨edge.1.1, Finset.mem_image.mpr ⟨edge.1, edge.2, rfl⟩⟩)
  constructor
  · intro first second equal
    exact Subtype.ext (Subtype.ext (congrArg
      (fun edge : {pair // pair ∈ rawPairs G} => edge.1) equal))
  · intro pair
    obtain ⟨edge, member, equal⟩ := Finset.mem_image.mp pair.2
    exact ⟨⟨edge, member⟩, Subtype.ext equal⟩

private def outputForest (A : Finset (Sym2 (Vertex (H0 := H0))))
    (F : Output A) : Equation571InitialGainForest H0 where
  pairs := rawPairs F.1
  forest := by
    apply FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv
      ((data A).graphAt F.1) (equation571InitialPairGraph (rawPairs F.1))
      (Function.Embedding.refl _) (outputEdgeEquiv A F.1)
    · intro edge
      change edge.1.1 = Sym2.map (fun vertex : Vertex (H0 := H0) => vertex) edge.1.1
      rw [Sym2.map_id']
      rfl
    · exact (certificate A).output_forest F

private theorem outputForest_gainSet (A : Finset (Sym2 (Vertex (H0 := H0))))
    (F : Output A) : (outputForest A F).gainSet = initialGraphGainSet (rawPairs F.1) := by
  ext label
  rw [(outputForest A F).mem_gainSet_iff, initialGraphGainSet, Finset.mem_sdiff]
  apply and_congr_right
  intro member
  apply not_congr
  rw [mem_support _ (⟨label, member⟩ : Vertex (H0 := H0))]
  constructor
  · rintro ⟨edge, incident⟩
    obtain ⟨vertex, belongs, equal⟩ := Sym2.mem_map.mp incident
    have same : vertex = (⟨label, member⟩ : Vertex (H0 := H0)) := Subtype.ext equal
    exact ⟨edge.1, edge.2, same ▸ belongs⟩
  · rintro ⟨pair, selected, incident⟩
    exact ⟨⟨pair, selected⟩, Sym2.mem_map.mpr ⟨⟨label, member⟩, incident, rfl⟩⟩

private abbrev RetainedOutput (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ) :=
  {F : Output A // F ∈ (specification A).range Finset.univ ∧
    initialGraphGainSet (rawPairs F.1) = B}

private def outputToUnhit (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ)
    (F : RetainedOutput A B) : UnhitForest A B :=
  ⟨outputForest A F.1, rawPairs_subset _, (outputForest_gainSet A F.1).trans F.2.2⟩

private theorem outputToUnhit_injective (A : Finset (Sym2 (Vertex (H0 := H0))))
    (B : Finset ℕ) : Function.Injective (outputToUnhit A B) := by
  intro first second equal
  apply Subtype.ext
  apply Subtype.ext
  exact rawPairs_injective A
    (congrArg (fun forest : UnhitForest A B => forest.1.pairs) equal)

private theorem gainSet_constant_on_fiber (A : Finset (Sym2 (Vertex (H0 := H0))))
    (loopFree : ∀ pair ∈ A, ¬ pair.IsDiag) (F : Output A)
    (inRange : F ∈ (specification A).range Finset.univ) (G : Finset (Edge A))
    (member : G ∈ penroseFiber Finset.univ ((specification A).selected F)
      ((specification A).forbidden F)) :
    initialGraphGainSet (rawPairs G) = initialGraphGainSet (rawPairs F.1) := by
  have original := (Finset.mem_filter.mp member).1
  have same : (specification A).pi G = F := by
    apply ((specification A).equation520 G original F inRange).mpr
    exact (Finset.mem_filter.mp member).2
  have selected : (data A).selection (threshold (H0 := H0)) G = F.1 :=
    ((data A).rootedPi_val_of_mem _ _ original).symm.trans (congrArg Subtype.val same)
  exact (selection_gainSet_eq A loopFree G).symm.trans
    (congrArg (fun graph => initialGraphGainSet (rawPairs graph)) selected)

private theorem signedFiber_abs_le_one (A : Finset (Sym2 (Vertex (H0 := H0))))
    (F : Output A) (inRange : F ∈ (specification A).range Finset.univ) :
    |∑ G ∈ penroseFiber Finset.univ ((specification A).selected F)
        ((specification A).forbidden F), (-1 : ℝ) ^ G.card| ≤ 1 := by
  have factorization := sum_penroseFiber_factorization Finset.univ
    ((specification A).selected F) ((specification A).forbidden F)
    ((specification A).selected_subset F inRange)
    ((specification A).selected_disjoint_forbidden F inRange) (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, sub_self] at factorization
  rw [factorization, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => by norm_num)

/-- The complete signed graph sum is bounded by actual unhit forest
choices, with coefficient one after the exact Penrose cancellations. -/
theorem localFullSupportSignedSum_abs_le_unhitCount
    (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ)
    (loopFree : ∀ pair ∈ A, ¬ pair.IsDiag) :
    |localFullSupportSignedSum A B| ≤ (Nat.card (UnhitForest A B) : ℝ) := by
  classical
  rw [fullSupportSum_edgeCarrier]
  rw [(specification A).sum_eq_sum_range_sum_fiber Finset.univ]
  have fiberBound (F : Output A) (inRange : F ∈ (specification A).range Finset.univ) :
      |∑ G ∈ penroseFiber Finset.univ ((specification A).selected F)
          ((specification A).forbidden F),
          if initialGraphGainSet (rawPairs G) = B then (-1 : ℝ) ^ G.card else 0| ≤
        if initialGraphGainSet (rawPairs F.1) = B then 1 else 0 := by
    have equal : (∑ G ∈ penroseFiber Finset.univ ((specification A).selected F)
        ((specification A).forbidden F),
        if initialGraphGainSet (rawPairs G) = B then (-1 : ℝ) ^ G.card else 0) =
        if initialGraphGainSet (rawPairs F.1) = B then
          ∑ G ∈ penroseFiber Finset.univ ((specification A).selected F)
            ((specification A).forbidden F), (-1 : ℝ) ^ G.card else 0 := by
      by_cases retained : initialGraphGainSet (rawPairs F.1) = B
      · rw [ite_eq_left retained]
        apply Finset.sum_congr rfl
        intro G member
        rw [gainSet_constant_on_fiber A loopFree F inRange G member, ite_eq_left retained]
      · rw [ite_eq_right retained]
        apply Finset.sum_eq_zero
        intro G member
        rw [gainSet_constant_on_fiber A loopFree F inRange G member, ite_eq_right retained]
    rw [equal]
    by_cases retained : initialGraphGainSet (rawPairs F.1) = B
    · simp only [ite_eq_left retained]
      exact signedFiber_abs_le_one A F inRange
    · simp only [ite_eq_right retained, abs_zero, le_refl]
  have countIdentity :
      (∑ F ∈ (specification A).range Finset.univ,
        if initialGraphGainSet (rawPairs F.1) = B then (1 : ℝ) else 0) =
        (Nat.card (RetainedOutput A B) : ℝ) := by
    let selected := ((specification A).range Finset.univ).filter
      fun F => initialGraphGainSet (rawPairs F.1) = B
    have same : RetainedOutput A B ≃ {F // F ∈ selected} :=
      Equiv.subtypeEquivRight (fun F => by simp only [selected, Finset.mem_filter])
    rw [Nat.card_congr same, Nat.card_eq_finsetCard]
    simp only [selected, Finset.sum_boole]
  calc
    _ ≤ ∑ F ∈ (specification A).range Finset.univ,
        |∑ G ∈ penroseFiber Finset.univ ((specification A).selected F)
          ((specification A).forbidden F),
          if initialGraphGainSet (rawPairs G) = B then (-1 : ℝ) ^ G.card else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ F ∈ (specification A).range Finset.univ,
        if initialGraphGainSet (rawPairs F.1) = B then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fiberBound
    _ = (Nat.card (RetainedOutput A B) : ℝ) := countIdentity
    _ ≤ (Nat.card (UnhitForest A B) : ℝ) := by
      exact_mod_cast Nat.card_le_card_of_injective (outputToUnhit A B)
        (outputToUnhit_injective A B)

/-- The output is the corrected forest carrier with the precise isolated
hit/non-overlap conditions required by the existing analytic coverage bound. -/
theorem localFullSupportSignedSum_abs_le_supportedCount
    (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ)
    (loopFree : ∀ pair ∈ A, ¬ pair.IsDiag) :
    |localFullSupportSignedSum A B| ≤ (Nat.card (SupportedGainForest A B) : ℝ) := by
  apply (localFullSupportSignedSum_abs_le_unhitCount A B loopFree).trans
  exact_mod_cast Nat.card_le_card_of_injective
    (completeUnhitForestEmbedding A B loopFree)
    (completeUnhitForestEmbedding A B loopFree).injective

end
end Boltzmann.HardSphere.Section5InitialGainLocalPenroseBound
