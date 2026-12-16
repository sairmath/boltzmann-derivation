module

public import Boltzmann.HardSphere.Equation571InitialGainForest
public import Boltzmann.Combinatorics.FiniteMultigraphSpanningForest

/-!
# Completing the exact tail-hit graph without source multiplicity

For a fixed tail configuration its hit set `B` is fixed. A forest covering
exactly the unhit heads is extended by one deterministic spanning forest of
the close graph induced on `B`. This map is injective for that fixed `B`.
Every isolated vertex of its output belongs to `B`, and two output isolated
vertices cannot be close. Thus the complete target forest sum has coefficient
one before the tail integral is taken. No sum over different hit sets or
unproved individual-cumulant representation is used here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainLocalGraphBound

open Classical Boltzmann.Combinatorics

noncomputable section

private theorem spanningForest_covers_incident
    {V E : Type*} [Fintype V] [Fintype E]
    (G : FiniteUndirectedMultigraph V E)
    (loopFree : ∀ edge, ¬ (G.endpoints edge).IsDiag)
    (vertex : V) (incident : ∃ edge, vertex ∈ G.endpoints edge) :
    ∃ edge ∈ G.spanningForestEdges, vertex ∈ G.endpoints edge := by
  classical
  obtain ⟨edge, member⟩ := incident
  obtain ⟨other, endpoints⟩ := Sym2.mem_iff_exists.mp member
  have different : vertex ≠ other := by
    intro equal
    apply loopFree edge
    rw [endpoints, equal]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have adjacent : G.simpleGraph.Adj vertex other :=
    (G.simpleGraph_adj vertex other).mpr ⟨different, edge, endpoints⟩
  by_cases root : vertex = G.vertexComponentRepresentative vertex
  · have otherRoot : G.vertexComponentRepresentative other = vertex :=
      (G.vertexComponentRepresentative_eq_of_same
        ((G.simpleGraph_reachable_iff vertex other).mp adjacent.reachable)).symm.trans root.symm
    have nonroot : other ≠ G.vertexComponentRepresentative other := by
      rw [otherRoot]
      exact different.symm
    let descent := G.edgeDescent other nonroot
    have distance : G.simpleGraph.dist other (G.vertexComponentRepresentative other) = 1 := by
      rw [otherRoot]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr adjacent.symm
    have zero : G.simpleGraph.dist descent.neighbor
        (G.vertexComponentRepresentative other) = 0 := by
      have closer := descent.closer
      rw [distance] at closer
      omega
    have reachable : G.simpleGraph.Reachable descent.neighbor
        (G.vertexComponentRepresentative other) := by
      apply descent.adjacent.reachable.symm.trans
      rw [otherRoot]
      exact adjacent.symm.reachable
    have neighbor : descent.neighbor = vertex :=
      (reachable.dist_eq_zero_iff.mp zero).trans otherRoot
    refine ⟨descent.edge, (G.mem_spanningForestEdges _).mpr
      ⟨other, G.rootedForestMap_of_nonrepresentative other nonroot⟩, ?_⟩
    rw [descent.connects, neighbor]
    exact Sym2.mem_mk_right _ _
  · let descent := G.edgeDescent vertex root
    refine ⟨descent.edge, (G.mem_spanningForestEdges _).mpr
      ⟨vertex, G.rootedForestMap_of_nonrepresentative vertex root⟩, ?_⟩
    rw [descent.connects]
    exact Sym2.mem_mk_left _ _

variable {H0 : Finset ℕ}

private abbrev Vertex := Equation571InitialVertex H0

private theorem forest_ext (first second : Equation571InitialGainForest H0)
    (equal : first.pairs = second.pairs) : first = second := by
  cases first
  cases second
  cases equal
  rfl

private theorem gain_iff_no_incident (forest : Equation571InitialGainForest H0)
    (vertex : Vertex (H0 := H0)) :
    vertex.1 ∈ forest.gainSet ↔ ¬ ∃ pair ∈ forest.pairs, vertex ∈ pair := by
  rw [forest.mem_gainSet_iff]
  constructor
  · rintro ⟨_, absent⟩ ⟨pair, selected, incident⟩
    exact absent ⟨⟨pair, selected⟩, Sym2.mem_map.mpr ⟨vertex, incident, rfl⟩⟩
  · intro absent
    refine ⟨vertex.2, ?_⟩
    rintro ⟨edge, incident⟩
    obtain ⟨other, belongs, equal⟩ := Sym2.mem_map.mp incident
    have same : other = vertex := Subtype.ext equal
    exact absent ⟨edge.1, edge.2, same ▸ belongs⟩

/-- The graph of close pairs both of whose endpoints are in the fixed hit set. -/
def hitPairs (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ) :
    Finset (Sym2 (Vertex (H0 := H0))) := by
  classical
  exact A.filter fun pair => ∀ vertex ∈ pair, vertex.1 ∈ B

private theorem mem_hitPairs (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ)
    (pair : Sym2 (Vertex (H0 := H0))) :
    pair ∈ hitPairs A B ↔ pair ∈ A ∧ ∀ vertex ∈ pair, vertex.1 ∈ B :=
  Finset.mem_filter

private abbrev hitGraph (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ) :=
  equation571InitialPairGraph (hitPairs A B)

private def hitSpanningPairs (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ) :
    Finset (Sym2 (Vertex (H0 := H0))) := by
  classical
  exact (hitGraph A B).spanningForestEdges.image Subtype.val

private theorem hitSpanningPairs_subset (A : Finset (Sym2 (Vertex (H0 := H0))))
    (B : Finset ℕ) : hitSpanningPairs A B ⊆ hitPairs A B := by
  intro pair member
  obtain ⟨edge, _, equal⟩ := Finset.mem_image.mp member
  exact equal ▸ edge.2

private def hitSpanningEdgeEquiv (A : Finset (Sym2 (Vertex (H0 := H0))))
    (B : Finset ℕ) :
    {edge // edge ∈ (hitGraph A B).spanningForestEdges} ≃
      {pair // pair ∈ hitSpanningPairs A B} := by
  apply Equiv.ofBijective
    (fun edge => ⟨edge.1.1, Finset.mem_image.mpr ⟨edge.1, edge.2, rfl⟩⟩)
  constructor
  · intro first second equal
    exact Subtype.ext (Subtype.ext (congrArg
      (fun edge : {pair // pair ∈ hitSpanningPairs A B} => edge.1) equal))
  · intro pair
    obtain ⟨edge, member, equal⟩ := Finset.mem_image.mp pair.2
    exact ⟨⟨edge, member⟩, Subtype.ext equal⟩

/-- The deterministic completion on the hit heads. All other heads remain isolated. -/
def hitCompletion (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ) :
    Equation571InitialGainForest H0 where
  pairs := hitSpanningPairs A B
  forest := by
    classical
    apply FiniteUndirectedMultigraph.isForest_of_vertexEmbedding_edgeEquiv
      ((hitGraph A B).edgeSubgraph (hitGraph A B).spanningForestEdges)
      (equation571InitialPairGraph (hitSpanningPairs A B))
      (Function.Embedding.refl _) (hitSpanningEdgeEquiv A B)
    · intro edge
      change edge.1.1 = Sym2.map (fun vertex : Vertex (H0 := H0) => vertex) edge.1.1
      rw [Sym2.map_id']
      rfl
    · exact (hitGraph A B).spanningForestEdges_isForest

private theorem hitCompletion_pairs_on (A : Finset (Sym2 (Vertex (H0 := H0))))
    (B : Finset ℕ) (pair : Sym2 (Vertex (H0 := H0)))
    (member : pair ∈ (hitCompletion A B).pairs)
    (vertex : Vertex (H0 := H0)) (incident : vertex ∈ pair) : vertex.1 ∈ B :=
  ((mem_hitPairs A B pair).mp (hitSpanningPairs_subset A B member)).2 vertex incident

private theorem hitCompletion_covers (A : Finset (Sym2 (Vertex (H0 := H0))))
    (B : Finset ℕ) (loopFree : ∀ pair ∈ A, ¬ pair.IsDiag)
    (vertex : Vertex (H0 := H0))
    (incident : ∃ pair ∈ hitPairs A B, vertex ∈ pair) :
    ∃ pair ∈ (hitCompletion A B).pairs, vertex ∈ pair := by
  have noLoop (edge : {pair // pair ∈ hitPairs A B}) : ¬ edge.1.IsDiag :=
    loopFree edge.1 ((mem_hitPairs A B edge.1).mp edge.2).1
  obtain ⟨pair, selected, member⟩ := incident
  obtain ⟨edge, kept, covered⟩ := spanningForest_covers_incident (hitGraph A B)
    noLoop vertex ⟨⟨pair, selected⟩, member⟩
  exact ⟨edge.1, Finset.mem_image.mpr ⟨edge, kept, rfl⟩, covered⟩

private theorem union_forest_of_separated_sides
    (first second : Equation571InitialGainForest H0) (side : Vertex (H0 := H0) → Prop)
    (firstSide : ∀ pair ∈ first.pairs, ∀ vertex ∈ pair, ¬ side vertex)
    (secondSide : ∀ pair ∈ second.pairs, ∀ vertex ∈ pair, side vertex) :
    (equation571InitialPairGraph (first.pairs ∪ second.pairs)).IsForest := by
  classical
  let f := FiniteUndirectedMultigraph.rankedForestCertificateOfForest
    (equation571InitialPairGraph first.pairs) first.forest
  let s := FiniteUndirectedMultigraph.rankedForestCertificateOfForest
    (equation571InitialPairGraph second.pairs) second.forest
  have fp (edge : first.Edge) : ¬ side (f.edgeParent edge) := by
    apply firstSide edge.1 edge.2
    change _ ∈ (equation571InitialPairGraph first.pairs).endpoints edge
    rw [f.connects]
    exact Sym2.mem_mk_left _ _
  have fc (edge : first.Edge) : ¬ side (f.edgeChild edge) := by
    apply firstSide edge.1 edge.2
    change _ ∈ (equation571InitialPairGraph first.pairs).endpoints edge
    rw [f.connects]
    exact Sym2.mem_mk_right _ _
  have sp (edge : second.Edge) : side (s.edgeParent edge) := by
    apply secondSide edge.1 edge.2
    change _ ∈ (equation571InitialPairGraph second.pairs).endpoints edge
    rw [s.connects]
    exact Sym2.mem_mk_left _ _
  have sc (edge : second.Edge) : side (s.edgeChild edge) := by
    apply secondSide edge.1 edge.2
    change _ ∈ (equation571InitialPairGraph second.pairs).endpoints edge
    rw [s.connects]
    exact Sym2.mem_mk_right _ _
  let parent (edge : {pair // pair ∈ first.pairs ∪ second.pairs}) :=
    if belongs : edge.1 ∈ first.pairs then f.edgeParent ⟨edge.1, belongs⟩
    else s.edgeParent ⟨edge.1, (Finset.mem_union.mp edge.2).resolve_left belongs⟩
  let child (edge : {pair // pair ∈ first.pairs ∪ second.pairs}) :=
    if belongs : edge.1 ∈ first.pairs then f.edgeChild ⟨edge.1, belongs⟩
    else s.edgeChild ⟨edge.1, (Finset.mem_union.mp edge.2).resolve_left belongs⟩
  apply FiniteUndirectedMultigraph.isForest_of_rankedCertificate
  refine ⟨(fun vertex => if side vertex then s.rank vertex else f.rank vertex),
    parent, child, ?_, ?_, ?_⟩
  · intro edge
    change edge.1 = Sym2.mk (parent edge) (child edge)
    by_cases belongs : edge.1 ∈ first.pairs
    · simp only [parent, child, dite_eq_left belongs]
      exact f.connects ⟨edge.1, belongs⟩
    · simp only [parent, child, dite_eq_right belongs]
      exact s.connects ⟨edge.1, (Finset.mem_union.mp edge.2).resolve_left belongs⟩
  · intro edge
    by_cases belongs : edge.1 ∈ first.pairs
    · simp only [parent, child, dite_eq_left belongs, ite_eq_right (fp _), ite_eq_right (fc _)]
      exact f.rank_decreases ⟨edge.1, belongs⟩
    · simp only [parent, child, dite_eq_right belongs, ite_eq_left (sp _), ite_eq_left (sc _)]
      exact s.rank_decreases ⟨edge.1, (Finset.mem_union.mp edge.2).resolve_left belongs⟩
  · intro left right equal
    by_cases leftIn : left.1 ∈ first.pairs
    · by_cases rightIn : right.1 ∈ first.pairs
      · simp only [child, dite_eq_left leftIn, dite_eq_left rightIn] at equal
        exact Subtype.ext (congrArg (fun edge : first.Edge => edge.1)
          (f.edgeChild_injective equal))
      · simp only [child, dite_eq_left leftIn, dite_eq_right rightIn] at equal
        have absent := fc ⟨left.1, leftIn⟩
        rw [equal] at absent
        exact False.elim (absent (sc _))
    · by_cases rightIn : right.1 ∈ first.pairs
      · simp only [child, dite_eq_right leftIn, dite_eq_left rightIn] at equal
        have absent := fc ⟨right.1, rightIn⟩
        rw [← equal] at absent
        exact False.elim (absent (sc _))
      · simp only [child, dite_eq_right leftIn, dite_eq_right rightIn] at equal
        exact Subtype.ext (congrArg (fun edge : second.Edge => edge.1)
          (s.edgeChild_injective equal))

/-- A close forest on the fixed unhit heads, represented on the unchanged
full `H0` carrier. Its isolated labels are exactly the hit labels `B`. -/
abbrev UnhitForest (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ) :=
  {forest : Equation571InitialGainForest H0 // forest.pairs ⊆ A ∧ forest.gainSet = B}

private theorem unhit_pairs_off (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ)
    (forest : UnhitForest A B) (pair : Sym2 (Vertex (H0 := H0)))
    (member : pair ∈ forest.1.pairs) (vertex : Vertex (H0 := H0))
    (incident : vertex ∈ pair) : vertex.1 ∉ B := by
  intro inB
  have isolated : vertex.1 ∈ forest.1.gainSet := forest.2.2.symm ▸ inB
  exact (gain_iff_no_incident forest.1 vertex).mp isolated ⟨pair, member, incident⟩

/-- Extend by the one chosen hit forest. There is no additional choice of a
root, no sum over hit forests and no source multiplicity to discard. -/
def completeUnhitForest (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ)
    (forest : UnhitForest A B) : Equation571InitialGainForest H0 where
  pairs := forest.1.pairs ∪ (hitCompletion A B).pairs
  forest := union_forest_of_separated_sides forest.1 (hitCompletion A B)
    (fun vertex => vertex.1 ∈ B) (unhit_pairs_off A B forest)
    (hitCompletion_pairs_on A B)

theorem completeUnhitForest_pairs_subset (A : Finset (Sym2 (Vertex (H0 := H0))))
    (B : Finset ℕ) (forest : UnhitForest A B) : (completeUnhitForest A B forest).pairs ⊆ A := by
  intro pair member
  rcases Finset.mem_union.mp member with unhit | hit
  · exact forest.2.1 unhit
  · exact ((mem_hitPairs A B pair).mp (hitSpanningPairs_subset A B hit)).1

theorem completeUnhitForest_gainSet_subset (A : Finset (Sym2 (Vertex (H0 := H0))))
    (B : Finset ℕ) (forest : UnhitForest A B) : (completeUnhitForest A B forest).gainSet ⊆ B := by
  intro label member
  obtain ⟨inH0, absent⟩ := ((completeUnhitForest A B forest).mem_gainSet_iff label).mp member
  have inOld : label ∈ forest.1.gainSet := by
    apply (forest.1.mem_gainSet_iff label).mpr
    refine ⟨inH0, ?_⟩
    rintro ⟨edge, incident⟩
    exact absent ⟨⟨edge.1, Finset.mem_union_left _ edge.2⟩, incident⟩
  exact forest.2.2 ▸ inOld

/-- Distinct gain vertices satisfy the precise non-overlap condition needed
by the existing normalized grand-canonical hit estimate. -/
theorem completeUnhitForest_gainSet_independent
    (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ)
    (loopFree : ∀ pair ∈ A, ¬ pair.IsDiag) (forest : UnhitForest A B)
    (first second : Vertex (H0 := H0))
    (firstGain : first.1 ∈ (completeUnhitForest A B forest).gainSet)
    (secondGain : second.1 ∈ (completeUnhitForest A B forest).gainSet) :
    Sym2.mk first second ∉ A := by
  intro close
  have firstHit := completeUnhitForest_gainSet_subset A B forest firstGain
  have secondHit := completeUnhitForest_gainSet_subset A B forest secondGain
  have inHit : Sym2.mk first second ∈ hitPairs A B := by
    apply (mem_hitPairs A B _).mpr
    refine ⟨close, ?_⟩
    intro vertex incident
    rcases Sym2.mem_iff.mp incident with equal | equal
    · simpa only [equal] using firstHit
    · simpa only [equal] using secondHit
  obtain ⟨pair, member, incident⟩ := hitCompletion_covers A B loopFree first
    ⟨Sym2.mk first second, inHit, Sym2.mem_mk_left _ _⟩
  exact (gain_iff_no_incident (completeUnhitForest A B forest) first).mp firstGain
    ⟨pair, Finset.mem_union_right _ member, incident⟩

/-- Fixed-tail coefficient one: two distinct unhit forests cannot become
the same completed forest. Different tails are never summed in this map. -/
theorem completeUnhitForest_injective
    (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ) :
    Function.Injective (completeUnhitForest A B) := by
  intro first second equal
  have pairsEqual := congrArg Equation571InitialGainForest.pairs equal
  have subset (left right : UnhitForest A B)
      (same : (completeUnhitForest A B left).pairs = (completeUnhitForest A B right).pairs) :
      left.1.pairs ⊆ right.1.pairs := by
    intro pair member
    have inUnion : pair ∈ (completeUnhitForest A B right).pairs :=
      same ▸ Finset.mem_union_left (hitCompletion A B).pairs member
    rcases Finset.mem_union.mp inUnion with unhit | hit
    · exact unhit
    · obtain ⟨⟨vertex, other⟩, endpoints⟩ := Sym2.mk_surjective pair
      have incident : vertex ∈ pair := endpoints ▸ Sym2.mem_mk_left vertex other
      exact False.elim ((unhit_pairs_off A B left pair member vertex incident)
        (hitCompletion_pairs_on A B pair hit vertex incident))
  have samePairs := Finset.Subset.antisymm (subset first second pairsEqual)
    (subset second first pairsEqual.symm)
  exact Subtype.ext (forest_ext first.1 second.1 samePairs)

/-- The fixed-tail target terms: close forest edges, hit isolated heads,
and pairwise non-close isolated heads. This condition is measurable once
the finite graph is instantiated by physical close events. -/
abbrev SupportedGainForest (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ) :=
  {forest : Equation571InitialGainForest H0 // forest.pairs ⊆ A ∧ forest.gainSet ⊆ B ∧
    ∀ first second : Vertex (H0 := H0), first.1 ∈ forest.gainSet →
      second.1 ∈ forest.gainSet → Sym2.mk first second ∉ A}

/-- The actual coefficient-one embedding used after the signed Penrose
estimate and before integrating the fixed tail. -/
def completeUnhitForestEmbedding
    (A : Finset (Sym2 (Vertex (H0 := H0)))) (B : Finset ℕ)
    (loopFree : ∀ pair ∈ A, ¬ pair.IsDiag) :
    UnhitForest A B ↪ SupportedGainForest A B where
  toFun forest := ⟨completeUnhitForest A B forest,
    completeUnhitForest_pairs_subset A B forest,
    completeUnhitForest_gainSet_subset A B forest,
    completeUnhitForest_gainSet_independent A B loopFree forest⟩
  inj' := fun _ _ equal => completeUnhitForest_injective A B (congrArg Subtype.val equal)

end
end Boltzmann.HardSphere.Section5InitialGainLocalGraphBound
