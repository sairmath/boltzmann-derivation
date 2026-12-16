module

public import Boltzmann.Molecule.ActualClosedPrefixDeletionGraph
public import Boltzmann.Molecule.ActualClosedPrefixCycle
public import Boltzmann.Molecule.Cutting.Prop129Transfer
public import Boltzmann.Combinatorics.MultigraphUnaffectedComponentInsertion

/-!
# One actual O-deletion creates at most two single roots

Proposition 12.9(8), proof Part 3, printed138--139. The charge is to the
two endpoint COMPONENTS of the deleted atom-edge, not to two distinguished
particle lines. A single-root component has at most one crossing root.
The actual surgery's line graph, root carrier, initial-link support and
particular-component cycle law supply every representation bridge.

Only the original pure tr129 predicates are used; no ambient-erasure
refinement, assumed add-back bound, source-F or forest input is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.Combinatorics

noncomputable section

private def c2635_good {V E : Type*} [Fintype V] [Fintype E]
    (G : FiniteUndirectedMultigraph V E) (roots links : V → Prop) (p : V) : Prop :=
  (∃ q, G.componentOf q = G.componentOf p ∧ links q) ∨
    0 < (G.componentSubgraph (G.componentOf p)).circuitRank ∨
      ∃ q, q ≠ p ∧ roots q ∧ G.componentOf q = G.componentOf p

private def c2635_singles {V E : Type*} [Fintype V] [Fintype E]
    (G : FiniteUndirectedMultigraph V E) (roots links : V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter fun p => roots p ∧ ¬ c2635_good G roots links p

private theorem c2635_mem_singles {V E : Type*} [Fintype V] [Fintype E]
    (G : FiniteUndirectedMultigraph V E) (roots links : V → Prop) (p : V) :
    p ∈ c2635_singles G roots links ↔ roots p ∧ ¬ c2635_good G roots links p := by
  classical
  simp only [c2635_singles, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem c2635_good_iso {V E W F : Type*}
    [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    {G : FiniteUndirectedMultigraph V E} {H : FiniteUndirectedMultigraph W F}
    (iso : FiniteUndirectedMultigraphIso G H)
    (rootsG linksG : V → Prop) (rootsH linksH : W → Prop)
    (rootMap : ∀ p, rootsH (iso.vertexEquiv p) ↔ rootsG p)
    (linkMap : ∀ p, linksH (iso.vertexEquiv p) ↔ linksG p) (p : V) :
    c2635_good H rootsH linksH (iso.vertexEquiv p) ↔ c2635_good G rootsG linksG p := by
  have ownerMap (q : V) :
      H.componentOf (iso.vertexEquiv q) = H.componentOf (iso.vertexEquiv p) ↔
        G.componentOf q = G.componentOf p := by
    rw [← iso.componentEquiv_componentOf q, ← iso.componentEquiv_componentOf p]
    exact iso.componentEquiv.injective.eq_iff
  have rank := iso.componentSubgraph_circuitRank_eq (G.componentOf p)
  have rankMap : (H.componentSubgraph (H.componentOf (iso.vertexEquiv p))).circuitRank =
      (G.componentSubgraph (G.componentOf p)).circuitRank := rank.symm
  constructor
  · rintro (⟨q, same, linked⟩ | positive | ⟨q, different, root, same⟩)
    · obtain ⟨q, rfl⟩ := iso.vertexEquiv.surjective q
      exact Or.inl ⟨q, (ownerMap q).mp same, (linkMap q).mp linked⟩
    · exact Or.inr (Or.inl (rankMap ▸ positive))
    · obtain ⟨q, rfl⟩ := iso.vertexEquiv.surjective q
      exact Or.inr (Or.inr ⟨q, fun equal => different (congrArg iso.vertexEquiv equal),
        (rootMap q).mp root, (ownerMap q).mp same⟩)
  · rintro (⟨q, same, linked⟩ | positive | ⟨q, different, root, same⟩)
    · exact Or.inl ⟨iso.vertexEquiv q, (ownerMap q).mpr same, (linkMap q).mpr linked⟩
    · exact Or.inr (Or.inl (rankMap.symm ▸ positive))
    · exact Or.inr (Or.inr ⟨iso.vertexEquiv q,
        fun equal => different (iso.vertexEquiv.injective equal),
        (rootMap q).mpr root, (ownerMap q).mpr same⟩)

private theorem c2635_card_iso {V E W F : Type*}
    [Fintype V] [Fintype E] [Fintype W] [Fintype F]
    {G : FiniteUndirectedMultigraph V E} {H : FiniteUndirectedMultigraph W F}
    (iso : FiniteUndirectedMultigraphIso G H)
    (rootsG linksG : V → Prop) (rootsH linksH : W → Prop)
    (rootMap : ∀ p, rootsH (iso.vertexEquiv p) ↔ rootsG p)
    (linkMap : ∀ p, linksH (iso.vertexEquiv p) ↔ linksG p) :
    (c2635_singles G rootsG linksG).card = (c2635_singles H rootsH linksH).card := by
  classical
  have mapped : (c2635_singles G rootsG linksG).map iso.vertexEquiv.toEmbedding =
      c2635_singles H rootsH linksH := by
    ext q
    obtain ⟨p, rfl⟩ := iso.vertexEquiv.surjective q
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply,
      c2635_mem_singles, c2635_mem_singles, rootMap p,
      c2635_good_iso iso rootsG linksG rootsH linksH rootMap linkMap p]
  exact (Finset.card_map (s := c2635_singles G rootsG linksG)
    iso.vertexEquiv.toEmbedding).symm.trans (congrArg Finset.card mapped)

private theorem c2635_good_insert_reflect_away {V E : Type*} [Fintype V] [Fintype E]
    (G : FiniteUndirectedMultigraph V E) (roots links : V → Prop)
    (first second p : V)
    (awayFirst : G.componentOf p ≠ G.componentOf first)
    (awaySecond : G.componentOf p ≠ G.componentOf second)
    (good : c2635_good (G.insertEdge first second) roots links p) :
    c2635_good G roots links p := by
  rcases good with ⟨q, same, linked⟩ | positive | ⟨q, different, root, same⟩
  · exact Or.inl ⟨q,
      (G.componentOf_insertEdge_eq_iff_of_unaffected awayFirst awaySecond q).mp same, linked⟩
  · apply Or.inr
    apply Or.inl
    rwa [G.circuitRank_componentSubgraph_insertEdge_of_unaffected awayFirst awaySecond] at positive
  · exact Or.inr (Or.inr ⟨q, different, root,
      (G.componentOf_insertEdge_eq_iff_of_unaffected awayFirst awaySecond q).mp same⟩)

private theorem c2635_card_insert {V E : Type*} [Fintype V] [Fintype E]
    (G : FiniteUndirectedMultigraph V E) (roots links : V → Prop) (first second : V) :
    (c2635_singles G roots links).card ≤
      (c2635_singles (G.insertEdge first second) roots links).card + 2 := by
  classical
  let affected := (c2635_singles G roots links).filter fun p =>
    G.componentOf p = G.componentOf first ∨ G.componentOf p = G.componentOf second
  have affectedCard : affected.card ≤ 2 := by
    have into (p : V) (member : p ∈ affected) :
        G.componentOf p ∈ ({G.componentOf first, G.componentOf second} : Finset G.Component) := by
      exact Finset.mem_insert.mpr ((Finset.mem_filter.mp member).2.imp_right Finset.mem_singleton.mpr)
    have injective : Set.InjOn G.componentOf (↑affected : Set V) := by
      intro p pMember q qMember same
      by_contra different
      have pSingle := (c2635_mem_singles G roots links p).mp (Finset.mem_filter.mp pMember).1
      have qRoot := ((c2635_mem_singles G roots links q).mp (Finset.mem_filter.mp qMember).1).1
      exact pSingle.2 (Or.inr (Or.inr ⟨q, Ne.symm different, qRoot, same.symm⟩))
    calc
      affected.card ≤ ({G.componentOf first, G.componentOf second} : Finset G.Component).card :=
        Finset.card_le_card_of_injOn G.componentOf into injective
      _ ≤ ({G.componentOf second} : Finset G.Component).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  have covered : c2635_singles G roots links ⊆
      c2635_singles (G.insertEdge first second) roots links ∪ affected := by
    intro p member
    by_cases touches : G.componentOf p = G.componentOf first ∨ G.componentOf p = G.componentOf second
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨member, touches⟩)
    · apply Finset.mem_union.mpr
      apply Or.inl
      apply (c2635_mem_singles _ roots links p).mpr
      have single := (c2635_mem_singles G roots links p).mp member
      exact ⟨single.1, fun good => single.2
        (c2635_good_insert_reflect_away G roots links first second p
          (fun same => touches (Or.inl same)) (fun same => touches (Or.inr same)) good)⟩
  calc
    (c2635_singles G roots links).card ≤
        (c2635_singles (G.insertEdge first second) roots links ∪ affected).card :=
      Finset.card_le_card covered
    _ ≤ (c2635_singles (G.insertEdge first second) roots links).card + affected.card :=
      Finset.card_union_le _ _
    _ ≤ (c2635_singles (G.insertEdge first second) roots links).card + 2 :=
      Nat.add_le_add_left affectedCard _

private theorem c2635_connected_iff (data : MoleculeData) (wf : data.WellFormed)
    (upper : AtomLayer data.layers.bounds) (p : data.incidence.Line) :
    data.tr129ConnectedWithin wf upper (data.layers.regularClosedPrefixAtoms upper) p ↔
      c2635_good ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
        (data.layers.regularClosedPrefixAtoms upper))
        (fun q => data.layers.LineCrossesAt q upper) (data.LineHasInitialLink wf) p := by
  let G := (data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
    (data.layers.regularClosedPrefixAtoms upper)
  have connection (q : data.incidence.Line) : G.componentOf q = G.componentOf p ↔
      p = q ∨ data.incidence.LinesConnectedVia (data.layers.regularClosedPrefixAtoms upper) p q := by
    constructor
    · intro same
      exact (data.closedPrefixLineGraph_sameComponent_iff wf upper p q).mp
        ((G.componentOf_eq_iff p q).mp same.symm)
    · intro related
      exact ((G.componentOf_eq_iff p q).mpr
        ((data.closedPrefixLineGraph_sameComponent_iff wf upper p q).mpr related)).symm
  constructor
  · rintro (⟨q, related, linked⟩ | cycle | ⟨q, different, root, connected⟩)
    · apply Or.inl
      refine ⟨q, (connection q).mpr ?_, linked⟩
      exact related.imp_left Eq.symm
    · exact Or.inr (Or.inl
        ((data.closedPrefix_lineConnectedToCycleWithin_iff_componentRank_pos wf upper p).mp cycle))
    · exact Or.inr (Or.inr ⟨q, different, root, (connection q).mpr (Or.inr connected)⟩)
  · rintro (⟨q, same, linked⟩ | positive | ⟨q, different, root, same⟩)
    · exact Or.inl ⟨q, ((connection q).mp same).imp_left Eq.symm, linked⟩
    · exact Or.inr (Or.inl
        ((data.closedPrefix_lineConnectedToCycleWithin_iff_componentRank_pos wf upper p).mpr positive))
    · apply Or.inr
      apply Or.inr
      refine ⟨q, different, root, ?_⟩
      exact ((connection q).mp same).resolve_left (fun equal => different equal.symm)

private theorem c2635_actual_singles (data : MoleculeData) (wf : data.WellFormed)
    (upper : AtomLayer data.layers.bounds) :
    data.tr129SingleLines wf upper (data.layers.regularClosedPrefixAtoms upper) =
      c2635_singles ((data.incidence.lineCollisionGraph wf.atomsHaveTwoBottomPorts).edgeSubgraph
        (data.layers.regularClosedPrefixAtoms upper))
        (fun q => data.layers.LineCrossesAt q upper) (data.LineHasInitialLink wf) := by
  classical
  ext p
  rw [data.tr129mem_singleLines, c2635_mem_singles, c2635_connected_iff data wf upper p]

namespace ODeletion

/-- One ACTUAL O-deletion increases the original Proposition 12.9(8)
single-root count by at most two. Its site may lie outside the queried
closed prefix, in which case the count is unchanged. The source/target
use the same original physical upper bound through the actual bounds map.
No source-F, forest, add-back-count or unaffectedness hypothesis is added. -/
theorem closedPrefix_singleLines_card_le_add_two
    {source target : MoleculeData} (deletion : ODeletion source target)
    (upper : AtomLayer source.layers.bounds) :
    (target.tr129SingleLines deletion.targetWellFormed (AtomLayer.cast deletion.bounds_eq upper)
      (target.layers.regularClosedPrefixAtoms (AtomLayer.cast deletion.bounds_eq upper))).card ≤
      (source.tr129SingleLines deletion.sourceWellFormed upper
        (source.layers.regularClosedPrefixAtoms upper)).card + 2 := by
  classical
  let targetUpper := AtomLayer.cast deletion.bounds_eq upper
  let G := (source.incidence.lineCollisionGraph
    deletion.sourceWellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
      (source.layers.regularClosedPrefixAtoms upper)
  let H := (target.incidence.lineCollisionGraph
    deletion.targetWellFormed.atomsHaveTwoBottomPorts).edgeSubgraph
      (target.layers.regularClosedPrefixAtoms targetUpper)
  let sourceRoots := fun p => source.layers.LineCrossesAt p upper
  let targetRoots := fun p => target.layers.LineCrossesAt p targetUpper
  let sourceLinks := source.LineHasInitialLink deletion.sourceWellFormed
  let targetLinks := target.LineHasInitialLink deletion.targetWellFormed
  rw [c2635_actual_singles target deletion.targetWellFormed,
    c2635_actual_singles source deletion.sourceWellFormed]
  change (c2635_singles H targetRoots targetLinks).card ≤
    (c2635_singles G sourceRoots sourceLinks).card + 2
  by_cases inside : deletion.site.atom ∈ source.layers.regularClosedPrefixAtoms upper
  · let pair := source.incidence.bottomPortPair
      deletion.sourceWellFormed.atomsHaveTwoBottomPorts deletion.site.atom
    let first := deletion.lineEquiv
      (source.incidence.lineOfEdge (source.incidence.portEdge pair.first))
    let second := deletion.lineEquiv
      (source.incidence.lineOfEdge (source.incidence.portEdge pair.second))
    let iso := deletion.closedPrefixLineGraphIso_insertEdge_of_site_mem upper inside
    have rootMap (p : source.incidence.Line) : targetRoots (iso.vertexEquiv p) ↔ sourceRoots p :=
      deletion.lineCrossesAt_map_iff upper p
    have linkMap (p : source.incidence.Line) : targetLinks (iso.vertexEquiv p) ↔ sourceLinks p :=
      deletion.lineHasInitialLink_map_iff p
    have cards : (c2635_singles G sourceRoots sourceLinks).card =
        (c2635_singles (H.insertEdge first second) targetRoots targetLinks).card :=
      c2635_card_iso iso sourceRoots sourceLinks targetRoots targetLinks rootMap linkMap
    rw [cards]
    exact c2635_card_insert H targetRoots targetLinks first second
  · let iso := deletion.closedPrefixLineGraphIso_of_site_not_mem upper inside
    have rootMap (p : source.incidence.Line) : targetRoots (iso.vertexEquiv p) ↔ sourceRoots p :=
      deletion.lineCrossesAt_map_iff upper p
    have linkMap (p : source.incidence.Line) : targetLinks (iso.vertexEquiv p) ↔ sourceLinks p :=
      deletion.lineHasInitialLink_map_iff p
    have cards := c2635_card_iso iso sourceRoots sourceLinks targetRoots targetLinks rootMap linkMap
    change (c2635_singles G sourceRoots sourceLinks).card =
      (c2635_singles H targetRoots targetLinks).card at cards
    rw [← cards]
    exact Nat.le_add_right _ _

end ODeletion
end
end Boltzmann.Molecule
