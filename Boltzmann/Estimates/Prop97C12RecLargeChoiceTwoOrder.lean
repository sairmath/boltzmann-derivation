module

public import Boltzmann.Molecule.ExactDefinition320
public import Boltzmann.Molecule.DeletedClusterGraphComponents
public import Boltzmann.Molecule.Cutting.Proposition125
public import Boltzmann.Molecule.Cutting.ToyLayerBottomCycleGraph

/-!
# Choice 2 on one layer component: the rooted cluster order (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.5, Choice 2 (printed
pp. 133-134), used by Proposition 12.11 for its small-bottom case ("we argue as
Choice 2", p. 141) and for the strongly degenerate pairs of the unrefined
layer `ℓ1`:

> "let `Q_j` be the clusters in `Q'` defined as above, which are joined by
> O-atoms to form the full component `Q'` [...] first choose `Q_1`
> arbitrarily, and each time choose one remaining cluster `Q_j` that is joined
> with some `Q_j'` (`j' < j`) by some O-atom [...] each `Q_j` is joined with
> exactly one `Q_j'` (`j' < j`) by exactly one O-atom, say `p_j`."

For one complete component `κ` of a physical layer of an actual molecule:
* the exact clusters of `κ` (empty ends included) and the layer O-atoms of `κ`
  form a `P125Joining`, read from the exact auxiliary cluster multigraph of
  Definition 3.20(1c);
* the Definition 3.20(1c) forest condition gives distinct sides and
  `p125NoCycleThrough`; nothing of Proposition 10.4(3) is carried as a
  hypothesis;
* complete-component connectivity gives `p125Connected`;
* the printed reordering, started at any chosen root cluster, has exactly one
  earlier joining O-atom at every other cluster;
* the pieces: each layer C-atom with its cluster, each layer O-atom with the
  later of its two clusters.

Nonclaims: no cut, state, degree, run, good or Four statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence Boltzmann.Combinatorics

noncomputable section

namespace C12ChoiceTwo

variable (data : MoleculeData) (wf : data.WellFormed) (layer : AtomLayer data.layers.bounds)

/-! ## The two clusters of a layer O-atom -/

/-- The cluster of the first selected bottom branch of a layer O-atom. -/
def sideOne (o : data.LayerOAtom layer) : data.ExactLayerCluster layer :=
  data.exactLayerClusterOfOBottomPort wf layer o
    ⟨(data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts o.1.1).first,
      (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts o.1.1).first_mem⟩

/-- The cluster of the second selected bottom branch of a layer O-atom. -/
def sideTwo (o : data.LayerOAtom layer) : data.ExactLayerCluster layer :=
  data.exactLayerClusterOfOBottomPort wf layer o
    ⟨(data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts o.1.1).second,
      (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts o.1.1).second_mem⟩

/-- A layer O-atom is the edge of the auxiliary multigraph between its two
clusters. -/
theorem connects_sides (o : data.LayerOAtom layer) :
    (data.exactLayerAuxiliaryClusterMultigraph wf layer).Connects o
      (sideOne data wf layer o) (sideTwo data wf layer o) := rfl

-- Copied from the source-local argument `c2601_lineAtAtom_branch` of the
-- published `ODeletionExactLayerComponents`; no private declaration is used.
/-- Every line through an atom is the line of one of its two bottom branches. -/
theorem line_at_atom_branch (atom : data.incidence.Atom) (line : data.incidence.Line)
    (touch : data.incidence.AtomOnLine atom line) :
    let pair := data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom
    line = data.incidence.lineOfEdge (data.incidence.portEdge pair.first) ∨
      line = data.incidence.lineOfEdge (data.incidence.portEdge pair.second) := by
  obtain ⟨port, hp, hl⟩ := touch
  have hi : data.incidence.EdgeAtAtomOnSide atom (data.incidence.portSide port)
      (data.incidence.portEdge port) :=
    (data.incidence.edgeAtAtomOnSide_iff _ _ _).mpr ⟨port, hp, rfl, rfl⟩
  obtain ⟨lower, upper, serial, whereEdge⟩ :=
    wf.linePathWellFormed.exists_serialAt_of_incidence hi
  have owner : data.incidence.lineOfEdge lower = line := by
    rcases whereEdge with whereEdge | whereEdge
    · exact whereEdge ▸ hl
    · exact serial.2.2.trans (whereEdge ▸ hl)
  exact owner ▸
    (data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts atom).serialBranch_line_eq_first_or_second
      serial

/-- Every occurring line through a layer O-atom is owned by one of its two
clusters. -/
theorem cluster_of_line_at_O (o : data.LayerOAtom layer) (line : data.ExactLayerLine layer)
    (on : data.incidence.AtomOnLine o.1.1 line.1) :
    data.exactLayerClusterOfLine layer line = sideOne data wf layer o ∨
      data.exactLayerClusterOfLine layer line = sideTwo data wf layer o := by
  rcases line_at_atom_branch data wf o.1.1 line.1 on with same | same
  · exact Or.inl (congrArg (data.exactLayerClusterOfLine layer) (Subtype.ext same))
  · exact Or.inr (congrArg (data.exactLayerClusterOfLine layer) (Subtype.ext same))

/-- The complete layer component of a layer O-atom. -/
def oComponent (o : data.LayerOAtom layer) : data.ExactLayerComponent layer :=
  data.exactLayerClusterToComponent layer (sideOne data wf layer o)

/-- Both clusters of a layer O-atom lie in its component. -/
theorem component_sideTwo (o : data.LayerOAtom layer) :
    data.exactLayerClusterToComponent layer (sideTwo data wf layer o) =
      oComponent data wf layer o := by
  let pair := data.incidence.bottomPortPair wf.atomsHaveTwoBottomPorts o.1.1
  change data.exactLayerComponentOfLine layer
      (data.exactLayerLineOfAtomOnLine wf layer o.1.1 o.2
        (data.incidence.lineOfEdge (data.incidence.portEdge pair.second))
        (data.atomOnLine_lineOfEdge_portEdge pair.second_mem)) =
    data.exactLayerComponentOfLine layer
      (data.exactLayerLineOfAtomOnLine wf layer o.1.1 o.2
        (data.incidence.lineOfEdge (data.incidence.portEdge pair.first))
        (data.atomOnLine_lineOfEdge_portEdge pair.first_mem))
  rw [data.exactLayerComponentOfLine_eq_iff]
  exact Relation.EqvGen.rel _ _ ⟨o.1.1, o.2, data.atomOnLine_lineOfEdge_portEdge pair.second_mem,
    data.atomOnLine_lineOfEdge_portEdge pair.first_mem⟩

/-! ## Forest consequences -/

/-- The two clusters of a layer O-atom are distinct: a loop edge would be a
cycle of the auxiliary forest. -/
theorem sides_ne (forest : data.ExactLayerClusterGraphIsForest wf layer)
    (o : data.LayerOAtom layer) : sideOne data wf layer o ≠ sideTwo data wf layer o := by
  intro equal
  let G := data.exactLayerAuxiliaryClusterMultigraph wf layer
  have alternate : (G.edgeSubgraph (Finset.univ.erase o)).SameComponent
      (sideOne data wf layer o) (sideTwo data wf layer o) := by
    rw [equal]
    exact Relation.EqvGen.refl _
  have positive := G.toy_circuitRank_pos_of_erase_connected o _ _
    (connects_sides data wf layer o) alternate
  have zero := G.circuitRank_eq_zero_iff_isForest.mpr forest
  omega

/-- The joining structure of the clusters of one complete layer component. -/
def joining (forest : data.ExactLayerClusterGraphIsForest wf layer)
    (component : data.ExactLayerComponent layer) :
    P125Joining (data.ExactLayerCluster layer) (data.LayerOAtom layer) where
  clusters := data.exactLayerClustersInComponent layer component
  joiners := Finset.univ.filter fun o => oComponent data wf layer o = component
  sideOne := sideOne data wf layer
  sideTwo := sideTwo data wf layer
  sideOne_mem _ member :=
    (data.mem_exactLayerClustersInComponent layer component _).mpr (Finset.mem_filter.mp member).2
  sideTwo_mem o member :=
    (data.mem_exactLayerClustersInComponent layer component _).mpr
      ((component_sideTwo data wf layer o).trans (Finset.mem_filter.mp member).2)
  sides_ne o _ := sides_ne data wf layer forest o

/-- A joining in the component structure is an edge of the auxiliary
multigraph. -/
theorem connects_of_joins (forest : data.ExactLayerClusterGraphIsForest wf layer)
    (component : data.ExactLayerComponent layer) {o : data.LayerOAtom layer}
    {a b : data.ExactLayerCluster layer}
    (joins : p125Joins (joining data wf layer forest component) o a b) :
    (data.exactLayerAuxiliaryClusterMultigraph wf layer).Connects o a b := by
  change Sym2.mk (sideOne data wf layer o) (sideTwo data wf layer o) = Sym2.mk a b
  rcases joins.2 with ⟨first, second⟩ | ⟨first, second⟩
  · change sideOne data wf layer o = a at first
    change sideTwo data wf layer o = b at second
    rw [first, second]
  · change sideOne data wf layer o = b at first
    change sideTwo data wf layer o = a at second
    rw [first, second]
    exact Sym2.eq_swap

/-- **No cycle through a joining O-atom.**  A chain of joinings avoiding `o`
between its two clusters would be a path of the auxiliary multigraph with the
edge `o` erased, hence a cycle of the forest. -/
theorem noCycle (forest : data.ExactLayerClusterGraphIsForest wf layer)
    (component : data.ExactLayerComponent layer) :
    p125NoCycleThrough (joining data wf layer forest component) := by
  intro o _ path
  let G := data.exactLayerAuxiliaryClusterMultigraph wf layer
  have transport {a b : data.ExactLayerCluster layer}
      (run : Relation.ReflTransGen (p125AdjAvoiding (joining data wf layer forest component) o) a b) :
      (G.edgeSubgraph (Finset.univ.erase o)).SameComponent a b := by
    induction run with
    | refl => exact Relation.EqvGen.refl _
    | @tail middle last _ step ih =>
      obtain ⟨other, different, joined⟩ := step
      exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _
        ⟨⟨other, by simp [different]⟩, connects_of_joins data wf layer forest component joined⟩)
  have positive := G.toy_circuitRank_pos_of_erase_connected o _ _
    (connects_sides data wf layer o) (transport path)
  have zero := G.circuitRank_eq_zero_iff_isForest.mpr forest
  omega

/-- One direct step of complete-component connectivity between two lines is a
joining, or the two lines have the same cluster. -/
private theorem adjacent_step (forest : data.ExactLayerClusterGraphIsForest wf layer)
    (component : data.ExactLayerComponent layer) {first second : data.ExactLayerLine layer}
    (adjacent : data.ExactLayerAdjacent layer first second)
    (inComponent : data.exactLayerComponentOfLine layer first = component) :
    Relation.ReflTransGen (p125Adj (joining data wf layer forest component))
      (data.exactLayerClusterOfLine layer first) (data.exactLayerClusterOfLine layer second) := by
  obtain ⟨atom, atomLayer, firstOn, secondOn⟩ := adjacent
  have sameComponent : data.exactLayerComponentOfLine layer second = component := by
    refine Eq.trans ?_ inComponent
    rw [data.exactLayerComponentOfLine_eq_iff]
    exact Relation.EqvGen.rel _ _ ⟨atom, atomLayer, secondOn, firstOn⟩
  cases kind : data.incidence.atomKind atom with
  | C =>
      have same : data.exactLayerClusterOfLine layer first =
          data.exactLayerClusterOfLine layer second := by
        rw [data.exactLayerClusterOfLine_eq_iff]
        exact Relation.EqvGen.rel _ _ ⟨atom, atomLayer, kind, firstOn, secondOn⟩
      rw [same]
  | O =>
      let o : data.LayerOAtom layer := ⟨⟨atom, kind⟩, atomLayer⟩
      have firstSide := cluster_of_line_at_O data wf layer o first firstOn
      have secondSide := cluster_of_line_at_O data wf layer o second secondOn
      have member : o ∈ (joining data wf layer forest component).joiners := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases firstSide with side | side
        · change data.exactLayerClusterToComponent layer (sideOne data wf layer o) = component
          rw [← side]
          exact inComponent
        · rw [← component_sideTwo data wf layer o, ← side]
          exact inComponent
      have joined (a b : data.ExactLayerCluster layer)
          (ha : a = sideOne data wf layer o ∨ a = sideTwo data wf layer o)
          (hb : b = sideOne data wf layer o ∨ b = sideTwo data wf layer o) :
          Relation.ReflTransGen (p125Adj (joining data wf layer forest component)) a b := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨o, member, Or.inl ⟨rfl, rfl⟩⟩
        · exact Relation.ReflTransGen.single ⟨o, member, Or.inr ⟨rfl, rfl⟩⟩
        · exact Relation.ReflTransGen.refl
      exact joined _ _ firstSide secondSide

/-- **The clusters of a complete component are connected by joinings.** -/
theorem connected (forest : data.ExactLayerClusterGraphIsForest wf layer)
    (component : data.ExactLayerComponent layer) :
    p125Connected (joining data wf layer forest component) := by
  have along : ∀ first second : data.ExactLayerLine layer,
      data.ExactSameLayerComponent layer first second →
      data.exactLayerComponentOfLine layer first = component →
      Relation.ReflTransGen (p125Adj (joining data wf layer forest component))
        (data.exactLayerClusterOfLine layer first) (data.exactLayerClusterOfLine layer second) := by
    intro first second same
    induction same with
    | rel x y adjacent =>
        intro inComponent
        exact adjacent_step data wf layer forest component adjacent inComponent
    | refl x =>
        intro _
        exact Relation.ReflTransGen.refl
    | symm x y forward ih =>
        intro inComponent
        have xComponent : data.exactLayerComponentOfLine layer x = component :=
          ((data.exactLayerComponentOfLine_eq_iff layer x y).mpr forward).trans inComponent
        exact p125_reflTransGen_symm (fun _ _ h => p125_adj_symm h) (ih xComponent)
    | trans x y z forward backward ih₁ ih₂ =>
        intro inComponent
        have yComponent : data.exactLayerComponentOfLine layer y = component :=
          ((data.exactLayerComponentOfLine_eq_iff layer x y).mpr forward).symm.trans inComponent
        exact (ih₁ inComponent).trans (ih₂ yComponent)
  intro a ha b hb
  induction a using Quotient.inductionOn with
  | h first =>
  induction b using Quotient.inductionOn with
  | h second =>
  have firstComponent : data.exactLayerComponentOfLine layer first = component :=
    (data.mem_exactLayerClustersInComponent layer component _).mp ha
  have secondComponent : data.exactLayerComponentOfLine layer second = component :=
    (data.mem_exactLayerClustersInComponent layer component _).mp hb
  have same : data.ExactSameLayerComponent layer first second :=
    (data.exactLayerComponentOfLine_eq_iff layer first second).mp
      (firstComponent.trans secondComponent.symm)
  exact along first second same firstComponent

/-! ## The rooted order -/

/-- **Choice 2, the reordering**, started at a chosen root cluster. -/
theorem rooted_order (forest : data.ExactLayerClusterGraphIsForest wf layer)
    (component : data.ExactLayerComponent layer) (root : data.ExactLayerCluster layer)
    (rootMember : root ∈ (joining data wf layer forest component).clusters) :
    let D := joining data wf layer forest component
    ∃ rank : data.ExactLayerCluster layer → ℕ,
      rank root = 0 ∧
      (∀ x ∈ D.clusters, rank x < D.clusters.card) ∧
      (∀ x ∈ D.clusters, ∀ y ∈ D.clusters, rank x = rank y → x = y) ∧
      (∀ x ∈ D.clusters, rank x ≠ 0 → ∃ y ∈ D.clusters, rank y < rank x ∧ p125Adj D x y) := by
  intro D
  let initial : P125OrderState (data.ExactLayerCluster layer) :=
    ⟨{root}, D.clusters.erase root, fun _ => 0⟩
  have invariant : P125OrderInvariant D initial := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have same : x = root := Finset.mem_singleton.mp hx
      subst x
      exact Finset.notMem_erase _ _
    · change {root} ∪ D.clusters.erase root = D.clusters
      rw [← Finset.insert_eq, Finset.insert_erase rootMember]
    · intro x _
      change 0 < ({root} : Finset (data.ExactLayerCluster layer)).card
      simp
    · intro x hx y hy _
      exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
    · intro x _
      exact ⟨root, Finset.mem_singleton_self _, rfl⟩
    · intro x _ nonzero
      exact False.elim (nonzero rfl)
  obtain ⟨final, reach, finalInvariant, terminal⟩ :=
    p125_exists_terminal_orderRun (connected data wf layer forest component) initial invariant
  have preserved : P125OrderInvariant D final ∧ root ∈ final.chosen ∧ final.rank root = 0 := by
    clear finalInvariant terminal
    induction reach with
    | refl => exact ⟨invariant, Finset.mem_singleton_self _, rfl⟩
    | @tail mid last _ step ih =>
      refine ⟨p125_orderStep_invariant step ih.1, ?_⟩
      cases step with
      | @start v empty _ =>
        exact False.elim (Finset.notMem_empty root (empty ▸ ih.2.1))
      | @extend u v _ remaining _ =>
        have different : root ≠ v := by
          intro equal
          exact ih.1.disjoint root ih.2.1 (equal.symm ▸ remaining)
        exact ⟨Finset.mem_insert_of_mem ih.2.1,
          (Function.update_of_ne different _ _).trans ih.2.2⟩
  have chosen : final.chosen = D.clusters := by
    rw [← finalInvariant.cover, terminal, Finset.union_empty]
  refine ⟨final.rank, preserved.2.2, ?_, ?_, ?_⟩
  · intro x hx
    rw [← chosen] at hx ⊢
    exact finalInvariant.rank_lt x hx
  · intro x hx y hy equal
    rw [← chosen] at hx hy
    exact finalInvariant.rank_injOn x hx y hy equal
  · intro x hx nonzero
    rw [← chosen] at hx ⊢
    exact finalInvariant.joined x hx nonzero

/-- The rooted Choice 2 order of a component, chosen once. -/
def rank (forest : data.ExactLayerClusterGraphIsForest wf layer)
    (component : data.ExactLayerComponent layer) (root : data.ExactLayerCluster layer)
    (rootMember : root ∈ (joining data wf layer forest component).clusters) :
    data.ExactLayerCluster layer → ℕ :=
  Classical.choose (rooted_order data wf layer forest component root rootMember)

theorem rank_spec (forest : data.ExactLayerClusterGraphIsForest wf layer)
    (component : data.ExactLayerComponent layer) (root : data.ExactLayerCluster layer)
    (rootMember : root ∈ (joining data wf layer forest component).clusters) :
    let D := joining data wf layer forest component
    let r := rank data wf layer forest component root rootMember
    r root = 0 ∧
      (∀ x ∈ D.clusters, r x < D.clusters.card) ∧
      (∀ x ∈ D.clusters, ∀ y ∈ D.clusters, r x = r y → x = y) ∧
      (∀ x ∈ D.clusters, r x ≠ 0 → ∃ y ∈ D.clusters, r y < r x ∧ p125Adj D x y) :=
  Classical.choose_spec (rooted_order data wf layer forest component root rootMember)

/-- **Choice 2, printed page 133.**  Every cluster other than the root is
joined to an earlier cluster by exactly one O-atom of the component, which
reaches exactly one earlier cluster. -/
theorem exactly_one_joiner (forest : data.ExactLayerClusterGraphIsForest wf layer)
    (component : data.ExactLayerComponent layer) (root : data.ExactLayerCluster layer)
    (rootMember : root ∈ (joining data wf layer forest component).clusters)
    {cluster : data.ExactLayerCluster layer}
    (member : cluster ∈ (joining data wf layer forest component).clusters)
    (different : cluster ≠ root) :
    ∃! pa : data.LayerOAtom layer × data.ExactLayerCluster layer,
      p125Joins (joining data wf layer forest component) pa.1 cluster pa.2 ∧
        rank data wf layer forest component root rootMember pa.2 <
          rank data wf layer forest component root rootMember cluster := by
  obtain ⟨zero, _, injective, joined⟩ := rank_spec data wf layer forest component root rootMember
  have nonzero : rank data wf layer forest component root rootMember cluster ≠ 0 := by
    intro equal
    exact different (injective cluster member root rootMember (equal.trans zero.symm))
  exact p125_exactly_one_joinerBelow (noCycle data wf layer forest component) injective joined
    member nonzero

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
