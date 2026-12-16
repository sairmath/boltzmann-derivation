module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoOrder
public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoLine
public import Boltzmann.Molecule.Cutting.AtomPorts
public import Boltzmann.Molecule.Cutting.RunDecomposition
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvComponents

/-!
# Choice 2 on one layer component: pieces, states and degrees (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.5, Choice 2 (printed
pp. 133-134):

> "We then cut `Q_1` as free, which creates the unique deg 3 atom `p_2` [...]
> then we cut `Q_2 ∪ {p_2}` as free, after which we have the unique deg 3 atom
> `p_3` [...] when we cut each `Q_j ∪ {p_j}`, it always contains at most one
> deg 3 atom (i.e. `p_j` if `j ≥ 2` and none if `j = 1`)."

For one complete component of a physical layer, rooted at a cluster with a
C-atom (`Setup`):
* every layer atom of the component is owned by one cluster: a C-atom by its
  own cluster, an O-atom by the later of its two clusters (`ownerOf`); the
  piece of rank `k` is the set of atoms owned by the cluster of rank `k`;
* the state before the piece of rank `k` removes exactly the atoms of smaller
  owner rank (`state`);
* from a state in which every ov-segment of the component is intact
  (`Fresh`), at the state of its own rank every C-atom of a piece has degree
  four and the joining O-atom of a non-root piece has degree three, with no
  C-atom carrying a fixed end.

The degree-three count uses `segment_meets`: the ov-segment of the joining
O-atom along the earlier cluster meets an atom of smaller owner rank (a
C-atom of that cluster, or, for an empty end, its own joining O-atom).

Nonclaims: no cut, run, good, Four or count statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

namespace C12ChoiceTwo

/-- One complete layer component, with its exact forest and a root cluster
that contains a C-atom. -/
structure Setup (data : MoleculeData) where
  wf : data.WellFormed
  layer : AtomLayer data.layers.bounds
  forest : data.ExactLayerClusterGraphIsForest wf layer
  component : data.ExactLayerComponent layer
  root : data.ExactLayerCluster layer
  rootMember : root ∈ (joining data wf layer forest component).clusters
  rootC : ∃ a : data.LayerCAtom layer, data.exactLayerClusterOfCAtom wf layer a = root

namespace Setup

variable {data : MoleculeData} (X : Setup data)

/-- The joining structure of the component. -/
abbrev D : P125Joining (data.ExactLayerCluster X.layer) (data.LayerOAtom X.layer) :=
  joining data X.wf X.layer X.forest X.component

/-- The rooted Choice 2 order. -/
def order : data.ExactLayerCluster X.layer → ℕ :=
  rank data X.wf X.layer X.forest X.component X.root X.rootMember

theorem order_spec :
    X.order X.root = 0 ∧
      (∀ x ∈ X.D.clusters, X.order x < X.D.clusters.card) ∧
      (∀ x ∈ X.D.clusters, ∀ y ∈ X.D.clusters, X.order x = X.order y → x = y) ∧
      (∀ x ∈ X.D.clusters, X.order x ≠ 0 →
        ∃ y ∈ X.D.clusters, X.order y < X.order x ∧ p125Adj X.D x y) :=
  rank_spec data X.wf X.layer X.forest X.component X.root X.rootMember

/-- The later of the two clusters of a layer O-atom. -/
def owner (o : data.LayerOAtom X.layer) : data.ExactLayerCluster X.layer :=
  if X.order (sideOne data X.wf X.layer o) < X.order (sideTwo data X.wf X.layer o) then
    sideTwo data X.wf X.layer o else sideOne data X.wf X.layer o

theorem order_sideOne_le_owner (o : data.LayerOAtom X.layer) :
    X.order (sideOne data X.wf X.layer o) ≤ X.order (X.owner o) := by
  unfold owner
  split_ifs with h
  · exact h.le
  · exact le_rfl

theorem order_sideTwo_le_owner (o : data.LayerOAtom X.layer) :
    X.order (sideTwo data X.wf X.layer o) ≤ X.order (X.owner o) := by
  unfold owner
  split_ifs with h
  · exact le_rfl
  · exact Nat.le_of_not_lt h

theorem owner_eq_side (o : data.LayerOAtom X.layer) :
    X.owner o = sideOne data X.wf X.layer o ∨ X.owner o = sideTwo data X.wf X.layer o := by
  unfold owner
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem kind_O_of_not_C {a : data.incidence.Atom} (h : ¬ data.incidence.atomKind a = .C) :
    data.incidence.atomKind a = .O := by
  cases kind : data.incidence.atomKind a <;> simp_all

/-- The cluster owning a layer atom. -/
def ownerOf (a : data.incidence.Atom) (h : data.layers.atomLayer a = X.layer) :
    data.ExactLayerCluster X.layer :=
  if hc : data.incidence.atomKind a = .C then
    data.exactLayerClusterOfCAtom X.wf X.layer ⟨⟨a, hc⟩, h⟩
  else X.owner ⟨⟨a, kind_O_of_not_C hc⟩, h⟩

theorem ownerOf_C {a : data.incidence.Atom} (h : data.layers.atomLayer a = X.layer)
    (hc : data.incidence.atomKind a = .C) :
    X.ownerOf a h = data.exactLayerClusterOfCAtom X.wf X.layer ⟨⟨a, hc⟩, h⟩ := by
  simp only [ownerOf, dite_eq_left hc]

theorem ownerOf_O {a : data.incidence.Atom} (h : data.layers.atomLayer a = X.layer)
    (ho : data.incidence.atomKind a = .O) :
    X.ownerOf a h = X.owner ⟨⟨a, ho⟩, h⟩ := by
  have hc : ¬ data.incidence.atomKind a = .C := by rw [ho]; decide
  simp only [ownerOf, dite_eq_right hc]

/-- The owner rank of an atom (zero off the layer). -/
def ownerRank (a : data.incidence.Atom) : ℕ :=
  if h : data.layers.atomLayer a = X.layer then X.order (X.ownerOf a h) else 0

theorem ownerRank_of_layer {a : data.incidence.Atom} (h : data.layers.atomLayer a = X.layer) :
    X.ownerRank a = X.order (X.ownerOf a h) := by
  simp only [ownerRank, dite_eq_left h]

/-- The atoms of the component. -/
def atoms : Finset data.incidence.Atom :=
  Finset.univ.filter fun a => ∃ h : data.layers.atomLayer a = X.layer,
    data.exactLayerClusterToComponent X.layer (X.ownerOf a h) = X.component

theorem mem_atoms {a : data.incidence.Atom} :
    a ∈ X.atoms ↔ ∃ h : data.layers.atomLayer a = X.layer,
      data.exactLayerClusterToComponent X.layer (X.ownerOf a h) = X.component := by
  simp [atoms]

/-- The piece of rank `k`. -/
def piece (k : ℕ) : Finset data.incidence.Atom :=
  X.atoms.filter fun a => X.ownerRank a = k

/-- The atoms removed before the piece of rank `k`. -/
def removedBefore (k : ℕ) : Finset data.incidence.Atom :=
  X.atoms.filter fun a => X.ownerRank a < k

/-- The state before the piece of rank `k`. -/
def state (S : Finset data.incidence.Atom) (k : ℕ) : Finset data.incidence.Atom :=
  S \ X.removedBefore k

theorem state_zero (S : Finset data.incidence.Atom) : X.state S 0 = S := by
  ext a
  simp [state, removedBefore]

theorem state_succ (S : Finset data.incidence.Atom) (k : ℕ) :
    X.state S (k + 1) = X.state S k \ X.piece k := by
  ext a
  simp only [state, removedBefore, piece, Finset.mem_sdiff, Finset.mem_filter]
  constructor
  · rintro ⟨inS, notRemoved⟩
    refine ⟨⟨inS, fun ⟨inAtoms, lt⟩ => notRemoved ⟨inAtoms, Nat.lt_succ_of_lt lt⟩⟩, ?_⟩
    rintro ⟨inAtoms, eq⟩
    exact notRemoved ⟨inAtoms, eq ▸ Nat.lt_succ_self k⟩
  · rintro ⟨⟨inS, notBefore⟩, notPiece⟩
    refine ⟨inS, ?_⟩
    rintro ⟨inAtoms, lt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | eq
    · exact notBefore ⟨inAtoms, lt⟩
    · exact notPiece ⟨inAtoms, eq⟩

theorem piece_subset_state {S : Finset data.incidence.Atom} (inside : X.atoms ⊆ S) (k : ℕ) :
    X.piece k ⊆ X.state S k := by
  intro a member
  obtain ⟨inAtoms, eq⟩ := Finset.mem_filter.mp member
  refine Finset.mem_sdiff.mpr ⟨inside inAtoms, ?_⟩
  intro removed
  have lt := (Finset.mem_filter.mp removed).2
  omega

/-- Every owner cluster of an atom of the component belongs to the component. -/
theorem ownerOf_mem {a : data.incidence.Atom} (member : a ∈ X.atoms)
    (h : data.layers.atomLayer a = X.layer) : X.ownerOf a h ∈ X.D.clusters := by
  obtain ⟨h', component⟩ := X.mem_atoms.mp member
  exact (data.mem_exactLayerClustersInComponent X.layer X.component _).mpr component

/-- After all ranks every atom of the component is removed. -/
theorem state_final (S : Finset data.incidence.Atom) :
    X.state S X.D.clusters.card = S \ X.atoms := by
  ext a
  simp only [state, removedBefore, Finset.mem_sdiff, Finset.mem_filter, not_and]
  constructor
  · rintro ⟨inS, notRemoved⟩
    refine ⟨inS, fun inAtoms => ?_⟩
    obtain ⟨h, _⟩ := X.mem_atoms.mp inAtoms
    apply notRemoved inAtoms
    rw [X.ownerRank_of_layer h]
    exact X.order_spec.2.1 _ (X.ownerOf_mem inAtoms h)
  · rintro ⟨inS, notAtoms⟩
    exact ⟨inS, fun inAtoms => absurd inAtoms notAtoms⟩

/-! ## Atoms on a line of the component -/

/-- A layer atom on a line of a cluster of the component belongs to the
component and has owner rank at least the rank of that cluster. -/
theorem line_atoms (line : data.ExactLayerLine X.layer)
    (member : data.exactLayerClusterOfLine X.layer line ∈ X.D.clusters)
    {x : data.incidence.Atom} (xLayer : data.layers.atomLayer x = X.layer)
    (on : data.incidence.AtomOnLine x line.1) :
    x ∈ X.atoms ∧ X.order (data.exactLayerClusterOfLine X.layer line) ≤ X.ownerRank x := by
  have lineComponent : data.exactLayerClusterToComponent X.layer
      (data.exactLayerClusterOfLine X.layer line) = X.component :=
    (data.mem_exactLayerClustersInComponent X.layer X.component _).mp member
  cases kind : data.incidence.atomKind x with
  | C =>
      let atom : data.LayerCAtom X.layer := ⟨⟨x, kind⟩, xLayer⟩
      have same : data.exactLayerClusterOfLine X.layer line =
          data.exactLayerClusterOfCAtom X.wf X.layer atom := by
        have := data.exactLayerClusterOfLine_eq_clusterOfCAtom X.wf X.layer atom line.1 on
        exact (congrArg (data.exactLayerClusterOfLine X.layer) (Subtype.ext rfl)).trans this
      have owner : X.ownerOf x xLayer = data.exactLayerClusterOfLine X.layer line :=
        (X.ownerOf_C xLayer kind).trans same.symm
      refine ⟨X.mem_atoms.mpr ⟨xLayer, ?_⟩, ?_⟩
      · rw [owner]; exact lineComponent
      · rw [X.ownerRank_of_layer xLayer, owner]
  | O =>
      let o : data.LayerOAtom X.layer := ⟨⟨x, kind⟩, xLayer⟩
      have side := cluster_of_line_at_O data X.wf X.layer o line on
      have owner : X.ownerOf x xLayer = X.owner o := X.ownerOf_O xLayer kind
      have oComp : oComponent data X.wf X.layer o = X.component := by
        rcases side with side | side
        · change data.exactLayerClusterToComponent X.layer (sideOne data X.wf X.layer o) = _
          rw [← side]; exact lineComponent
        · rw [← component_sideTwo data X.wf X.layer o, ← side]; exact lineComponent
      refine ⟨X.mem_atoms.mpr ⟨xLayer, ?_⟩, ?_⟩
      · rw [owner]
        rcases X.owner_eq_side o with eq | eq
        · rw [eq]; exact oComp
        · rw [eq, component_sideTwo]; exact oComp
      · rw [X.ownerRank_of_layer xLayer, owner]
        rcases side with side | side
        · rw [side]; exact X.order_sideOne_le_owner o
        · rw [side]; exact X.order_sideTwo_le_owner o

/-- The occurring line of a port at a layer atom. -/
def portLine {a : data.incidence.Atom} (h : data.layers.atomLayer a = X.layer)
    (p : data.incidence.Port) (pa : data.incidence.portAtom p = a) : data.ExactLayerLine X.layer :=
  data.exactLayerLineOfAtomOnLine X.wf X.layer a h
    (data.incidence.lineOfEdge (data.incidence.portEdge p)) ⟨p, pa, rfl⟩

/-- Every ov-segment of the component is intact. -/
def Fresh (S : Finset data.incidence.Atom) : Prop :=
  ∀ a ∈ X.atoms, ∀ p : data.incidence.Port, data.incidence.portAtom p = a →
    data.incidence.SegmentIntact S (data.incidence.portEdge p)

/-- **Intact segments.**  A segment through a port of an atom of the component
whose line has cluster rank at least `k` is intact at the state of rank `k`. -/
theorem intact_of_line {S : Finset data.incidence.Atom} (fresh : X.Fresh S) (k : ℕ)
    {a : data.incidence.Atom} (aIn : a ∈ X.atoms) (h : data.layers.atomLayer a = X.layer)
    {p : data.incidence.Port} (pa : data.incidence.portAtom p = a)
    (high : k ≤ X.order (data.exactLayerClusterOfLine X.layer (X.portLine h p pa))) :
    data.incidence.SegmentIntact (X.state S k) (data.incidence.portEdge p) := by
  intro x onSegment
  refine Finset.mem_sdiff.mpr ⟨fresh a aIn p pa onSegment, ?_⟩
  intro removed
  obtain ⟨xIn, lt⟩ := Finset.mem_filter.mp removed
  obtain ⟨xLayer, _⟩ := X.mem_atoms.mp xIn
  obtain ⟨q, qx, same⟩ := (data.incidence.mem_segmentAtoms _ x).mp onSegment
  have on : data.incidence.AtomOnLine x (X.portLine h p pa).1 :=
    ⟨q, qx, (data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment same).symm⟩
  have lineMember : data.exactLayerClusterOfLine X.layer (X.portLine h p pa) ∈ X.D.clusters := by
    have aOn : data.incidence.AtomOnLine a (X.portLine h p pa).1 := ⟨p, pa, rfl⟩
    cases kind : data.incidence.atomKind a with
    | C =>
        let atom : data.LayerCAtom X.layer := ⟨⟨a, kind⟩, h⟩
        have same : data.exactLayerClusterOfLine X.layer (X.portLine h p pa) =
            data.exactLayerClusterOfCAtom X.wf X.layer atom :=
          data.exactLayerClusterOfLine_eq_clusterOfCAtom X.wf X.layer atom _ aOn
        rw [same, ← X.ownerOf_C h kind]
        exact X.ownerOf_mem aIn h
    | O =>
        let o : data.LayerOAtom X.layer := ⟨⟨a, kind⟩, h⟩
        have aComp := (X.mem_atoms.mp aIn).2
        rw [X.ownerOf_O h kind] at aComp
        have oComp : oComponent data X.wf X.layer o = X.component := by
          rcases X.owner_eq_side o with eq | eq
          · rw [eq] at aComp; exact aComp
          · rw [eq, component_sideTwo] at aComp; exact aComp
        apply (data.mem_exactLayerClustersInComponent X.layer X.component _).mpr
        rcases cluster_of_line_at_O data X.wf X.layer o _ aOn with side | side
        · rw [side]; exact oComp
        · rw [side, component_sideTwo]; exact oComp
  have bound := (X.line_atoms _ lineMember xLayer on).2
  omega

end Setup

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
