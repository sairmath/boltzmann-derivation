module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoState
public import Boltzmann.Molecule.Cutting.CutRegular

/-!
# Choice 2 on one layer component: degrees at the cut states (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.5, Choice 2 (printed
p. 133): "when we cut each `Q_j ∪ {p_j}`, it always contains at most one deg 3
atom (i.e. `p_j` if `j ≥ 2` and none if `j = 1`)".

On a full molecule, from a state in which the component is untouched:
* `degree_C`: every C-atom of the component has degree four at the state of
  its own rank;
* `degree_O`: every layer O-atom of the component has degree three at the
  state of its own rank.  Its ov-segment along the earlier of its two
  clusters meets an atom of smaller owner rank (`segment_meets`): a C-atom of
  that cluster, or, when that cluster is an empty end (never the root, which
  has a C-atom), its own joining O-atom.  Its segments along the later
  cluster are intact, and regularity leaves exactly one fixed port;
* `noCBottom`: no C-atom of a piece carries a fixed end at its state.

Nonclaims: no cut, run, good, Four or count statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

namespace C12ChoiceTwo

-- Copied from the source-local helpers of the published
-- `Section14JoiningDegree`; no private declaration is referenced.
private theorem fixed_same_segment_eq (N : RawIncidence) (path : N.LinePathWellFormed)
    (acyclic : N.ParentAcyclic) (regular : N.IsRegular) {S : Finset N.Atom} {a : N.Atom}
    (alive : a ∈ S) (kind : N.atomKind a = .O) {q r : N.Port}
    (qa : N.portAtom q = a) (ra : N.portAtom r = a)
    (qFixed : N.portForm S q = .nonemptyEnd .fixed)
    (rFixed : N.portForm S r = .nonemptyEnd .fixed)
    (same : N.SameMaximalOvSegment (N.portEdge q) (N.portEdge r)) : q = r := by
  have line := N.lineOfEdge_eq_of_sameMaximalOvSegment same
  by_cases side : N.portSide q = N.portSide r
  · exact N.port_eq_of_same_atom_side_line path acyclic (qa.trans ra.symm) side line
  · obtain ⟨other, serial, free⟩ := N.isRegularIn path regular S q (qa ▸ alive) (qa ▸ kind) qFixed
    have equal : other = r := N.port_eq_of_same_atom_side_line path acyclic
      (serial.1.symm.trans (qa.trans ra.symm))
      (Side.eq_of_ne_of_ne serial.2.1 side) (serial.2.2.symm.trans line)
    rw [equal, rFixed] at free
    cases free

private theorem degree_three_of_one_fixed_segment (N : RawIncidence) (path : N.LinePathWellFormed)
    (acyclic : N.ParentAcyclic) (regular : N.IsRegular)
    (top : N.AtomsHaveTwoTopPorts) (bottom : N.AtomsHaveTwoBottomPorts)
    {S : Finset N.Atom} {atom : N.Atom} (alive : atom ∈ S) (kind : N.atomKind atom = .O)
    (hasFixed : ∃ port : N.Port, N.portAtom port = atom ∧ N.portForm S port = .nonemptyEnd .fixed)
    (same : ∀ q r : N.Port, N.portAtom q = atom → N.portAtom r = atom →
      N.portForm S q = .nonemptyEnd .fixed → N.portForm S r = .nonemptyEnd .fixed →
      N.SameMaximalOvSegment (N.portEdge q) (N.portEdge r)) : N.degreeIn S atom = 3 := by
  obtain ⟨fixedPort, fixedAtom, fixed⟩ := hasFixed
  have card : (N.fixedPortsIn S atom).card = 1 := by
    apply Finset.card_eq_one.mpr
    refine ⟨fixedPort, ?_⟩
    ext port
    rw [N.mem_fixedPortsIn, Finset.mem_singleton]
    constructor
    · rintro ⟨atAtom, fixedHere⟩
      exact fixed_same_segment_eq N path acyclic regular alive kind atAtom fixedAtom fixedHere fixed
        (same port fixedPort atAtom fixedAtom fixedHere fixed)
    · rintro rfl; exact ⟨fixedAtom, fixed⟩
  have total := N.degreeIn_add_card_fixedPortsIn top bottom S atom
  rw [card] at total
  omega

namespace Setup

variable {data : MoleculeData} (X : Setup data)

/-- On a full molecule an intact port carries no fixed end. -/
theorem not_fixed_of_intact (full : data.IsFull) {S : Finset data.incidence.Atom}
    {p : data.incidence.Port} (intact : data.incidence.SegmentIntact S (data.incidence.portEdge p)) :
    data.incidence.portForm S p ≠ .nonemptyEnd .fixed := by
  rw [data.incidence.portForm_of_intact intact]
  exact (data.incidence.isFull_iff_no_fixedEnd.mp full) _

/-- The owner of a joining relation of smaller earlier rank. -/
theorem owner_of_joins {p : data.LayerOAtom X.layer} {x y : data.ExactLayerCluster X.layer}
    (joins : p125Joins X.D p x y) (lt : X.order y < X.order x) : X.owner p = x := by
  unfold owner
  rcases joins.2 with ⟨one, two⟩ | ⟨one, two⟩
  · change sideOne data X.wf X.layer p = x at one
    change sideTwo data X.wf X.layer p = y at two
    rw [one, two, ite_eq_right (by omega)]
  · change sideOne data X.wf X.layer p = y at one
    change sideTwo data X.wf X.layer p = x at two
    rw [one, two, ite_eq_left lt]

/-- Both clusters of an O-atom of the component belong to the component. -/
theorem sides_mem {a : data.incidence.Atom} (aIn : a ∈ X.atoms)
    (h : data.layers.atomLayer a = X.layer) (kind : data.incidence.atomKind a = .O) :
    sideOne data X.wf X.layer ⟨⟨a, kind⟩, h⟩ ∈ X.D.clusters ∧
      sideTwo data X.wf X.layer ⟨⟨a, kind⟩, h⟩ ∈ X.D.clusters := by
  let o : data.LayerOAtom X.layer := ⟨⟨a, kind⟩, h⟩
  have aComp := (X.mem_atoms.mp aIn).2
  rw [X.ownerOf_O h kind] at aComp
  have oComp : oComponent data X.wf X.layer o = X.component := by
    rcases X.owner_eq_side o with eq | eq
    · rw [eq] at aComp; exact aComp
    · rw [eq, component_sideTwo] at aComp; exact aComp
  exact ⟨(data.mem_exactLayerClustersInComponent X.layer X.component _).mpr oComp,
    (data.mem_exactLayerClustersInComponent X.layer X.component _).mpr
      ((component_sideTwo data X.wf X.layer o).trans oComp)⟩

/-- Two ports of a layer O-atom whose lines have the same cluster lie on the
same line. -/
theorem line_eq_of_cluster_eq {a : data.incidence.Atom} (h : data.layers.atomLayer a = X.layer)
    (kind : data.incidence.atomKind a = .O) {r q : data.incidence.Port}
    (ra : data.incidence.portAtom r = a) (qa : data.incidence.portAtom q = a)
    (same : data.exactLayerClusterOfLine X.layer (X.portLine h r ra) =
      data.exactLayerClusterOfLine X.layer (X.portLine h q qa)) :
    data.incidence.lineOfEdge (data.incidence.portEdge r) =
      data.incidence.lineOfEdge (data.incidence.portEdge q) := by
  let o : data.LayerOAtom X.layer := ⟨⟨a, kind⟩, h⟩
  let pair := data.incidence.bottomPortPair X.wf.atomsHaveTwoBottomPorts a
  have distinct := sides_ne data X.wf X.layer X.forest o
  have toOne (p : data.incidence.Port) (pa : data.incidence.portAtom p = a)
      (eq : data.incidence.lineOfEdge (data.incidence.portEdge p) =
        data.incidence.lineOfEdge (data.incidence.portEdge pair.first)) :
      data.exactLayerClusterOfLine X.layer (X.portLine h p pa) = sideOne data X.wf X.layer o :=
    congrArg (data.exactLayerClusterOfLine X.layer) (Subtype.ext eq)
  have toTwo (p : data.incidence.Port) (pa : data.incidence.portAtom p = a)
      (eq : data.incidence.lineOfEdge (data.incidence.portEdge p) =
        data.incidence.lineOfEdge (data.incidence.portEdge pair.second)) :
      data.exactLayerClusterOfLine X.layer (X.portLine h p pa) = sideTwo data X.wf X.layer o :=
    congrArg (data.exactLayerClusterOfLine X.layer) (Subtype.ext eq)
  rcases line_at_atom_branch data X.wf a _ ⟨r, ra, rfl⟩ with rl | rl <;>
    rcases line_at_atom_branch data X.wf a _ ⟨q, qa, rfl⟩ with ql | ql
  · exact rl.trans ql.symm
  · exact absurd ((toOne r ra rl).symm.trans (same.trans (toTwo q qa ql))) distinct
  · exact absurd ((toOne q qa ql).symm.trans (same.symm.trans (toTwo r ra rl))) distinct
  · exact rl.trans ql.symm

/-- The owner rank of a layer O-atom is its owner's order. -/
theorem ownerRank_O {a : data.incidence.Atom} (h : data.layers.atomLayer a = X.layer)
    (kind : data.incidence.atomKind a = .O) :
    X.ownerRank a = X.order (X.owner ⟨⟨a, kind⟩, h⟩) := by
  rw [X.ownerRank_of_layer h, X.ownerOf_O h kind]

/-- The cluster of the line of a port of a layer C-atom is its own cluster. -/
theorem portLine_cluster_C {a : data.incidence.Atom} (h : data.layers.atomLayer a = X.layer)
    (kind : data.incidence.atomKind a = .C) {p : data.incidence.Port}
    (pa : data.incidence.portAtom p = a) :
    data.exactLayerClusterOfLine X.layer (X.portLine h p pa) = X.ownerOf a h := by
  rw [X.ownerOf_C h kind]
  exact data.exactLayerClusterOfLine_eq_clusterOfCAtom X.wf X.layer ⟨⟨a, kind⟩, h⟩ _ ⟨p, pa, rfl⟩

/-- A layer O-atom of the component has a bottom port along its earlier
cluster. -/
theorem prior_port {a : data.incidence.Atom} (aIn : a ∈ X.atoms)
    (h : data.layers.atomLayer a = X.layer) (kind : data.incidence.atomKind a = .O) :
    ∃ (q : data.incidence.Port) (qa : data.incidence.portAtom q = a),
      data.incidence.portSide q = .bottom ∧
        X.order (data.exactLayerClusterOfLine X.layer (X.portLine h q qa)) < X.ownerRank a := by
  let o : data.LayerOAtom X.layer := ⟨⟨a, kind⟩, h⟩
  let pair := data.incidence.bottomPortPair X.wf.atomsHaveTwoBottomPorts a
  obtain ⟨oneMem, twoMem⟩ := X.sides_mem aIn h kind
  have injective := X.order_spec.2.2.1
  have distinct := sides_ne data X.wf X.layer X.forest o
  have firstAt := (data.incidence.mem_bottomPortsAt a pair.first).mp pair.first_mem
  have secondAt := (data.incidence.mem_bottomPortsAt a pair.second).mp pair.second_mem
  rw [X.ownerRank_O h kind]
  unfold owner
  split_ifs with lt
  · refine ⟨pair.first, firstAt.1, firstAt.2, ?_⟩
    exact lt
  · refine ⟨pair.second, secondAt.1, secondAt.2, ?_⟩
    have le : X.order (sideTwo data X.wf X.layer o) ≤ X.order (sideOne data X.wf X.layer o) :=
      Nat.le_of_not_lt lt
    have ne : X.order (sideTwo data X.wf X.layer o) ≠ X.order (sideOne data X.wf X.layer o) :=
      fun equal => distinct (injective _ oneMem _ twoMem equal.symm)
    exact lt_of_le_of_ne le ne

/-- **The earlier segment is broken.**  At the state of its own rank, the
ov-segment of a bottom port of a layer O-atom along a cluster of smaller rank
meets an atom of smaller owner rank. -/
theorem broken_prior {S : Finset data.incidence.Atom} {a : data.incidence.Atom}
    (aIn : a ∈ X.atoms) (h : data.layers.atomLayer a = X.layer)
    (kind : data.incidence.atomKind a = .O) {q : data.incidence.Port}
    (qa : data.incidence.portAtom q = a) (qSide : data.incidence.portSide q = .bottom)
    (lt : X.order (data.exactLayerClusterOfLine X.layer (X.portLine h q qa)) < X.ownerRank a) :
    ¬ data.incidence.SegmentIntact (X.state S (X.ownerRank a)) (data.incidence.portEdge q) := by
  intro intact
  set line := X.portLine h q qa with lineDef
  let o : data.LayerOAtom X.layer := ⟨⟨a, kind⟩, h⟩
  have qBottom : q ∈ data.incidence.bottomPortsAt a :=
    (data.incidence.mem_bottomPortsAt a q).mpr ⟨qa, qSide⟩
  obtain ⟨up, serialO⟩ := X.wf.linePathWellFormed.exists_serialAt_portEdge qBottom
  have aOn : data.incidence.AtomOnLine a line.1 := ⟨q, qa, rfl⟩
  have lineMem : data.exactLayerClusterOfLine X.layer line ∈ X.D.clusters := by
    obtain ⟨oneMem, twoMem⟩ := X.sides_mem aIn h kind
    rcases cluster_of_line_at_O data X.wf X.layer o line aOn with side | side
    · rw [side]; exact oneMem
    · rw [side]; exact twoMem
  have removed (z : data.incidence.Atom) (zSeg : z ∈ data.incidence.segmentAtoms (data.incidence.portEdge q))
      (zIn : z ∈ X.atoms) (zRank : X.ownerRank z < X.ownerRank a) : False :=
    (Finset.mem_sdiff.mp (intact zSeg)).2 (Finset.mem_filter.mpr ⟨zIn, zRank⟩)
  by_cases empty : data.ExactLayerCEmptyLine X.layer line
  · -- an empty end: its own joining O-atom lies on the same segment
    have notRoot : data.exactLayerClusterOfLine X.layer line ≠ X.root := by
      intro equal
      obtain ⟨r0, r0eq⟩ := X.rootC
      exact data.exactLayerClusterOfCAtom_ne_of_cEmpty X.wf X.layer line empty r0
        (r0eq.trans equal.symm)
    obtain ⟨⟨p', c''⟩, ⟨joins, lt'⟩, _⟩ := exactly_one_joiner data X.wf X.layer X.forest X.component
      X.root X.rootMember lineMem notRoot
    have ownerP : X.owner p' = data.exactLayerClusterOfLine X.layer line :=
      X.owner_of_joins joins lt'
    have pOn : data.incidence.AtomOnLine p'.1.1 line.1 := by
      let pairP := data.incidence.bottomPortPair X.wf.atomsHaveTwoBottomPorts p'.1.1
      have onBranch (port : data.incidence.Port) (mem : port ∈ data.incidence.bottomPortsAt p'.1.1)
          (cluster : data.exactLayerClusterOfLine X.layer
            (data.exactLayerLineOfAtomOnLine X.wf X.layer p'.1.1 p'.2
              (data.incidence.lineOfEdge (data.incidence.portEdge port))
              (data.atomOnLine_lineOfEdge_portEdge mem)) =
            data.exactLayerClusterOfLine X.layer line) :
          data.incidence.AtomOnLine p'.1.1 line.1 := by
        have same : data.ExactSameLayerCluster X.layer line _ :=
          (data.exactLayerClusterOfLine_eq_iff X.layer _ _).mp cluster.symm
        have lineEq := MoleculeData.ExactSameLayerCluster.eq_of_cEmpty same empty
        rw [lineEq]
        exact data.atomOnLine_lineOfEdge_portEdge mem
      rcases joins.2 with ⟨one, _⟩ | ⟨_, two⟩
      · exact onBranch pairP.first pairP.first_mem one
      · exact onBranch pairP.second pairP.second_mem two
    have pIn : p'.1.1 ∈ X.atoms := by
      refine X.mem_atoms.mpr ⟨p'.2, ?_⟩
      rw [X.ownerOf_O p'.2 p'.1.2]
      change data.exactLayerClusterToComponent X.layer (X.owner p') = X.component
      rw [ownerP]
      exact (data.mem_exactLayerClustersInComponent X.layer X.component _).mp lineMem
    have pRank : X.ownerRank p'.1.1 = X.order (data.exactLayerClusterOfLine X.layer line) := by
      rw [X.ownerRank_O p'.2 p'.1.2]
      exact congrArg X.order ownerP
    have different : a ≠ p'.1.1 := by
      intro equal
      have := pRank
      rw [← equal] at this
      omega
    obtain ⟨z, zSeg, zLayer, zOn, zCases⟩ :=
      segment_meets data X.wf X.layer h p'.2 different kind serialO pOn
    rcases zCases with equal | zC
    · subst equal
      exact removed _ zSeg pIn (by rw [pRank]; exact lt)
    · exact empty ⟨z, zLayer, zC, zOn⟩
  · -- a layer C-atom of the earlier cluster lies on the segment
    obtain ⟨y, yLayer, yKind, yOn⟩ := not_not.mp empty
    have different : a ≠ y := by
      intro equal
      rw [equal, yKind] at kind
      cases kind
    obtain ⟨z, zSeg, zLayer, zOn, zCases⟩ := segment_meets data X.wf X.layer h yLayer different kind
      serialO yOn
    have zC : data.incidence.atomKind z = .C := by
      rcases zCases with equal | zC
      · rw [equal]; exact yKind
      · exact zC
    have zFacts := X.line_atoms line lineMem zLayer zOn
    have zOwner : X.ownerOf z zLayer = data.exactLayerClusterOfLine X.layer line := by
      rw [X.ownerOf_C zLayer zC]
      exact (data.exactLayerClusterOfLine_eq_clusterOfCAtom X.wf X.layer ⟨⟨z, zC⟩, zLayer⟩ _ zOn).symm
    exact removed z zSeg zFacts.1 (by rw [X.ownerRank_of_layer zLayer, zOwner]; exact lt)

/-- **Degree four.**  A C-atom of the component has no fixed port at the state
of its own rank. -/
theorem no_fixed_C (full : data.IsFull) {S : Finset data.incidence.Atom} (fresh : X.Fresh S)
    {a : data.incidence.Atom} (aIn : a ∈ X.atoms) (h : data.layers.atomLayer a = X.layer)
    (kind : data.incidence.atomKind a = .C) {p : data.incidence.Port}
    (pa : data.incidence.portAtom p = a) :
    data.incidence.portForm (X.state S (X.ownerRank a)) p ≠ .nonemptyEnd .fixed := by
  apply not_fixed_of_intact full
  apply X.intact_of_line fresh _ aIn h pa
  rw [X.portLine_cluster_C h kind pa, X.ownerRank_of_layer h]

theorem degree_C (full : data.IsFull) {S : Finset data.incidence.Atom} (fresh : X.Fresh S)
    {a : data.incidence.Atom} (aIn : a ∈ X.atoms) (h : data.layers.atomLayer a = X.layer)
    (kind : data.incidence.atomKind a = .C) :
    data.incidence.degreeIn (X.state S (X.ownerRank a)) a = 4 := by
  have none : data.incidence.fixedPortsIn (X.state S (X.ownerRank a)) a = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p member
    obtain ⟨pa, fixed⟩ := (data.incidence.mem_fixedPortsIn _ _ _).mp member
    exact X.no_fixed_C full fresh aIn h kind pa fixed
  have total := data.incidence.degreeIn_add_card_fixedPortsIn X.wf.atomsHaveTwoTopPorts
    X.wf.atomsHaveTwoBottomPorts (X.state S (X.ownerRank a)) a
  rw [none, Finset.card_empty] at total
  omega

/-- **Degree three.**  A layer O-atom of the component has exactly one fixed
port at the state of its own rank. -/
theorem degree_O (full : data.IsFull) (regular : data.incidence.IsRegular)
    {S : Finset data.incidence.Atom} (fresh : X.Fresh S) (inside : X.atoms ⊆ S)
    {a : data.incidence.Atom} (aIn : a ∈ X.atoms) (h : data.layers.atomLayer a = X.layer)
    (kind : data.incidence.atomKind a = .O) :
    data.incidence.degreeIn (X.state S (X.ownerRank a)) a = 3 := by
  let o : data.LayerOAtom X.layer := ⟨⟨a, kind⟩, h⟩
  have path := X.wf.linePathWellFormed
  obtain ⟨q, qa, qSide, qLt⟩ := X.prior_port aIn h kind
  have broken := X.broken_prior (S := S) aIn h kind qa qSide qLt
  have alive : a ∈ X.state S (X.ownerRank a) :=
    X.piece_subset_state inside _ (Finset.mem_filter.mpr ⟨aIn, rfl⟩)
  have qFixed : data.incidence.portForm (X.state S (X.ownerRank a)) q = .nonemptyEnd .fixed :=
    data.incidence.portForm_of_broken_oAtom_bottom broken (by rw [qa]; exact kind) qSide
  -- every fixed port lies on the line of `q`
  have onPrior (r : data.incidence.Port) (ra : data.incidence.portAtom r = a)
      (rFixed : data.incidence.portForm (X.state S (X.ownerRank a)) r = .nonemptyEnd .fixed) :
      data.incidence.SameMaximalOvSegment (data.incidence.portEdge r) (data.incidence.portEdge q) := by
    have notIntact : ¬ data.incidence.SegmentIntact (X.state S (X.ownerRank a))
        (data.incidence.portEdge r) := fun intact => not_fixed_of_intact full intact rFixed
    have notOwner : data.exactLayerClusterOfLine X.layer (X.portLine h r ra) ≠ X.owner o := by
      intro equal
      apply notIntact
      apply X.intact_of_line fresh _ aIn h ra
      rw [equal, X.ownerRank_O h kind]
    have qNotOwner : data.exactLayerClusterOfLine X.layer (X.portLine h q qa) ≠ X.owner o := by
      intro equal
      rw [equal, ← X.ownerRank_O h kind] at qLt
      exact lt_irrefl _ qLt
    have rOn : data.incidence.AtomOnLine a (X.portLine h r ra).1 := ⟨r, ra, rfl⟩
    have qOn : data.incidence.AtomOnLine a (X.portLine h q qa).1 := ⟨q, qa, rfl⟩
    have sameCluster : data.exactLayerClusterOfLine X.layer (X.portLine h r ra) =
        data.exactLayerClusterOfLine X.layer (X.portLine h q qa) := by
      rcases cluster_of_line_at_O data X.wf X.layer o _ rOn with rs | rs <;>
        rcases cluster_of_line_at_O data X.wf X.layer o _ qOn with qs | qs <;>
        rcases X.owner_eq_side o with os | os
      all_goals first
        | exact rs.trans qs.symm
        | exact absurd (rs.trans os.symm) notOwner
        | exact absurd (qs.trans os.symm) qNotOwner
    have sameLine := X.line_eq_of_cluster_eq h kind ra qa sameCluster
    by_cases side : data.incidence.portSide r = data.incidence.portSide q
    · have equal := data.incidence.port_eq_of_same_atom_side_line path X.wf.parentAcyclic
        (ra.trans qa.symm) side sameLine
      rw [equal]
      exact data.incidence.sameMaximalOvSegment_refl _
    · exact data.incidence.sameMaximalOvSegment_of_serialPortsAt (by rw [ra]; exact kind)
        ⟨ra.trans qa.symm, side, sameLine⟩
  exact degree_three_of_one_fixed_segment data.incidence path X.wf.parentAcyclic regular
    X.wf.atomsHaveTwoTopPorts X.wf.atomsHaveTwoBottomPorts alive kind ⟨q, qa, qFixed⟩
    (fun r r' ra r'a rFixed r'Fixed =>
      (onPrior r ra rFixed).trans (data.incidence.sameMaximalOvSegment_symm (onPrior r' r'a r'Fixed)))

/-- No C-atom of a piece carries a fixed end at its state. -/
theorem noCBottom (full : data.IsFull) {S : Finset data.incidence.Atom} (fresh : X.Fresh S)
    (k : ℕ) : data.incidence.NoCBottomFixedEndIn (X.state S k) (X.piece k) := by
  intro p member kind _ fixed
  obtain ⟨aIn, rank⟩ := Finset.mem_filter.mp member
  obtain ⟨h, _⟩ := X.mem_atoms.mp aIn
  have := X.no_fixed_C full fresh aIn h kind rfl
  rw [rank] at this
  exact this fixed

theorem noCTop (full : data.IsFull) {S : Finset data.incidence.Atom} (fresh : X.Fresh S)
    (k : ℕ) : data.incidence.NoCTopFixedEndIn (X.state S k) (X.piece k) := by
  intro p member kind _ fixed
  obtain ⟨aIn, rank⟩ := Finset.mem_filter.mp member
  obtain ⟨h, _⟩ := X.mem_atoms.mp aIn
  have := X.no_fixed_C full fresh aIn h kind rfl
  rw [rank] at this
  exact this fixed

end Setup

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
