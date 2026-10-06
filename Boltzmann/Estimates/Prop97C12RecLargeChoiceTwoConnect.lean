module

public import Boltzmann.Estimates.Prop97C12RecLargeChoiceTwoDegree

/-!
# Choice 2 on one layer component: every piece is ov-connected (cc, P12.11)

Locked arXiv:2408.07818v3, proof of Proposition 12.5, Choice 2 (printed
p. 133): each `Q_j ∪ {p_j}` is cut "together", and Proposition 12.2 is then
applied to it as one connected molecule.

At the state of its own rank, every piece of a component is ov-connected
through segments intact in that state, with every path vertex in the piece
(`proposition1218SameOvComponentWithin`):
* two C-atoms of the cluster on one line are joined through the C-atoms of the
  cluster between them (layer convexity, `serial_chain_head_split`);
* C-atoms on lines of one cluster are joined through common C-atoms;
* a layer O-atom owned by a cluster with a C-atom meets a C-atom of that
  cluster on its later segment (`segment_meets`);
* the piece of an empty end is its unique joining O-atom.

Nonclaims: no cut, run, good, Four or count statement.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

namespace C12ChoiceTwo

/-- Two distinct atoms of one maximal ov-segment, intact in a state, are
ov-adjacent in that state. -/
theorem ovAdjacentIn_of_mem_segment (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) {S : Finset M.Atom} {f : M.Port} {b : M.Atom}
    (hb : b ∈ M.segmentAtoms (M.portEdge f)) (hne : b ≠ M.portAtom f)
    (intact : M.SegmentIntact S (M.portEdge f)) :
    M.proposition1218OvAdjacentIn S (M.portAtom f) b := by
  obtain ⟨q, qAtom, same, sees⟩ := M.exists_port_seesAtom_of_mem_segmentAtoms hpath hacyclic hb hne
  have qIntact : M.SegmentIntact S (M.portEdge q) := (M.segmentIntact_congr S same).mp intact
  cases side : M.portSide q with
  | bottom =>
      exact Or.inr ⟨q, qAtom, side, qIntact, fun equal => hne equal.symm, sees⟩
  | top =>
      obtain ⟨r, rAtom, rSide, rSame, rSees⟩ := M.exists_bottom_port_of_seesAtom_top side sees
      refine Or.inl ⟨r, rAtom, rSide, (M.segmentIntact_congr S rSame).mp qIntact, hne, ?_⟩
      rw [← qAtom]
      exact rSees

namespace Setup

variable {data : MoleculeData} (X : Setup data)

/-- The relation generating connectivity inside the piece of rank `k`. -/
abbrev Step (S : Finset data.incidence.Atom) (k : ℕ) :
    data.incidence.AtomIn (X.piece k) → data.incidence.AtomIn (X.piece k) → Prop :=
  fun x y => data.incidence.proposition1218OvAdjacentIn (X.state S k) x.1 y.1

/-- A layer C-atom on a line of a cluster of the component lies in the piece
of that cluster's rank. -/
theorem mem_piece_of_line (line : data.ExactLayerLine X.layer)
    (member : data.exactLayerClusterOfLine X.layer line ∈ X.D.clusters)
    {z : data.incidence.Atom} (zLayer : data.layers.atomLayer z = X.layer)
    (zC : data.incidence.atomKind z = .C) (zOn : data.incidence.AtomOnLine z line.1) :
    z ∈ X.piece (X.order (data.exactLayerClusterOfLine X.layer line)) := by
  refine Finset.mem_filter.mpr ⟨(X.line_atoms line member zLayer zOn).1, ?_⟩
  rw [X.ownerRank_of_layer zLayer, X.ownerOf_C zLayer zC]
  exact congrArg X.order
    (data.exactLayerClusterOfLine_eq_clusterOfCAtom X.wf X.layer ⟨⟨z, zC⟩, zLayer⟩ _ zOn).symm

/-- A port of an atom of the piece of rank `k` whose line has cluster rank `k`
is intact at the state of rank `k`; adjacency along it stays in the state. -/
theorem step_of_segment {S : Finset data.incidence.Atom} (fresh : X.Fresh S)
    (k : ℕ) {w z : data.incidence.Atom} (hw : w ∈ X.piece k) (hz : z ∈ X.piece k)
    (h : data.layers.atomLayer w = X.layer) {f : data.incidence.Port}
    (fa : data.incidence.portAtom f = w)
    (high : k ≤ X.order (data.exactLayerClusterOfLine X.layer (X.portLine h f fa)))
    (zSeg : z ∈ data.incidence.segmentAtoms (data.incidence.portEdge f)) :
    Relation.EqvGen (X.Step S k) ⟨w, hw⟩ ⟨z, hz⟩ := by
  by_cases equal : z = w
  · subst equal
    exact Relation.EqvGen.refl _
  · have intact := X.intact_of_line fresh k (Finset.mem_filter.mp hw).1 h fa high
    have adjacent := ovAdjacentIn_of_mem_segment data.incidence X.wf.linePathWellFormed
      X.wf.parentAcyclic zSeg (by rw [fa]; exact equal) intact
    rw [fa] at adjacent
    exact Relation.EqvGen.rel _ _ adjacent

/-- **One line.**  Two C-atoms of a cluster on one of its lines are connected
inside their piece. -/
theorem same_line_connected {S : Finset data.incidence.Atom}
    (fresh : X.Fresh S) (line : data.ExactLayerLine X.layer)
    (member : data.exactLayerClusterOfLine X.layer line ∈ X.D.clusters)
    {u v : data.incidence.Atom}
    (hu : u ∈ X.piece (X.order (data.exactLayerClusterOfLine X.layer line)))
    (hv : v ∈ X.piece (X.order (data.exactLayerClusterOfLine X.layer line)))
    (uC : data.incidence.atomKind u = .C) (vC : data.incidence.atomKind v = .C)
    (uOn : data.incidence.AtomOnLine u line.1) (vOn : data.incidence.AtomOnLine v line.1) :
    Relation.EqvGen (X.Step S (X.order (data.exactLayerClusterOfLine X.layer line))) ⟨u, hu⟩ ⟨v, hv⟩ := by
  set k := X.order (data.exactLayerClusterOfLine X.layer line) with kDef
  have hpath := X.wf.linePathWellFormed
  have convex := r105LineConvex_atomsAt hpath X.wf.parentLayersMonotone X.layer
  -- the directed statement, from the lower atom to the upper one
  have directed : ∀ {u v : data.incidence.Atom} (hu : u ∈ X.piece k) (hv : v ∈ X.piece k),
      data.incidence.atomKind u = .C → data.incidence.atomKind v = .C →
      ∀ {ub ut vb vt : data.incidence.Edge}, data.incidence.SerialAt u ub ut →
      data.incidence.SerialAt v vb vt → data.incidence.lineOfEdge ub = line.1 →
      data.incidence.EdgePrecedes ub vb →
      Relation.EqvGen (X.Step S k) ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v hu hv uC vC ub ut vb vt serialU serialV ubLine prec
    have uLayer : data.layers.atomLayer u = X.layer := (X.mem_atoms.mp (Finset.mem_filter.mp hu).1).1
    have vLayer : data.layers.atomLayer v = X.layer := (X.mem_atoms.mp (Finset.mem_filter.mp hv).1).1
    have uIn : u ∈ data.layers.atomsAt X.layer := (data.layers.mem_atomsAt X.layer u).mpr uLayer
    have vIn : v ∈ data.layers.atomsAt X.layer := (data.layers.mem_atomsAt X.layer v).mpr vLayer
    have chain := reflTransGen_of_edgePrecedes_serialAt data.incidence hpath serialU prec
    have main : ∀ (e : data.incidence.Edge), Relation.ReflTransGen data.incidence.SerialNext e vb →
        Relation.ReflTransGen data.incidence.SerialNext ut e →
        ∀ (w : data.incidence.Atom) (hw : w ∈ X.piece k), data.incidence.atomKind w = .C →
        ∀ {wb wt : data.incidence.Edge}, data.incidence.SerialAt w wb wt →
        Relation.ReflTransGen data.incidence.OSerialNext wt e →
        Relation.EqvGen (X.Step S k) ⟨w, hw⟩ ⟨v, hv⟩ := by
      intro e chainE
      induction chainE using Relation.ReflTransGen.head_induction_on with
      | refl =>
          intro _ w hw wC wb wt serialW toV
          have wLayer : data.layers.atomLayer w = X.layer :=
            (X.mem_atoms.mp (Finset.mem_filter.mp hw).1).1
          obtain ⟨f, fa, fSide, fEdge⟩ := (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp serialW.2.1
          have vSeg : v ∈ data.incidence.segmentAtoms (data.incidence.portEdge f) := by
            rw [fEdge]
            exact mem_segmentAtoms_of_edgeAt data.incidence (sameSegment_of_oSerial data.incidence toV)
              serialV.1
          apply X.step_of_segment fresh k hw hv wLayer fa _ vSeg
          rw [X.portLine_cluster_C wLayer wC fa, ← X.ownerRank_of_layer wLayer]
          exact ((Finset.mem_filter.mp hw).2).ge
      | head step rest ih =>
          intro fromU w hw wC wb wt serialW toE
          obtain ⟨x, serialX⟩ := step
          cases xKind : data.incidence.atomKind x with
          | O =>
              exact ih (fromU.tail ⟨x, serialX⟩) w hw wC serialW (toE.tail ⟨x, xKind, serialX⟩)
          | C =>
              -- `x` lies between `u` and `v`, hence in the layer and in the piece
              have prec₁ : data.incidence.EdgePrecedes ub _ := Relation.TransGen.head' ⟨u, serialU⟩ fromU
              have prec₂ : data.incidence.EdgePrecedes _ vb := Relation.TransGen.head' ⟨x, serialX⟩ rest
              have between : data.incidence.R105Between line.1 u x v :=
                ⟨ub, _, vb, ubLine, ⟨ut, serialU⟩, ⟨_, serialX⟩, ⟨vt, serialV⟩, prec₁, prec₂⟩
              have xLayer : data.layers.atomLayer x = X.layer :=
                (data.layers.mem_atomsAt X.layer x).mp (convex _ u x v uIn vIn between)
              have xOn : data.incidence.AtomOnLine x line.1 := by
                rw [← ubLine, data.incidence.lineOfEdge_eq_of_edgePrecedes prec₁]
                exact atomOnLine_of_edgeAt data.incidence serialX.1
              have hx : x ∈ X.piece k := X.mem_piece_of_line line member xLayer xKind xOn
              have wLayer : data.layers.atomLayer w = X.layer :=
                (X.mem_atoms.mp (Finset.mem_filter.mp hw).1).1
              obtain ⟨f, fa, _, fEdge⟩ := (data.incidence.edgeAtAtomOnSide_iff _ _ _).mp serialW.2.1
              have xSeg : x ∈ data.incidence.segmentAtoms (data.incidence.portEdge f) := by
                rw [fEdge]
                exact mem_segmentAtoms_of_edgeAt data.incidence (sameSegment_of_oSerial data.incidence toE)
                  serialX.1
              have wx : Relation.EqvGen (X.Step S k) ⟨w, hw⟩ ⟨x, hx⟩ := by
                apply X.step_of_segment fresh k hw hx wLayer fa _ xSeg
                rw [X.portLine_cluster_C wLayer wC fa, ← X.ownerRank_of_layer wLayer]
                exact ((Finset.mem_filter.mp hw).2).ge
              exact Relation.EqvGen.trans _ _ _ wx
                (ih (fromU.tail ⟨x, serialX⟩) x hx xKind serialX Relation.ReflTransGen.refl)
    exact main ut chain Relation.ReflTransGen.refl u hu uC serialU Relation.ReflTransGen.refl
  obtain ⟨ub, ut, serialU, ubLine⟩ := exists_serialAt_of_atomOnLine data.incidence hpath uOn
  obtain ⟨vb, vt, serialV, vbLine⟩ := exists_serialAt_of_atomOnLine data.incidence hpath vOn
  by_cases equal : u = v
  · subst equal
    exact Relation.EqvGen.refl _
  · have distinct : ub ≠ vb := by
      intro same
      apply equal
      exact hpath.eq_atom_of_edgeAtAtomOnSide serialU.1 (same ▸ serialV.1)
    rcases hpath.edgePrecedes_total_of_same_line (ubLine.trans vbLine.symm) distinct with prec | prec
    · exact directed hu hv uC vC serialU serialV ubLine prec
    · exact Relation.EqvGen.symm _ _ (directed hv hu vC uC serialV serialU vbLine prec)

/-- An atom of the piece of a cluster's rank is owned by that cluster. -/
theorem ownerOf_eq_of_mem_piece {c : data.ExactLayerCluster X.layer} (cMem : c ∈ X.D.clusters)
    {a : data.incidence.Atom} (ha : a ∈ X.piece (X.order c)) (h : data.layers.atomLayer a = X.layer) :
    X.ownerOf a h = c := by
  obtain ⟨aIn, rank⟩ := Finset.mem_filter.mp ha
  rw [X.ownerRank_of_layer h] at rank
  exact X.order_spec.2.2.1 _ (X.ownerOf_mem aIn h) _ cMem rank

/-- `same_line_connected` for a line of a given cluster. -/
theorem same_line_connected_of_eq {S : Finset data.incidence.Atom} (fresh : X.Fresh S)
    {c : data.ExactLayerCluster X.layer} (cMem : c ∈ X.D.clusters) (line : data.ExactLayerLine X.layer)
    (lineC : data.exactLayerClusterOfLine X.layer line = c)
    {u v : data.incidence.Atom} (hu : u ∈ X.piece (X.order c)) (hv : v ∈ X.piece (X.order c))
    (uC : data.incidence.atomKind u = .C) (vC : data.incidence.atomKind v = .C)
    (uOn : data.incidence.AtomOnLine u line.1) (vOn : data.incidence.AtomOnLine v line.1) :
    Relation.EqvGen (X.Step S (X.order c)) ⟨u, hu⟩ ⟨v, hv⟩ := by
  subst lineC
  exact X.same_line_connected fresh line cMem hu hv uC vC uOn vOn

/-- **One cluster.**  Two C-atoms of the piece of a cluster are connected. -/
theorem cluster_connected {S : Finset data.incidence.Atom} (fresh : X.Fresh S)
    {c : data.ExactLayerCluster X.layer} (cMem : c ∈ X.D.clusters)
    {u v : data.incidence.Atom} (hu : u ∈ X.piece (X.order c)) (hv : v ∈ X.piece (X.order c))
    (uC : data.incidence.atomKind u = .C) (vC : data.incidence.atomKind v = .C) :
    Relation.EqvGen (X.Step S (X.order c)) ⟨u, hu⟩ ⟨v, hv⟩ := by
  have along : ∀ first second : data.ExactLayerLine X.layer,
      data.ExactSameLayerCluster X.layer first second →
      data.exactLayerClusterOfLine X.layer first = c →
      ∀ (u : data.incidence.Atom) (hu : u ∈ X.piece (X.order c)), data.incidence.atomKind u = .C →
        data.incidence.AtomOnLine u first.1 →
      ∀ (v : data.incidence.Atom) (hv : v ∈ X.piece (X.order c)), data.incidence.atomKind v = .C →
        data.incidence.AtomOnLine v second.1 →
      Relation.EqvGen (X.Step S (X.order c)) ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro first second same
    induction same with
    | rel x y adjacent =>
        intro xc u hu uC uOn v hv vC vOn
        obtain ⟨w, wLayer, wC, wx, wy⟩ := adjacent
        have yc : data.exactLayerClusterOfLine X.layer y = c := by
          refine Eq.trans ?_ xc
          exact (data.exactLayerClusterOfLine_eq_iff X.layer y x).mpr
            (Relation.EqvGen.rel _ _ ⟨w, wLayer, wC, wy, wx⟩)
        have xMem : data.exactLayerClusterOfLine X.layer x ∈ X.D.clusters := xc ▸ cMem
        have yMem : data.exactLayerClusterOfLine X.layer y ∈ X.D.clusters := yc ▸ cMem
        have hw : w ∈ X.piece (X.order c) := xc ▸ X.mem_piece_of_line x xMem wLayer wC wx
        have uw : Relation.EqvGen (X.Step S (X.order c)) ⟨u, hu⟩ ⟨w, hw⟩ :=
          X.same_line_connected_of_eq fresh cMem x xc hu hw uC wC uOn wx
        have wv : Relation.EqvGen (X.Step S (X.order c)) ⟨w, hw⟩ ⟨v, hv⟩ :=
          X.same_line_connected_of_eq fresh cMem y yc hw hv wC vC wy vOn
        exact Relation.EqvGen.trans _ _ _ uw wv
    | refl x =>
        intro xc u hu uC uOn v hv vC vOn
        exact X.same_line_connected_of_eq fresh cMem x xc hu hv uC vC uOn vOn
    | symm x y forward ih =>
        intro yc u hu uC uOn v hv vC vOn
        have xc : data.exactLayerClusterOfLine X.layer x = c :=
          ((data.exactLayerClusterOfLine_eq_iff X.layer x y).mpr forward).trans yc
        exact Relation.EqvGen.symm _ _ (ih xc v hv vC vOn u hu uC uOn)
    | trans x y z forward backward ih₁ ih₂ =>
        intro xc u hu uC uOn v hv vC vOn
        have yc : data.exactLayerClusterOfLine X.layer y = c :=
          ((data.exactLayerClusterOfLine_eq_iff X.layer x y).mpr forward).symm.trans xc
        by_cases empty : data.ExactLayerCEmptyLine X.layer y
        · have same : x = y := (MoleculeData.ExactSameLayerCluster.eq_of_cEmpty_either forward).2 empty
          subst same
          exact absurd ⟨u, (X.mem_atoms.mp (Finset.mem_filter.mp hu).1).1, uC, uOn⟩ empty
        · obtain ⟨w, wLayer, wC, wOn⟩ := not_not.mp empty
          have yMem : data.exactLayerClusterOfLine X.layer y ∈ X.D.clusters := yc ▸ cMem
          have hw : w ∈ X.piece (X.order c) := yc ▸ X.mem_piece_of_line y yMem wLayer wC wOn
          exact Relation.EqvGen.trans _ _ _ (ih₁ xc u hu uC uOn w hw wC wOn)
            (ih₂ yc w hw wC wOn v hv vC vOn)
  have uLayer : data.layers.atomLayer u = X.layer := (X.mem_atoms.mp (Finset.mem_filter.mp hu).1).1
  have vLayer : data.layers.atomLayer v = X.layer := (X.mem_atoms.mp (Finset.mem_filter.mp hv).1).1
  let lu := data.exactLayerCAtomLine X.wf X.layer ⟨⟨u, uC⟩, uLayer⟩
  let lv := data.exactLayerCAtomLine X.wf X.layer ⟨⟨v, vC⟩, vLayer⟩
  have luc : data.exactLayerClusterOfLine X.layer lu = c := by
    have := X.ownerOf_eq_of_mem_piece cMem hu uLayer
    rw [X.ownerOf_C uLayer uC] at this
    exact this
  have lvc : data.exactLayerClusterOfLine X.layer lv = c := by
    have := X.ownerOf_eq_of_mem_piece cMem hv vLayer
    rw [X.ownerOf_C vLayer vC] at this
    exact this
  have same : data.ExactSameLayerCluster X.layer lu lv :=
    (data.exactLayerClusterOfLine_eq_iff X.layer lu lv).mp (luc.trans lvc.symm)
  exact along lu lv same luc u hu uC
    (data.atomOnLine_exactLayerCAtomLine X.wf X.layer ⟨⟨u, uC⟩, uLayer⟩)
    v hv vC (data.atomOnLine_exactLayerCAtomLine X.wf X.layer ⟨⟨v, vC⟩, vLayer⟩)

/-- A bottom port of a layer O-atom along its owner cluster. -/
theorem owner_port {a : data.incidence.Atom} (h : data.layers.atomLayer a = X.layer)
    (kind : data.incidence.atomKind a = .O) :
    ∃ (f : data.incidence.Port) (fa : data.incidence.portAtom f = a),
      data.incidence.portSide f = .bottom ∧
        data.exactLayerClusterOfLine X.layer (X.portLine h f fa) = X.owner ⟨⟨a, kind⟩, h⟩ := by
  let pair := data.incidence.bottomPortPair X.wf.atomsHaveTwoBottomPorts a
  have firstAt := (data.incidence.mem_bottomPortsAt a pair.first).mp pair.first_mem
  have secondAt := (data.incidence.mem_bottomPortsAt a pair.second).mp pair.second_mem
  rcases X.owner_eq_side ⟨⟨a, kind⟩, h⟩ with one | two
  · exact ⟨pair.first, firstAt.1, firstAt.2, one.symm⟩
  · exact ⟨pair.second, secondAt.1, secondAt.2, two.symm⟩

/-- A layer O-atom owned by a cluster with a C-atom is connected to a C-atom
of its piece. -/
theorem O_connected_to_C {S : Finset data.incidence.Atom} (fresh : X.Fresh S)
    {c : data.ExactLayerCluster X.layer} (cMem : c ∈ X.D.clusters)
    (cC : ∃ y : data.LayerCAtom X.layer, data.exactLayerClusterOfCAtom X.wf X.layer y = c)
    {a : data.incidence.Atom} (ha : a ∈ X.piece (X.order c)) (aO : data.incidence.atomKind a = .O) :
    ∃ (z : data.incidence.Atom) (hz : z ∈ X.piece (X.order c)), data.incidence.atomKind z = .C ∧
      Relation.EqvGen (X.Step S (X.order c)) ⟨a, ha⟩ ⟨z, hz⟩ := by
  have aLayer : data.layers.atomLayer a = X.layer := (X.mem_atoms.mp (Finset.mem_filter.mp ha).1).1
  have ownerC : X.owner ⟨⟨a, aO⟩, aLayer⟩ = c := by
    have := X.ownerOf_eq_of_mem_piece cMem ha aLayer
    rwa [X.ownerOf_O aLayer aO] at this
  obtain ⟨f, fa, fSide, fCluster⟩ := X.owner_port aLayer aO
  rw [ownerC] at fCluster
  set line := X.portLine aLayer f fa with lineDef
  have lineMem : data.exactLayerClusterOfLine X.layer line ∈ X.D.clusters := fCluster ▸ cMem
  have notEmpty : ¬ data.ExactLayerCEmptyLine X.layer line := by
    intro empty
    obtain ⟨y, yc⟩ := cC
    exact data.exactLayerClusterOfCAtom_ne_of_cEmpty X.wf X.layer line empty y (yc.trans fCluster.symm)
  obtain ⟨y, yLayer, yC, yOn⟩ := not_not.mp notEmpty
  have fBottom : f ∈ data.incidence.bottomPortsAt a :=
    (data.incidence.mem_bottomPortsAt a f).mpr ⟨fa, fSide⟩
  obtain ⟨up, serialF⟩ := X.wf.linePathWellFormed.exists_serialAt_portEdge fBottom
  have different : a ≠ y := by
    intro equal
    rw [equal, yC] at aO
    cases aO
  obtain ⟨z, zSeg, zLayer, zOn, zCases⟩ :=
    segment_meets data X.wf X.layer aLayer yLayer different aO serialF yOn
  have zC : data.incidence.atomKind z = .C := by
    rcases zCases with equal | zC
    · rw [equal]; exact yC
    · exact zC
  have hz : z ∈ X.piece (X.order c) := fCluster ▸ X.mem_piece_of_line line lineMem zLayer zC zOn
  refine ⟨z, hz, zC, ?_⟩
  apply X.step_of_segment fresh _ ha hz aLayer fa _ zSeg
  rw [← lineDef, fCluster]

/-- Every layer O-atom of the component joins its owner to a cluster of
smaller rank. -/
theorem owner_joins {a : data.incidence.Atom} (aIn : a ∈ X.atoms)
    (h : data.layers.atomLayer a = X.layer) (kind : data.incidence.atomKind a = .O) :
    ∃ other, p125Joins X.D ⟨⟨a, kind⟩, h⟩ (X.owner ⟨⟨a, kind⟩, h⟩) other ∧
      X.order other < X.order (X.owner ⟨⟨a, kind⟩, h⟩) := by
  let o : data.LayerOAtom X.layer := ⟨⟨a, kind⟩, h⟩
  obtain ⟨oneMem, twoMem⟩ := X.sides_mem aIn h kind
  have distinct := sides_ne data X.wf X.layer X.forest o
  have joiner : o ∈ X.D.joiners := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have aComp := (X.mem_atoms.mp aIn).2
    rw [X.ownerOf_O h kind] at aComp
    rcases X.owner_eq_side o with eq | eq
    · rw [eq] at aComp; exact aComp
    · rw [eq, component_sideTwo] at aComp; exact aComp
  unfold owner
  split_ifs with lt
  · exact ⟨sideOne data X.wf X.layer o, ⟨joiner, Or.inr ⟨rfl, rfl⟩⟩, lt⟩
  · refine ⟨sideTwo data X.wf X.layer o, ⟨joiner, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    have le := Nat.le_of_not_lt lt
    have ne : X.order (sideTwo data X.wf X.layer o) ≠ X.order (sideOne data X.wf X.layer o) :=
      fun equal => distinct (X.order_spec.2.2.1 _ oneMem _ twoMem equal.symm)
    exact lt_of_le_of_ne le ne

/-- A cluster owns at most one layer O-atom. -/
theorem O_unique {c : data.ExactLayerCluster X.layer} (cMem : c ∈ X.D.clusters)
    {a b : data.incidence.Atom} (ha : a ∈ X.piece (X.order c)) (hb : b ∈ X.piece (X.order c))
    (aO : data.incidence.atomKind a = .O) (bO : data.incidence.atomKind b = .O) : a = b := by
  have aLayer : data.layers.atomLayer a = X.layer := (X.mem_atoms.mp (Finset.mem_filter.mp ha).1).1
  have bLayer : data.layers.atomLayer b = X.layer := (X.mem_atoms.mp (Finset.mem_filter.mp hb).1).1
  have aOwner : X.owner ⟨⟨a, aO⟩, aLayer⟩ = c := by
    have := X.ownerOf_eq_of_mem_piece cMem ha aLayer
    rwa [X.ownerOf_O aLayer aO] at this
  have bOwner : X.owner ⟨⟨b, bO⟩, bLayer⟩ = c := by
    have := X.ownerOf_eq_of_mem_piece cMem hb bLayer
    rwa [X.ownerOf_O bLayer bO] at this
  obtain ⟨aOther, aJoins, aLt⟩ := X.owner_joins (Finset.mem_filter.mp ha).1 aLayer aO
  obtain ⟨bOther, bJoins, bLt⟩ := X.owner_joins (Finset.mem_filter.mp hb).1 bLayer bO
  rw [aOwner] at aJoins aLt
  rw [bOwner] at bJoins bLt
  have notRoot : c ≠ X.root := by
    intro equal
    rw [equal, X.order_spec.1] at aLt
    exact Nat.not_lt_zero _ aLt
  obtain ⟨_, _, unique⟩ := exactly_one_joiner data X.wf X.layer X.forest X.component X.root
    X.rootMember cMem notRoot
  have first := unique (⟨⟨a, aO⟩, aLayer⟩, aOther) ⟨aJoins, aLt⟩
  have second := unique (⟨⟨b, bO⟩, bLayer⟩, bOther) ⟨bJoins, bLt⟩
  have := congrArg (fun pa : data.LayerOAtom X.layer × data.ExactLayerCluster X.layer => pa.1.1.1)
    (first.trans second.symm)
  exact this

/-- **Every piece is connected** inside itself at its state. -/
theorem piece_connected {S : Finset data.incidence.Atom} (fresh : X.Fresh S)
    {c : data.ExactLayerCluster X.layer} (cMem : c ∈ X.D.clusters)
    (x y : data.incidence.AtomIn (X.piece (X.order c))) :
    data.incidence.proposition1218SameOvComponentWithin (X.state S (X.order c)) (X.piece (X.order c)) x y := by
  change Relation.EqvGen (X.Step S (X.order c)) x y
  by_cases cC : ∃ y : data.LayerCAtom X.layer, data.exactLayerClusterOfCAtom X.wf X.layer y = c
  · obtain ⟨z0, z0c⟩ := cC
    let line := data.exactLayerCAtomLine X.wf X.layer z0
    have lineC : data.exactLayerClusterOfLine X.layer line = c := z0c
    have hz0 : z0.1.1 ∈ X.piece (X.order c) :=
      lineC ▸ X.mem_piece_of_line line (lineC ▸ cMem) z0.2 z0.1.2
        (data.atomOnLine_exactLayerCAtomLine X.wf X.layer z0)
    have toBase : ∀ w : data.incidence.AtomIn (X.piece (X.order c)),
        Relation.EqvGen (X.Step S (X.order c)) w ⟨z0.1.1, hz0⟩ := by
      intro w
      cases wKind : data.incidence.atomKind w.1 with
      | C => exact X.cluster_connected fresh cMem w.2 hz0 wKind z0.1.2
      | O =>
          obtain ⟨z, hz, zC, wz⟩ := X.O_connected_to_C fresh cMem ⟨z0, z0c⟩ w.2 wKind
          exact Relation.EqvGen.trans _ _ _ wz (X.cluster_connected fresh cMem hz hz0 zC z0.1.2)
    exact Relation.EqvGen.trans _ _ _ (toBase x) (Relation.EqvGen.symm _ _ (toBase y))
  · have allO : ∀ w : data.incidence.AtomIn (X.piece (X.order c)), data.incidence.atomKind w.1 = .O := by
      intro w
      have wLayer : data.layers.atomLayer w.1 = X.layer :=
        (X.mem_atoms.mp (Finset.mem_filter.mp w.2).1).1
      cases wKind : data.incidence.atomKind w.1 with
      | O => rfl
      | C =>
          exfalso
          apply cC
          refine ⟨⟨⟨w.1, wKind⟩, wLayer⟩, ?_⟩
          have := X.ownerOf_eq_of_mem_piece cMem w.2 wLayer
          rwa [X.ownerOf_C wLayer wKind] at this
    have same : x = y := Subtype.ext (X.O_unique cMem x.2 y.2 (allO x) (allO y))
    rw [same]
    exact Relation.EqvGen.refl _

end Setup

end C12ChoiceTwo

end

end Boltzmann.HardSphere.Proposition97Qualified
