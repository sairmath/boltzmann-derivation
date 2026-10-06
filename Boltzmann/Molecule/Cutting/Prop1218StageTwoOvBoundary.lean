module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoComponentIsolation
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRegionBoundary
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoBoundaryGraph

/-!
# Actual ov-boundaries and the components left by a cut

The state and the component carrier are separate. The boundary includes
every surviving atom ov-adjacent to the removed set, including intermediate
O atoms on the same intact maximal segment. Components after the cut use
the bonds surviving in the whole state, with their vertices restricted to
the displayed carrier.

The component coverage proof first finds a bond leaving a new component
inside the old connected carrier. Its segment must have been broken by
the cut, so the endpoint in the new component is an actual ov-boundary
atom. No component representative or counting certificate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- All surviving carrier atoms on intact segments meeting the cut set. -/
noncomputable def proposition1218StageTwoOvBoundary (M : RawIncidence)
    (S L B : Finset M.Atom) : Finset M.Atom := by
  classical
  exact (L \ B).filter fun q =>
    ∃ b ∈ B, M.proposition1218OvAdjacentIn S q b

/-- The actual remaining component anchored at a boundary atom. -/
noncomputable def proposition1218StageTwoBoundaryComponent (M : RawIncidence)
    (S L B : Finset M.Atom) (q : M.Atom) : Finset M.Atom :=
  M.proposition1218StageTwoLowerComponent (S \ B) (L \ B) q

/-- All actual remaining components, including isolated surviving atoms. -/
noncomputable def proposition1218StageTwoBoundaryComponents (M : RawIncidence)
    (S L B : Finset M.Atom) : Finset (Finset M.Atom) := by
  classical
  exact (L \ B).image (M.proposition1218StageTwoBoundaryComponent S L B)

/-- Literal membership in the full ov-boundary. -/
theorem p1218_mem_stageTwoOvBoundary (S L B : Finset M.Atom) (q : M.Atom) :
    q ∈ M.proposition1218StageTwoOvBoundary S L B ↔
      q ∈ L \ B ∧ ∃ b ∈ B, M.proposition1218OvAdjacentIn S q b := by
  classical
  simp [proposition1218StageTwoOvBoundary]

/-- Boundary atoms really survive inside the displayed carrier. -/
theorem p1218_stageTwoOvBoundary_subset (S L B : Finset M.Atom) :
    M.proposition1218StageTwoOvBoundary S L B ⊆ L \ B := by
  classical
  exact Finset.filter_subset _ _

/-- An anchored component remains inside the displayed surviving carrier. -/
theorem p1218_boundaryComponent_subset (S L B : Finset M.Atom) (q : M.Atom) :
    M.proposition1218StageTwoBoundaryComponent S L B q ⊆ L \ B :=
  p1218_lowerComponent_subset (S \ B) (L \ B) q

/-- A surviving atom lies in the actual component that it anchors. -/
theorem p1218_boundaryComponent_self {S L B : Finset M.Atom} {q : M.Atom}
    (hq : q ∈ L \ B) :
    q ∈ M.proposition1218StageTwoBoundaryComponent S L B q :=
  p1218_lowerComponent_self hq

/-- Actual component equality follows from actual component membership. -/
theorem p1218_boundaryComponent_eq_of_mem {S L B : Finset M.Atom}
    {q r : M.Atom}
    (hr : r ∈ M.proposition1218StageTwoBoundaryComponent S L B q) :
    M.proposition1218StageTwoBoundaryComponent S L B r =
      M.proposition1218StageTwoBoundaryComponent S L B q :=
  p1218_lowerComponent_eq_of_mem hr

/-- Every remaining component of an affected connected carrier contains a
full ov-boundary atom. This does not require the cut set to be connected. -/
theorem p1218_boundaryComponent_has_boundary
    (hpath : M.LinePathWellFormed) {S L B : Finset M.Atom}
    (connected : ∀ x y : M.AtomIn L, M.PostCutSameComponentWithin S L x y)
    (hBL : B ⊆ L) (nonempty : B.Nonempty) {r : M.Atom}
    (hr : r ∈ L \ B) :
    ∃ q ∈ M.proposition1218StageTwoOvBoundary S L B,
      r ∈ M.proposition1218StageTwoBoundaryComponent S L B q := by
  classical
  let D := M.proposition1218StageTwoBoundaryComponent S L B r
  have hDD : D ⊆ L \ B := p1218_boundaryComponent_subset S L B r
  have hrD : r ∈ D := p1218_boundaryComponent_self hr
  obtain ⟨b, hb⟩ := nonempty
  have hbD : b ∉ D := fun member => (Finset.mem_sdiff.mp (hDD member)).2 hb
  obtain ⟨q, hq, y, hy, adjacent⟩ := p1218_region_surviving_boundary connected
    ⟨r, Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hr).1, hrD⟩⟩
    ⟨b, Finset.mem_sdiff.mpr ⟨hBL hb, hbD⟩⟩
  have hqD : q ∈ D := (Finset.mem_inter.mp hq).2
  have hqLB : q ∈ L \ B := hDD hqD
  obtain ⟨e, intact, via⟩ := adjacent
  have atoms : q ∈ M.segmentAtoms e ∧ y ∈ M.segmentAtoms e := by
    rcases via with forward | backward
    · exact M.r106_mem_segmentAtoms_of_parentVia forward
    · exact (M.r106_mem_segmentAtoms_of_parentVia backward).symm
  have broken : ¬ M.SegmentIntact (S \ B) e := by
    intro after
    have hyLB : y ∈ L \ B := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp (after atoms.2)).2⟩
    have sameQR := (p1218_mem_lowerComponent_iff hr hqLB).mp hqD
    have sameYQ := M.postCutSameComponentWithin_rel
      (S := S \ B) (A := L \ B) ⟨y, hyLB⟩ ⟨q, hqLB⟩
      (M.postCutBondAdjacent_symm ⟨e, after, via⟩)
    have hyD : y ∈ D := (p1218_mem_lowerComponent_iff hr hyLB).mpr
      (M.postCutSameComponentWithin_trans sameYQ sameQR)
    exact (Finset.mem_sdiff.mp hy).2 hyD
  have touched : ∃ z ∈ B, z ∈ M.segmentAtoms e := by
    by_contra none
    apply broken
    intro z hz
    exact Finset.mem_sdiff.mpr ⟨intact hz, fun hzB => none ⟨z, hzB, hz⟩⟩
  obtain ⟨z, hzB, hzSeg⟩ := touched
  have hqz : q ≠ z := by
    intro equal
    exact (Finset.mem_sdiff.mp hqLB).2 (equal.symm ▸ hzB)
  have boundary : q ∈ M.proposition1218StageTwoOvBoundary S L B :=
    (p1218_mem_stageTwoOvBoundary S L B q).mpr
      ⟨hqLB, z, hzB, M.ovParentIn_or_of_common_segment hpath intact atoms.1 hzSeg hqz⟩
  refine ⟨q, boundary, ?_⟩
  exact (p1218_mem_lowerComponent_comm (S \ B) (L \ B) r q).mp hqD

/-- Boundary anchoring is a genuine map into the set of remaining components. -/
noncomputable def proposition1218StageTwoBoundaryMap (M : RawIncidence)
    (S L B : Finset M.Atom) :
    M.AtomIn (M.proposition1218StageTwoOvBoundary S L B) →
      {K // K ∈ M.proposition1218StageTwoBoundaryComponents S L B} := by
  classical
  intro q
  refine ⟨M.proposition1218StageTwoBoundaryComponent S L B q.1, ?_⟩
  exact Finset.mem_image.mpr
    ⟨q.1, p1218_stageTwoOvBoundary_subset S L B q.2, rfl⟩

/-- The boundary map covers all actual components of the affected carrier. -/
theorem p1218_boundaryMap_surjective
    (hpath : M.LinePathWellFormed) {S L B : Finset M.Atom}
    (connected : ∀ x y : M.AtomIn L, M.PostCutSameComponentWithin S L x y)
    (hBL : B ⊆ L) (nonempty : B.Nonempty) :
    Function.Surjective (M.proposition1218StageTwoBoundaryMap S L B) := by
  classical
  intro K
  obtain ⟨r, hr, equal⟩ := Finset.mem_image.mp K.2
  obtain ⟨q, hq, same⟩ := p1218_boundaryComponent_has_boundary hpath connected hBL nonempty hr
  refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
  exact (p1218_boundaryComponent_eq_of_mem same).symm.trans equal

/-- Component coverage gives the upper bound before any forest uniqueness
argument is used. -/
theorem p1218_boundaryComponents_card_le
    (hpath : M.LinePathWellFormed) {S L B : Finset M.Atom}
    (connected : ∀ x y : M.AtomIn L, M.PostCutSameComponentWithin S L x y)
    (hBL : B ⊆ L) (nonempty : B.Nonempty) :
    (M.proposition1218StageTwoBoundaryComponents S L B).card ≤
      (M.proposition1218StageTwoOvBoundary S L B).card := by
  classical
  have bound := Fintype.card_le_of_surjective _
    (p1218_boundaryMap_surjective hpath connected hBL nonempty)
  simpa only [Fintype.card_coe] using bound

/-- A surviving ordinary bond with its actual maximal segment label kept. -/
def proposition1218SegmentBondAdjacent (M : RawIncidence) (S : Finset M.Atom)
    (e : M.Edge) (a b : M.Atom) : Prop :=
  ∃ f : M.Edge, M.SameMaximalOvSegment e f ∧ M.SegmentIntact S f ∧
    (M.ParentVia f a b ∨ M.ParentVia f b a)

/-- The serial-chain path keeps every original bond on the displayed
maximal segment and every intermediate atom inside lower. -/
theorem p1218_boundary_segmentChain
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e f : M.Edge} (chain : Relation.ReflTransGen M.OSerialNext e f) :
    ∀ t : M.Edge, M.SameMaximalOvSegment t f →
      ∀ c a : M.Atom, M.EdgeAtAtomOnSide c .top e →
        M.EdgeAtAtomOnSide a .bottom f → M.SegmentIntact U.state f →
        ∀ ha : a ∈ U.lower, ∃ hc : c ∈ U.lower,
          Relation.EqvGen
            (fun x y : M.AtomIn U.lower =>
              M.proposition1218SegmentBondAdjacent U.state t x.1 y.1)
            ⟨c, hc⟩ ⟨a, ha⟩ := by
  induction chain with
  | refl =>
      intro t same c a hc ha intact haLower
      have hcLower := p1218_lower_of_intact_oSerialChain hpath hno
        Relation.ReflTransGen.refl c a hc ha intact haLower
      refine ⟨hcLower, Relation.EqvGen.rel _ _ ?_⟩
      exact ⟨_, same, intact, Or.inr (M.parentVia_of_edgeAtAtomOnSide hpath ha hc)⟩
  | @tail g f' _ step ih =>
      intro t label c a hc ha intact haLower
      have same := M.sameMaximalOvSegment_of_oSerialNext step
      obtain ⟨o, _, hoBottom, hoTop, _⟩ := step
      have hoLower := p1218_lower_of_intact_oSerialChain hpath hno
        Relation.ReflTransGen.refl o a hoTop ha intact haLower
      have intactPrefix : M.SegmentIntact U.state g :=
        (M.segmentIntact_congr U.state same).mpr intact
      obtain ⟨hcLower, path⟩ := ih t
        (label.trans (M.sameMaximalOvSegment_symm same)) c o hc hoBottom
        intactPrefix hoLower
      refine ⟨hcLower, Relation.EqvGen.trans _ _ _ path (Relation.EqvGen.rel _ _ ?_)⟩
      exact ⟨_, label, intact, Or.inr (M.parentVia_of_edgeAtAtomOnSide hpath ha hoTop)⟩

/-- The labelled serial path with both lower endpoint memberships fixed. -/
theorem p1218_boundary_segmentChain_path
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e f t : M.Edge} {c a : M.AtomIn U.lower}
    (chain : Relation.ReflTransGen M.OSerialNext e f)
    (label : M.SameMaximalOvSegment t f)
    (hc : M.EdgeAtAtomOnSide c.1 .top e)
    (ha : M.EdgeAtAtomOnSide a.1 .bottom f)
    (intact : M.SegmentIntact U.state f) :
    Relation.EqvGen
      (fun x y : M.AtomIn U.lower =>
        M.proposition1218SegmentBondAdjacent U.state t x.1 y.1) c a := by
  obtain ⟨_, path⟩ := p1218_boundary_segmentChain hpath hno chain t label c.1 a.1
    hc ha intact a.2
  exact path

/-- Any two lower atoms on one intact maximal segment are connected by
ordinary surviving bonds of that very segment inside lower. The segment
may additionally contain upper atoms. -/
theorem p1218_boundary_lower_segment_connected
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {e : M.Edge} (intact : M.SegmentIntact U.state e)
    {x y : M.AtomIn U.lower} (hx : x.1 ∈ M.segmentAtoms e)
    (hy : y.1 ∈ M.segmentAtoms e) :
    Relation.EqvGen
      (fun u v : M.AtomIn U.lower =>
        M.proposition1218SegmentBondAdjacent U.state e u.1 v.1) x y := by
  classical
  by_cases equal : x = y
  · subst y
    exact Relation.EqvGen.refl _
  have hxy : x.1 ≠ y.1 := fun h => equal (Subtype.ext h)
  obtain ⟨px, hpxAtom, hpxSame⟩ := (M.mem_segmentAtoms e x.1).mp hx
  obtain ⟨py, hpyAtom, hpySame⟩ := (M.mem_segmentAtoms e y.1).mp hy
  have portPath : ∀ (u v : M.AtomIn U.lower) (pu pv : M.Port),
      M.portAtom pu = u.1 → M.portAtom pv = v.1 → u.1 ≠ v.1 →
      M.SameMaximalOvSegment e (M.portEdge pu) →
      M.SameMaximalOvSegment e (M.portEdge pv) →
      Relation.ReflTransGen M.OSerialNext (M.portEdge pu) (M.portEdge pv) →
      Relation.EqvGen
        (fun a b : M.AtomIn U.lower =>
          M.proposition1218SegmentBondAdjacent U.state e a.1 b.1) u v := by
    intro u v pu pv huAtom hvAtom huv huSame hvSame chain
    have huInc : M.EdgeAtAtomOnSide u.1 (M.portSide pu) (M.portEdge pu) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pu, huAtom, rfl, rfl⟩
    have hvInc : M.EdgeAtAtomOnSide v.1 (M.portSide pv) (M.portEdge pv) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨pv, hvAtom, rfl, rfl⟩
    have huIntact := (M.segmentIntact_congr U.state huSame).mp intact
    have hvIntact := (M.segmentIntact_congr U.state hvSame).mp intact
    cases hvSide : M.portSide pv with
    | bottom =>
        cases huSide : M.portSide pu with
        | top =>
            exact p1218_boundary_segmentChain_path hpath hno chain hvSame
              (huSide ▸ huInc) (hvSide ▸ hvInc) hvIntact
        | bottom =>
            have ne : M.portEdge pu ≠ M.portEdge pv := by
              intro sameEdge
              apply huv
              exact hpath.eq_atom_of_edgeAtAtomOnSide (huSide ▸ huInc)
                (sameEdge.symm ▸ (hvSide ▸ hvInc))
            obtain ⟨w, hw, rest⟩ := M.exists_top_edge_of_reflTransGen hpath chain ne
              (huSide ▸ huInc)
            exact p1218_boundary_segmentChain_path hpath hno rest hvSame
              hw (hvSide ▸ hvInc) hvIntact
    | top =>
        by_cases sameEdge : M.portEdge pu = M.portEdge pv
        · cases huSide : M.portSide pu with
          | top =>
              exact False.elim (huv (hpath.eq_atom_of_edgeAtAtomOnSide
                (huSide ▸ huInc) (sameEdge.symm ▸ (hvSide ▸ hvInc))))
          | bottom =>
              have path := p1218_boundary_segmentChain_path hpath hno (c := v) (a := u)
                (Relation.ReflTransGen.refl (a := M.portEdge pu)) huSame
                (sameEdge.symm ▸ (hvSide ▸ hvInc)) (huSide ▸ huInc) huIntact
              exact Relation.EqvGen.symm _ _ path
        · obtain ⟨z, hz, rest, step⟩ := M.exists_bottom_edge_of_reflTransGen
            hpath chain sameEdge (hvSide ▸ hvInc)
          have hzSame : M.SameMaximalOvSegment e z := huSame.trans
            (Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) _ _ rest)
          have hzIntact := (M.segmentIntact_congr U.state hzSame).mp intact
          cases huSide : M.portSide pu with
          | top =>
              exact p1218_boundary_segmentChain_path hpath hno rest hzSame
                (huSide ▸ huInc) hz hzIntact
          | bottom =>
              have ne : M.portEdge pu ≠ z := by
                intro sameZ
                obtain ⟨o, _, hoBottom, hoTop, _⟩ := step
                have hou : o = u.1 := hpath.eq_atom_of_edgeAtAtomOnSide hoBottom
                  (sameZ ▸ (huSide ▸ huInc))
                have hov : o = v.1 := hpath.eq_atom_of_edgeAtAtomOnSide hoTop
                  (hvSide ▸ hvInc)
                exact huv (hou.symm.trans hov)
              obtain ⟨w, hw, tail⟩ := M.exists_top_edge_of_reflTransGen hpath rest ne
                (huSide ▸ huInc)
              exact p1218_boundary_segmentChain_path hpath hno tail hzSame
                hw hz hzIntact
  have same : M.SameMaximalOvSegment (M.portEdge px) (M.portEdge py) :=
    (M.sameMaximalOvSegment_symm hpxSame).trans hpySame
  rcases M.reflTransGen_oSerialNext_total hpath same with forward | backward
  · exact portPath x y px py hpxAtom hpyAtom hxy hpxSame hpySame forward
  · exact Relation.EqvGen.symm _ _
      (portPath y x py px hpyAtom hpxAtom hxy.symm hpySame hpxSame backward)

/-- Canonical labels retain precisely maximal-segment identity. -/
theorem p1218_boundary_segmentOf_eq (e f : M.Edge) :
    M.maximalOvSegmentOf e = M.maximalOvSegmentOf f ↔
      M.SameMaximalOvSegment e f := by
  constructor
  · intro equal
    exact (M.maximalOvSegmentEdges_eq_iff e f).mp (congrArg Subtype.val equal)
  · intro same
    exact Subtype.ext ((M.maximalOvSegmentEdges_eq_iff e f).mpr same)

/-- The lower support of one intact maximal segment. -/
def proposition1218BoundarySegmentSupport (M : RawIncidence)
    (U : M.proposition1217UD) (segment : M.MaximalOvSegment) :
    Set (M.AtomIn U.lower) :=
  {a | ∃ e : M.Edge, M.maximalOvSegmentOf e = segment ∧
    M.SegmentIntact U.state e ∧ a.1 ∈ M.segmentAtoms e}

/-- The ordinary lower bonds belonging to one intact maximal segment. -/
def proposition1218BoundarySegmentGraph (M : RawIncidence)
    (U : M.proposition1217UD) (segment : M.MaximalOvSegment) :
    SimpleGraph (M.AtomIn U.lower) :=
  SimpleGraph.fromRel fun a b => ∃ e : M.Edge,
    M.maximalOvSegmentOf e = segment ∧ M.SegmentIntact U.state e ∧
      M.ParentVia e a.1 b.1

/-- Adjacency retains both the original bond and its maximal-segment label. -/
theorem p1218_boundary_segmentGraph_adj (U : M.proposition1217UD)
    (segment : M.MaximalOvSegment) (a b : M.AtomIn U.lower) :
    (M.proposition1218BoundarySegmentGraph U segment).Adj a b ↔
      a ≠ b ∧ ∃ e : M.Edge, M.maximalOvSegmentOf e = segment ∧
        M.SegmentIntact U.state e ∧ (M.ParentVia e a.1 b.1 ∨ M.ParentVia e b.1 a.1) := by
  constructor
  · rintro ⟨ne, ⟨e, label, intact, via⟩ | ⟨e, label, intact, via⟩⟩
    · exact ⟨ne, e, label, intact, Or.inl via⟩
    · exact ⟨ne, e, label, intact, Or.inr via⟩
  · rintro ⟨ne, e, label, intact, via | via⟩
    · exact ⟨ne, Or.inl ⟨e, label, intact, via⟩⟩
    · exact ⟨ne, Or.inr ⟨e, label, intact, via⟩⟩

/-- Every labelled surviving lower bond is a bond of the original lower
graph, whose forest hypothesis retains the original edge identities. -/
theorem p1218_boundary_segmentGraph_le (U : M.proposition1217UD)
    (segment : M.MaximalOvSegment) :
    M.proposition1218BoundarySegmentGraph U segment ≤ M.bondSimpleGraph U.lower := by
  intro a b adjacent
  obtain ⟨ne, e, _, _, via⟩ := (p1218_boundary_segmentGraph_adj U segment a b).mp adjacent
  refine (M.bondSimpleGraph_adj U.lower a b).mpr ⟨ne, ?_⟩
  exact via.elim (fun h => Or.inl ⟨e, h⟩) (fun h => Or.inr ⟨e, h⟩)

/-- Distinct maximal-segment labels have disjoint simple edge sets. The
source no-two-segments condition is applied only to two distinct endpoints. -/
theorem p1218_boundary_segmentGraph_disjoint (hnoTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD) {i j : M.MaximalOvSegment} (ne : i ≠ j) :
    Disjoint (M.proposition1218BoundarySegmentGraph U i).edgeSet
      (M.proposition1218BoundarySegmentGraph U j).edgeSet := by
  rw [Set.disjoint_left]
  intro edge hi hj
  obtain ⟨a, b⟩ := edge
  obtain ⟨hab, e, he, _, ve⟩ := (p1218_boundary_segmentGraph_adj U i a b).mp hi
  obtain ⟨_, f, hf, _, vf⟩ := (p1218_boundary_segmentGraph_adj U j a b).mp hj
  have atoms {g : M.Edge} (via : M.ParentVia g a.1 b.1 ∨ M.ParentVia g b.1 a.1) :
      a.1 ∈ M.segmentAtoms g ∧ b.1 ∈ M.segmentAtoms g := by
    rcases via with forward | backward
    · exact M.r106_mem_segmentAtoms_of_parentVia forward
    · exact (M.r106_mem_segmentAtoms_of_parentVia backward).symm
  have same := hnoTwo a.1 b.1 (fun equal => hab (Subtype.ext equal)) e f
    (atoms ve).1 (atoms ve).2 (atoms vf).1 (atoms vf).2
  exact ne ((he.symm.trans ((p1218_boundary_segmentOf_eq e f).mpr same)).trans hf)

/-- Segment support is connected by its own lower bonds. This is the
labelled serial path, not an ambient reachability substitution. -/
theorem p1218_boundary_segmentGraph_connected
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (segment : M.MaximalOvSegment) {x y : M.AtomIn U.lower}
    (hx : x ∈ M.proposition1218BoundarySegmentSupport U segment)
    (hy : y ∈ M.proposition1218BoundarySegmentSupport U segment) :
    (M.proposition1218BoundarySegmentGraph U segment).Reachable x y := by
  obtain ⟨e, he, intact, hxSeg⟩ := hx
  obtain ⟨f, hf, _, hySeg⟩ := hy
  have same := (p1218_boundary_segmentOf_eq e f).mp (he.trans hf.symm)
  have hyE : y.1 ∈ M.segmentAtoms e := (M.segmentAtoms_congr same).symm ▸ hySeg
  have path := p1218_boundary_lower_segment_connected hpath hno intact hxSeg hyE
  clear hxSeg hySeg hyE
  induction path with
  | rel u v adjacent =>
      by_cases equal : u = v
      · subst v
        exact SimpleGraph.Reachable.refl _
      · obtain ⟨g, sameG, intactG, via⟩ := adjacent
        exact SimpleGraph.Adj.reachable
          ((p1218_boundary_segmentGraph_adj U segment u v).mpr
            ⟨equal, g, ((p1218_boundary_segmentOf_eq e g).mpr sameG).symm.trans he,
              intactG, via⟩)
  | refl u => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The actual atom--maximal-segment incidence graph inside lower. -/
def proposition1218BoundaryIncidenceGraph (M : RawIncidence)
    (U : M.proposition1217UD) : SimpleGraph (M.AtomIn U.lower ⊕ M.MaximalOvSegment) :=
  Boltzmann.Combinatorics.proposition1218IncidenceGraph
    (M.proposition1218BoundarySegmentSupport U)

/-- The source lower forest and the actual serial paths produce the
incidence forest. No whole maximal-segment containment in lower is assumed. -/
theorem p1218_boundary_incidenceGraph_isAcyclic
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b) :
    (M.proposition1218BoundaryIncidenceGraph U).IsAcyclic :=
  Boltzmann.Combinatorics.p1218_incidenceGraph_isAcyclic
    (M.bondSimpleGraph U.lower) (M.proposition1218BoundarySegmentGraph U)
    (M.proposition1218BoundarySegmentSupport U)
    (p1218_bondSimpleGraph_isAcyclic_of_isForestIn M hbond U.lower forest)
    (p1218_boundary_segmentGraph_le U)
    (fun _ _ ne => p1218_boundary_segmentGraph_disjoint hnoTwo U ne)
    (fun segment {_} {_} hx hy => p1218_boundary_segmentGraph_connected hpath hno segment hx hy)

/-- An ov-adjacency supplies its actual intact maximal-segment witness. -/
theorem p1218_boundary_ovAdjacent_segment {S : Finset M.Atom} {x y : M.Atom}
    (adjacent : M.proposition1218OvAdjacentIn S x y) :
    ∃ e : M.Edge, M.SegmentIntact S e ∧
      x ∈ M.segmentAtoms e ∧ y ∈ M.segmentAtoms e := by
  rcases adjacent with forward | backward
  · obtain ⟨p, atom, _, intact, _, sees⟩ := forward
    exact ⟨M.portEdge p, intact, atom ▸ M.portAtom_mem_segmentAtoms p,
      M.mem_segmentAtoms_of_seesAtom sees⟩
  · obtain ⟨p, atom, _, intact, _, sees⟩ := backward
    exact ⟨M.portEdge p, intact, M.mem_segmentAtoms_of_seesAtom sees,
      atom ▸ M.portAtom_mem_segmentAtoms p⟩

/-- In the incidence graph a cut removes its atoms and every segment node
that meets them. This precisely records breaking the whole maximal segment. -/
def proposition1218BoundaryCutNodes (M : RawIncidence)
    (U : M.proposition1217UD) (B : Finset M.Atom) :
    Set (M.AtomIn U.lower ⊕ M.MaximalOvSegment) :=
  fun vertex => match vertex with
    | .inl a => a.1 ∈ B
    | .inr segment => ∃ a : M.AtomIn U.lower, a.1 ∈ B ∧
        a ∈ M.proposition1218BoundarySegmentSupport U segment

/-- Restricted ov-connectivity of the removed atoms makes the actual
removed atom-and-segment nodes connected in the incidence graph. -/
theorem p1218_boundary_cutNodes_connected {U : M.proposition1217UD}
    {B : Finset M.Atom} (hB : B ⊆ U.lower)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y) :
    ((M.proposition1218BoundaryIncidenceGraph U).induce
      (M.proposition1218BoundaryCutNodes U B)).Preconnected := by
  let G := M.proposition1218BoundaryIncidenceGraph U
  let cut := M.proposition1218BoundaryCutNodes U B
  let atom (a : M.AtomIn B) : cut :=
    ⟨Sum.inl ⟨a.1, hB a.2⟩, a.2⟩
  have atomReach (a b : M.AtomIn B) : (G.induce cut).Reachable (atom a) (atom b) := by
    have path := connected a b
    induction path with
    | rel u v adjacent =>
        obtain ⟨e, intact, hu, hv⟩ := p1218_boundary_ovAdjacent_segment adjacent
        have su : (⟨u.1, hB u.2⟩ : M.AtomIn U.lower) ∈
            M.proposition1218BoundarySegmentSupport U (M.maximalOvSegmentOf e) :=
          ⟨e, rfl, intact, hu⟩
        have sv : (⟨v.1, hB v.2⟩ : M.AtomIn U.lower) ∈
            M.proposition1218BoundarySegmentSupport U (M.maximalOvSegmentOf e) :=
          ⟨e, rfl, intact, hv⟩
        let label : cut := ⟨Sum.inr (M.maximalOvSegmentOf e), ⟨_, u.2, su⟩⟩
        have left : (G.induce cut).Adj (atom u) label := su
        have right : (G.induce cut).Adj label (atom v) := sv
        exact left.reachable.trans right.reachable
    | refl u => exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have toAtom (vertex : cut) : ∃ a : M.AtomIn B,
      (G.induce cut).Reachable vertex (atom a) := by
    obtain ⟨vertex, member⟩ := vertex
    cases vertex with
    | inl a => exact ⟨⟨a.1, member⟩, SimpleGraph.Reachable.refl _⟩
    | inr segment =>
        obtain ⟨a, ha, support⟩ := member
        exact ⟨⟨a.1, ha⟩, SimpleGraph.Adj.reachable support⟩
  intro x y
  obtain ⟨a, xa⟩ := toAtom x
  obtain ⟨b, yb⟩ := toAtom y
  exact xa.trans ((atomReach a b).trans yb.symm)

/-- Surviving ordinary paths lift to incidence paths avoiding every atom
and segment node removed by this cut. -/
theorem p1218_boundary_remaining_reachable {U : M.proposition1217UD}
    {B : Finset M.Atom} {x y : M.AtomIn (U.lower \ B)}
    (path : M.PostCutSameComponentWithin (U.state \ B) (U.lower \ B) x y) :
    ((M.proposition1218BoundaryIncidenceGraph U).induce
      (M.proposition1218BoundaryCutNodes U B)ᶜ).Reachable
        ⟨Sum.inl ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, (Finset.mem_sdiff.mp x.2).2⟩
        ⟨Sum.inl ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, (Finset.mem_sdiff.mp y.2).2⟩ := by
  let G := M.proposition1218BoundaryIncidenceGraph U
  let cut := M.proposition1218BoundaryCutNodes U B
  let atom (a : M.AtomIn (U.lower \ B)) :
      {vertex : M.AtomIn U.lower ⊕ M.MaximalOvSegment // vertex ∉ cut} :=
    ⟨Sum.inl ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩, (Finset.mem_sdiff.mp a.2).2⟩
  change (G.induce cutᶜ).Reachable (atom x) (atom y)
  induction path with
  | rel u v adjacent =>
      obtain ⟨e, intact, via⟩ := adjacent
      have original : M.SegmentIntact U.state e := intact.mono Finset.sdiff_subset
      have atoms : u.1 ∈ M.segmentAtoms e ∧ v.1 ∈ M.segmentAtoms e := by
        rcases via with forward | backward
        · exact M.r106_mem_segmentAtoms_of_parentVia forward
        · exact (M.r106_mem_segmentAtoms_of_parentVia backward).symm
      have outside : Sum.inr (M.maximalOvSegmentOf e) ∉ cut := by
        rintro ⟨b, hb, f, label, _, hbf⟩
        have same := (p1218_boundary_segmentOf_eq f e).mp label
        have hbe : b.1 ∈ M.segmentAtoms e := M.segmentAtoms_congr same ▸ hbf
        exact (Finset.mem_sdiff.mp (intact hbe)).2 hb
      let segment : {vertex : M.AtomIn U.lower ⊕ M.MaximalOvSegment // vertex ∉ cut} :=
        ⟨Sum.inr (M.maximalOvSegmentOf e), outside⟩
      have left : (G.induce cutᶜ).Adj (atom u) segment :=
        ⟨e, rfl, original, atoms.1⟩
      have right : (G.induce cutᶜ).Adj segment (atom v) :=
        ⟨e, rfl, original, atoms.2⟩
      exact left.reachable.trans right.reachable
  | refl u => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every full ov-boundary atom has a genuine incidence edge into the
removed connected set of atom and segment nodes. -/
theorem p1218_boundary_incident_cut {U : M.proposition1217UD}
    {B : Finset M.Atom} (hB : B ⊆ U.lower) {q : M.AtomIn U.lower}
    (hq : q.1 ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B) :
    ∃ segment : M.MaximalOvSegment,
      Sum.inr segment ∈ M.proposition1218BoundaryCutNodes U B ∧
      (M.proposition1218BoundaryIncidenceGraph U).Adj (Sum.inl q) (Sum.inr segment) := by
  obtain ⟨_, b, hb, adjacent⟩ :=
    (p1218_mem_stageTwoOvBoundary U.state U.lower B q.1).mp hq
  obtain ⟨e, intact, hqSeg, hbSeg⟩ := p1218_boundary_ovAdjacent_segment adjacent
  refine ⟨M.maximalOvSegmentOf e, ?_, e, rfl, intact, hqSeg⟩
  exact ⟨⟨b, hB hb⟩, hb, e, rfl, intact, hbSeg⟩

/-- An exterior lower atom meets at most one maximal segment affected by
an ov-connected cut. The segment equality is proved in the actual forest. -/
theorem p1218_boundary_affected_segment_unique
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {B : Finset M.Atom} (hB : B ⊆ U.lower) (_nonempty : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    {q : M.Atom} (hq : q ∈ U.lower \ B) {e f : M.Edge}
    (he : M.SegmentIntact U.state e) (hf : M.SegmentIntact U.state f)
    (hqe : q ∈ M.segmentAtoms e) (hqf : q ∈ M.segmentAtoms f)
    (hBe : ∃ b ∈ B, b ∈ M.segmentAtoms e)
    (hBf : ∃ b ∈ B, b ∈ M.segmentAtoms f) :
    M.SameMaximalOvSegment e f := by
  let G := M.proposition1218BoundaryIncidenceGraph U
  let cut := M.proposition1218BoundaryCutNodes U B
  let atom : M.AtomIn U.lower := ⟨q, (Finset.mem_sdiff.mp hq).1⟩
  have outside : Sum.inl atom ∉ cut := (Finset.mem_sdiff.mp hq).2
  obtain ⟨b, hb, hbSeg⟩ := hBe
  obtain ⟨c, hc, hcSeg⟩ := hBf
  have insideE : Sum.inr (M.maximalOvSegmentOf e) ∈ cut :=
    ⟨⟨b, hB hb⟩, hb, e, rfl, he, hbSeg⟩
  have insideF : Sum.inr (M.maximalOvSegmentOf f) ∈ cut :=
    ⟨⟨c, hB hc⟩, hc, f, rfl, hf, hcSeg⟩
  have adjacentE : G.Adj (Sum.inl atom) (Sum.inr (M.maximalOvSegmentOf e)) :=
    ⟨e, rfl, he, hqe⟩
  have adjacentF : G.Adj (Sum.inl atom) (Sum.inr (M.maximalOvSegmentOf f)) :=
    ⟨f, rfl, hf, hqf⟩
  have equal := Boltzmann.Combinatorics.p1218_forest_crossing_unique G
    (p1218_boundary_incidenceGraph_isAcyclic hpath hnoTwo hbond forest hno) cut
    outside outside insideE insideF (SimpleGraph.Reachable.refl _)
    (p1218_boundary_cutNodes_connected hB connected _ _) adjacentE adjacentF
  exact (p1218_boundary_segmentOf_eq e f).mp (Sum.inr.inj equal.2)

/-- Two boundary atoms in the same actual remaining lower component are
equal. No component uniqueness certificate is supplied by the caller. -/
theorem p1218_boundaryComponent_eq_imp_eq
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {B : Finset M.Atom} (hB : B ⊆ U.lower) (_nonempty : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y)
    {q r : M.Atom}
    (hq : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B)
    (hr : r ∈ M.proposition1218StageTwoOvBoundary U.state U.lower B)
    (equal : M.proposition1218StageTwoBoundaryComponent U.state U.lower B q =
      M.proposition1218StageTwoBoundaryComponent U.state U.lower B r) : q = r := by
  have hqLB := p1218_stageTwoOvBoundary_subset U.state U.lower B hq
  have hrLB := p1218_stageTwoOvBoundary_subset U.state U.lower B hr
  let qLower : M.AtomIn U.lower := ⟨q, (Finset.mem_sdiff.mp hqLB).1⟩
  let rLower : M.AtomIn U.lower := ⟨r, (Finset.mem_sdiff.mp hrLB).1⟩
  obtain ⟨i, hi, hqi⟩ := p1218_boundary_incident_cut hB (q := qLower) hq
  obtain ⟨j, hj, hrj⟩ := p1218_boundary_incident_cut hB (q := rLower) hr
  have hqKr : q ∈ M.proposition1218StageTwoBoundaryComponent U.state U.lower B r :=
    equal ▸ p1218_boundaryComponent_self hqLB
  have path := (p1218_mem_lowerComponent_iff hrLB hqLB).mp hqKr
  have crossing := Boltzmann.Combinatorics.p1218_forest_crossing_unique
    (M.proposition1218BoundaryIncidenceGraph U)
    (p1218_boundary_incidenceGraph_isAcyclic hpath hnoTwo hbond forest hno)
    (M.proposition1218BoundaryCutNodes U B)
    (Finset.mem_sdiff.mp hqLB).2 (Finset.mem_sdiff.mp hrLB).2 hi hj
    (p1218_boundary_remaining_reachable path)
    (p1218_boundary_cutNodes_connected hB connected _ _) hqi hrj
  exact congrArg Subtype.val (Sum.inl.inj crossing.1)

/-- Enlarging only the boundary carrier preserves every boundary witness. -/
theorem p1218_ovBoundary_mono_carrier {S L K B : Finset M.Atom} (subset : L ⊆ K) :
    M.proposition1218StageTwoOvBoundary S L B ⊆
      M.proposition1218StageTwoOvBoundary S K B := by
  intro q hq
  obtain ⟨member, touch⟩ := (p1218_mem_stageTwoOvBoundary S L B q).mp hq
  exact (p1218_mem_stageTwoOvBoundary S K B q).mpr
    ⟨Finset.mem_sdiff.mpr ⟨subset (Finset.mem_sdiff.mp member).1,
      (Finset.mem_sdiff.mp member).2⟩, touch⟩

/-- Cutting inside one actual old component has no full ov-boundary in
the other lower components. -/
theorem p1218_ovBoundary_eq_componentBoundary
    (hpath : M.LinePathWellFormed) {U : M.proposition1217UD}
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a : M.Atom} {B : Finset M.Atom}
    (hB : B ⊆ M.proposition1218StageTwoLowerComponent U.state U.lower a) :
    M.proposition1218StageTwoOvBoundary U.state U.lower B =
      M.proposition1218StageTwoOvBoundary U.state
        (M.proposition1218StageTwoLowerComponent U.state U.lower a) B := by
  apply Finset.Subset.antisymm
  · intro q hq
    obtain ⟨hqLB, b, hb, adjacent⟩ :=
      (p1218_mem_stageTwoOvBoundary U.state U.lower B q).mp hq
    have hqC := p1218_component_ovNeighbour hpath hno (fun _ h => h) (hB hb)
      (Finset.mem_sdiff.mp hqLB).1 adjacent.symm
    exact (p1218_mem_stageTwoOvBoundary _ _ _ _).mpr
      ⟨Finset.mem_sdiff.mpr ⟨hqC, (Finset.mem_sdiff.mp hqLB).2⟩, b, hb, adjacent⟩
  · exact p1218_ovBoundary_mono_carrier (p1218_lowerComponent_subset _ _ _)

/-- The full boundary map is injective even if lower has other old
components that are not affected by the displayed cut. -/
theorem p1218_boundaryMap_injective
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {B : Finset M.Atom} (hB : B ⊆ U.lower) (nonempty : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y) :
    Function.Injective
      (M.proposition1218StageTwoBoundaryMap U.state U.lower B) := by
  intro q r equal
  apply Subtype.ext
  exact p1218_boundaryComponent_eq_imp_eq hpath hnoTwo hbond forest hno hB nonempty
    connected q.2 r.2 (congrArg Subtype.val equal)

/-- On the one old actual component hit by the cut, full boundary atoms
are in bijection with all actual remaining components. Both directions
come from the displayed source forest, cut set, and surviving bonds. -/
theorem p1218_componentBoundaryMap_bijective
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a : M.Atom} (ha : a ∈ U.lower) {B : Finset M.Atom}
    (hB : B ⊆ M.proposition1218StageTwoLowerComponent U.state U.lower a)
    (nonempty : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y) :
    Function.Bijective (M.proposition1218StageTwoBoundaryMap U.state
      (M.proposition1218StageTwoLowerComponent U.state U.lower a) B) := by
  classical
  let C := M.proposition1218StageTwoLowerComponent U.state U.lower a
  have hCL : C ⊆ U.lower := p1218_lowerComponent_subset _ _ _
  have hBL : B ⊆ U.lower := fun _ member => hCL (hB member)
  constructor
  · intro q r equal
    have hqC := p1218_stageTwoOvBoundary_subset U.state C B q.2
    have hrC := p1218_stageTwoOvBoundary_subset U.state C B r.2
    have smallEqual : M.proposition1218StageTwoBoundaryComponent U.state C B q.1 =
        M.proposition1218StageTwoBoundaryComponent U.state C B r.1 :=
      congrArg Subtype.val equal
    have smallMember : q.1 ∈ M.proposition1218StageTwoBoundaryComponent U.state C B r.1 :=
      smallEqual ▸ p1218_boundaryComponent_self hqC
    have carrier : C \ B ⊆ U.lower \ B := by
      intro x hx
      exact Finset.mem_sdiff.mpr
        ⟨hCL (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
    have largeMember : q.1 ∈
        M.proposition1218StageTwoBoundaryComponent U.state U.lower B r.1 :=
      p1218_lowerComponent_mono (fun _ h => h) carrier r.1 smallMember
    apply Subtype.ext
    exact p1218_boundaryComponent_eq_imp_eq hpath hnoTwo hbond forest hno hBL nonempty
      connected (p1218_ovBoundary_mono_carrier hCL q.2)
      (p1218_ovBoundary_mono_carrier hCL r.2)
      (p1218_boundaryComponent_eq_of_mem largeMember)
  · exact p1218_boundaryMap_surjective hpath (p1218_lowerComponent_preconnected ha) hB nonempty

/-- Lemma 13.4's affected-component count: each actual remaining component
of the old component contributes exactly one full ov-boundary atom. -/
theorem p1218_componentBoundary_card
    (hpath : M.LinePathWellFormed) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ x ∈ U.lower, ∀ y ∈ U.upper, ¬ M.Parent x y)
    {a : M.Atom} (ha : a ∈ U.lower) {B : Finset M.Atom}
    (hB : B ⊆ M.proposition1218StageTwoLowerComponent U.state U.lower a)
    (nonempty : B.Nonempty)
    (connected : ∀ x y : M.AtomIn B,
      M.proposition1218SameOvComponentWithin U.state B x y) :
    (M.proposition1218StageTwoBoundaryComponents U.state
      (M.proposition1218StageTwoLowerComponent U.state U.lower a) B).card =
      (M.proposition1218StageTwoOvBoundary U.state
        (M.proposition1218StageTwoLowerComponent U.state U.lower a) B).card := by
  classical
  have equal := Fintype.card_congr (Equiv.ofBijective _
    (p1218_componentBoundaryMap_bijective hpath hnoTwo hbond forest hno ha hB nonempty connected))
  simpa only [Fintype.card_coe] using equal.symm

end Boltzmann.Molecule.RawIncidence
