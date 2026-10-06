module

public import Boltzmann.Molecule.Cutting.FourCount

/-!
# A maximal ov-segment has one more atom than it has bonds

Identity (12.1) in the proof of Proposition 12.2(3) of arXiv:2408.07818v3
(printed page 128) rests on the count

> "`#bo/fr = (total deg of all atoms) − #bond`"

and on the increments of `σ := #bo/fr − 3|M|` under the cutting operations.
Turning those increments into a statement about the port representation needs
the shape of a single maximal ov-segment: it is a path, so it carries exactly
one bond fewer than it carries atoms.

This module proves that, from the comparability of two edges of one maximal
ov-segment and the asymmetry of the bottom-to-top edge order.  The unique atom
of a segment with no segment bond below it plays the role of the lowest atom
`n−` of Definition 8.3(2).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The two ports of a bond -/

theorem card_portsOfEdgeOnSide_of_bond (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} (he : M.edgeForm e = .bond)
    (side : Side) : (M.portsOfEdgeOnSide e side).card = 1 := by
  cases side with
  | bottom => exact hpath.bondOrientation.bottomPort_card e he
  | top => exact hpath.bondOrientation.topPort_card e he

/-- The unique port of a bond on a given local side. -/
noncomputable def bondPortOnSide (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} (he : M.edgeForm e = .bond)
    (side : Side) : M.Port :=
  ((Finset.card_pos (s := M.portsOfEdgeOnSide e side)).mp (by
    rw [M.card_portsOfEdgeOnSide_of_bond hpath he side]; omega)).choose

theorem bondPortOnSide_mem (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {e : M.Edge} (he : M.edgeForm e = .bond) (side : Side) :
    M.bondPortOnSide hpath he side ∈ M.portsOfEdgeOnSide e side :=
  ((Finset.card_pos (s := M.portsOfEdgeOnSide e side)).mp (by
    rw [M.card_portsOfEdgeOnSide_of_bond hpath he side]; omega)).choose_spec

theorem bondPortOnSide_spec (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {e : M.Edge} (he : M.edgeForm e = .bond) (side : Side) :
    M.portEdge (M.bondPortOnSide hpath he side) = e ∧
      M.portSide (M.bondPortOnSide hpath he side) = side :=
  (M.mem_portsOfEdgeOnSide e side _).mp (M.bondPortOnSide_mem hpath he side)

/-- Every port of a bond on a given side is the distinguished one. -/
theorem eq_bondPortOnSide (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {e : M.Edge} (he : M.edgeForm e = .bond) {side : Side} {p : M.Port}
    (hp : M.portEdge p = e) (hs : M.portSide p = side) :
    p = M.bondPortOnSide hpath he side := by
  classical
  refine Finset.card_le_one.mp
    (le_of_eq (M.card_portsOfEdgeOnSide_of_bond hpath he side)) p ?_ _
    (M.bondPortOnSide_mem hpath he side)
  exact (M.mem_portsOfEdgeOnSide e side p).mpr ⟨hp, hs⟩

/-- The atom that a bond hangs below: its bottom-side port sits there. -/
noncomputable def atomAboveBond (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {e : M.Edge} (he : M.edgeForm e = .bond) : M.Atom :=
  M.portAtom (M.bondPortOnSide hpath he .bottom)

/-! ## The bottom-most edge of a maximal ov-segment -/

/-- An edge with no serial predecessor. -/
def HasNoOSerialPredecessor (M : RawIncidence) (f : M.Edge) : Prop :=
  ¬ ∃ g : M.Edge, M.OSerialNext g f

/-- Every maximal ov-segment carries an edge with no serial predecessor. -/
theorem exists_hasNoOSerialPredecessor (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (e : M.Edge) :
    ∃ f : M.Edge, M.SameMaximalOvSegment e f ∧
      M.HasNoOSerialPredecessor f := by
  classical
  obtain ⟨f, hf, hmin⟩ :=
    exists_minimal_of_transitive_irrefl (α := M.Edge)
      (Relation.TransGen M.OSerialNext)
      (fun _ _ _ h₁ h₂ => Relation.TransGen.trans h₁ h₂)
      (fun a hcycle => hpath.edgePrecedes_irrefl a
        (Relation.TransGen.mono
          (fun _ _ hstep => ⟨hstep.choose, hstep.choose_spec.2⟩) _ _ hcycle))
      (M.maximalOvSegmentEdges e)
      ⟨e, (M.mem_maximalOvSegmentEdges e e).mpr (M.sameMaximalOvSegment_refl e)⟩
  refine ⟨f, (M.mem_maximalOvSegmentEdges e f).mp hf, ?_⟩
  rintro ⟨g, hg⟩
  refine hmin g ?_ (Relation.TransGen.single hg)
  rw [M.mem_maximalOvSegmentEdges]
  exact ((M.mem_maximalOvSegmentEdges e f).mp hf).trans
    (M.sameMaximalOvSegment_symm (M.sameMaximalOvSegment_of_oSerialNext hg))

/-- Two edges of one maximal ov-segment with no serial predecessor coincide. -/
theorem eq_of_hasNoOSerialPredecessor (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {f g : M.Edge}
    (hsame : M.SameMaximalOvSegment f g) (hf : M.HasNoOSerialPredecessor f)
    (hg : M.HasNoOSerialPredecessor g) : f = g := by
  rcases M.reflTransGen_oSerialNext_total hpath hsame with hforward | hbackward
  · rcases Relation.ReflTransGen.cases_tail hforward with hEq | ⟨x, _, hstep⟩
    · exact hEq.symm
    · exact absurd ⟨x, hstep⟩ hg
  · rcases Relation.ReflTransGen.cases_tail hbackward with hEq | ⟨x, _, hstep⟩
    · exact hEq
    · exact absurd ⟨x, hstep⟩ hf


/-! ## Two ports of one edge on one side coincide -/

/-- An edge carries at most one port on each local side. -/
theorem port_eq_of_same_edge_side (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {p q : M.Port}
    (he : M.portEdge p = M.portEdge q) (hs : M.portSide p = M.portSide q) :
    p = q := by
  classical
  cases hform : M.edgeForm (M.portEdge p) with
  | bond =>
      have hq : M.edgeForm (M.portEdge q) = .bond := by rw [← he]; exact hform
      rw [M.eq_bondPortOnSide hpath hform (side := M.portSide p) rfl rfl]
      rw [M.eq_bondPortOnSide hpath hq (side := M.portSide q) rfl rfl]
      simp only [he, hs]
  | nonemptyEnd status =>
      exact M.nonemptyEnd_unique_port hpath hform rfl he.symm
  | emptyEnd =>
      exfalso
      have hempty : M.portsOfEdge (M.portEdge p) = ∅ :=
        M.portsOfEdge_eq_empty_of_emptyEnd hpath.emptyEndArity hform
      have hmem : p ∈ M.portsOfEdge (M.portEdge p) :=
        (M.mem_portsOfEdge _ p).mpr rfl
      rw [hempty] at hmem
      exact Finset.notMem_empty p hmem

/-! ## The lowest atom of a maximal ov-segment -/

/-- A bond of the maximal ov-segment hanging below an atom. -/
def HasSegmentBondBelow (M : RawIncidence) (e : M.Edge) (a : M.Atom) : Prop :=
  ∃ p : M.Port, M.portAtom p = a ∧ M.portSide p = .bottom ∧
    M.SameMaximalOvSegment e (M.portEdge p) ∧
    M.edgeForm (M.portEdge p) = .bond

/-- An atom of a maximal ov-segment with no segment bond below it carries a
port whose edge has no serial predecessor. -/
theorem exists_port_hasNoOSerialPredecessor (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} {a : M.Atom}
    (ha : a ∈ M.segmentAtoms e) (hno : ¬ M.HasSegmentBondBelow e a) :
    ∃ q : M.Port, M.portAtom q = a ∧ M.SameMaximalOvSegment e (M.portEdge q) ∧
      M.HasNoOSerialPredecessor (M.portEdge q) := by
  classical
  by_cases hbot : ∃ p : M.Port, M.portAtom p = a ∧ M.portSide p = .bottom ∧
      M.SameMaximalOvSegment e (M.portEdge p)
  · obtain ⟨p, hpatom, hpside, hpsame⟩ := hbot
    refine ⟨p, hpatom, hpsame, ?_⟩
    rintro ⟨g, o, _, hs⟩
    refine hno ⟨p, hpatom, hpside, hpsame, ?_⟩
    refine (M.parentVia_of_edgeAtAtomOnSide hpath (x := a) ?_ hs.2.1).1
    exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, hpatom, hpside, rfl⟩
  · obtain ⟨q, hqatom, hqsame⟩ := (M.mem_segmentAtoms e a).mp ha
    have hqside : M.portSide q = .top := by
      cases hs : M.portSide q with
      | bottom => exact absurd ⟨q, hqatom, hs, hqsame⟩ hbot
      | top => rfl
    refine ⟨q, hqatom, hqsame, ?_⟩
    rintro ⟨g, o, hO, hs⟩
    obtain ⟨r, hratom, hrside, hredge⟩ :=
      M.exists_port_of_edgeAtAtomOnSide hs.2.1
    have hrq : r = q :=
      M.port_eq_of_same_edge_side hpath hredge (by rw [hrside, hqside])
    have hoa : o = a := by rw [← hratom, hrq, hqatom]
    have hOa : M.atomKind a = .O := by rw [← hoa]; exact hO
    have hinc : M.EdgeAtAtomOnSide a .top (M.portEdge q) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hqatom, hqside, rfl⟩
    obtain ⟨l, hl⟩ := M.exists_serialAt_lower hpath hinc
    obtain ⟨s, hsatom, hsside, hsedge⟩ := M.exists_port_of_edgeAtAtomOnSide hl.1
    refine hbot ⟨s, hsatom, hsside, ?_⟩
    refine hqsame.trans (M.sameMaximalOvSegment_symm ?_)
    rw [hsedge]
    exact M.sameMaximalOvSegment_of_oSerialNext ⟨a, hOa, hl⟩

/-- Some atom of a nonempty maximal ov-segment has no segment bond below it. -/
theorem exists_no_segmentBondBelow (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) {e : M.Edge}
    (hne : (M.segmentAtoms e).Nonempty) :
    ∃ a ∈ M.segmentAtoms e, ¬ M.HasSegmentBondBelow e a := by
  classical
  obtain ⟨f, hfsame, hfmin⟩ := M.exists_hasNoOSerialPredecessor hpath e
  -- the bottom-most edge carries a port
  obtain ⟨p₀, hp₀⟩ : ∃ p : M.Port, M.portEdge p = f := by
    by_contra hcon
    obtain ⟨b, hb⟩ := hne
    obtain ⟨r, hratom, hrsame⟩ := (M.mem_segmentAtoms e b).mp hb
    -- every edge of the segment is reachable from `f`, and `f` has no port
    have hclass : ∀ g : M.Edge, M.SameMaximalOvSegment f g → g = f := by
      intro g hg
      induction hg with
      | refl => rfl
      | tail _ hstep ih =>
          exfalso
          rcases ih ▸ hstep with ⟨o, _, hs⟩ | ⟨o, _, hs⟩
          · obtain ⟨u, _, _, hu⟩ := M.exists_port_of_edgeAtAtomOnSide hs.1
            exact hcon ⟨u, hu⟩
          · obtain ⟨u, _, _, hu⟩ := M.exists_port_of_edgeAtAtomOnSide hs.2.1
            exact hcon ⟨u, hu⟩
    have : M.portEdge r = f :=
      hclass _ ((M.sameMaximalOvSegment_symm hfsame).trans hrsame)
    exact hcon ⟨r, this⟩
  by_cases htop : ∃ p : M.Port, M.portEdge p = f ∧ M.portSide p = .top
  · obtain ⟨p, hpedge, hpside⟩ := htop
    refine ⟨M.portAtom p, ?_, ?_⟩
    · refine (M.mem_segmentAtoms e _).mpr ⟨p, rfl, ?_⟩
      rw [hpedge]; exact hfsame
    · rintro ⟨g, hgatom, hgside, hgsame, hgbond⟩
      have hinc : M.EdgeAtAtomOnSide (M.portAtom p) .top f :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hpside, hpedge⟩
      have hincg : M.EdgeAtAtomOnSide (M.portAtom p) .bottom (M.portEdge g) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨g, hgatom, hgside, rfl⟩
      have hline : M.lineOfEdge (M.portEdge g) = M.lineOfEdge f := by
        refine M.lineOfEdge_eq_of_sameMaximalOvSegment ?_
        exact (M.sameMaximalOvSegment_symm hgsame).trans hfsame
      have hserial : M.SerialAt (M.portAtom p) (M.portEdge g) f :=
        ⟨hincg, hinc, hline⟩
      cases hkind : M.atomKind (M.portAtom p) with
      | O => exact hfmin ⟨M.portEdge g, M.portAtom p, hkind, hserial⟩
      | C =>
          have hgf : M.portEdge g ≠ f := by
            intro hEq
            have : g = p := M.portEdge_injOn_portsAtAtom hpath hacyclic
              (M.portAtom p) (by simp [hgatom]) (by simp) (by rw [hEq, hpedge])
            rw [this, hpside] at hgside
            exact Side.noConfusion hgside
          have hsameGF : M.SameMaximalOvSegment (M.portEdge g) f :=
            (M.sameMaximalOvSegment_symm hgsame).trans hfsame
          rcases M.reflTransGen_oSerialNext_total hpath hsameGF with
            hforward | hbackward
          · rcases Relation.ReflTransGen.cases_tail hforward with hEq | ⟨x, _, hstep⟩
            · exact hgf hEq.symm
            · exact hfmin ⟨x, hstep⟩
          · exact hpath.edgePrecedes_asymm
              (Relation.TransGen.single ⟨M.portAtom p, hserial⟩)
              (M.edgePrecedes_of_reflTransGen_oSerialNext hbackward
                (Ne.symm hgf))
  · -- every port of `f` is a bottom port
    have hp₀side : M.portSide p₀ = .bottom := by
      cases hs : M.portSide p₀ with
      | bottom => rfl
      | top => exact absurd ⟨p₀, hp₀, hs⟩ htop
    refine ⟨M.portAtom p₀, ?_, ?_⟩
    · refine (M.mem_segmentAtoms e _).mpr ⟨p₀, rfl, ?_⟩
      rw [hp₀]; exact hfsame
    · rintro ⟨g, hgatom, hgside, hgsame, hgbond⟩
      have hline : M.lineOfEdge (M.portEdge g) = M.lineOfEdge (M.portEdge p₀) := by
        refine M.lineOfEdge_eq_of_sameMaximalOvSegment ?_
        rw [hp₀]
        exact (M.sameMaximalOvSegment_symm hgsame).trans hfsame
      have hgp : g = p₀ :=
        M.port_eq_of_same_atom_side_line hpath hacyclic
          (by rw [hgatom]) (by rw [hgside, hp₀side]) hline
      rw [hgp, hp₀] at hgbond
      exact htop ⟨M.bondPortOnSide hpath hgbond .top,
        (M.bondPortOnSide_spec hpath hgbond .top).1,
        (M.bondPortOnSide_spec hpath hgbond .top).2⟩

/-- The atom with no segment bond below it is unique: it is the lowest atom
`n−` of Definition 8.3(2). -/
theorem eq_of_no_segmentBondBelow (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {e : M.Edge} {a b : M.Atom}
    (ha : a ∈ M.segmentAtoms e) (hna : ¬ M.HasSegmentBondBelow e a)
    (hb : b ∈ M.segmentAtoms e) (hnb : ¬ M.HasSegmentBondBelow e b) :
    a = b := by
  classical
  obtain ⟨qa, hqaatom, hqasame, hqamin⟩ :=
    M.exists_port_hasNoOSerialPredecessor hpath ha hna
  obtain ⟨qb, hqbatom, hqbsame, hqbmin⟩ :=
    M.exists_port_hasNoOSerialPredecessor hpath hb hnb
  have hedge : M.portEdge qa = M.portEdge qb :=
    M.eq_of_hasNoOSerialPredecessor hpath
      ((M.sameMaximalOvSegment_symm hqasame).trans hqbsame) hqamin hqbmin
  by_cases hside : M.portSide qa = M.portSide qb
  · have : qa = qb := M.port_eq_of_same_edge_side hpath hedge hside
    rw [← hqaatom, ← hqbatom, this]
  · exfalso
    cases hsa : M.portSide qa with
    | bottom =>
        have hsb : M.portSide qb = .top := by
          cases hs : M.portSide qb with
          | bottom => exact absurd (hsa.trans hs.symm) hside
          | top => rfl
        refine hna ⟨qa, hqaatom, hsa, hqasame, ?_⟩
        refine (M.parentVia_of_edgeAtAtomOnSide hpath
          ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨qa, hqaatom, hsa, rfl⟩)
          ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨qb, hqbatom, hsb, hedge.symm⟩)).1
    | top =>
        have hsb : M.portSide qb = .bottom := by
          cases hs : M.portSide qb with
          | bottom => rfl
          | top => exact absurd (hsa.trans hs.symm) hside
        refine hnb ⟨qb, hqbatom, hsb, hqbsame, ?_⟩
        refine (M.parentVia_of_edgeAtAtomOnSide hpath
          ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨qb, hqbatom, hsb, rfl⟩)
          ((M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨qa, hqaatom, hsa, hedge⟩)).1



/-! ## The path identity -/

/-- The bonds of a maximal ov-segment. -/
noncomputable def bondsInSegment (M : RawIncidence) (e : M.Edge) :
    Finset M.Edge := by
  classical
  exact (M.maximalOvSegmentEdges e).filter fun f => M.edgeForm f = .bond

theorem mem_bondsInSegment (M : RawIncidence) (e f : M.Edge) :
    f ∈ M.bondsInSegment e ↔
      M.SameMaximalOvSegment e f ∧ M.edgeForm f = .bond := by
  classical
  simp [bondsInSegment]

/-- **A maximal ov-segment is a path.**  It carries exactly one bond fewer than
it carries atoms.  This is the count behind identity (12.1). -/
theorem card_bondsInSegment_add_one (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic) {e : M.Edge}
    (hne : (M.segmentAtoms e).Nonempty) :
    (M.bondsInSegment e).card + 1 = (M.segmentAtoms e).card := by
  classical
  obtain ⟨a₀, ha₀, hna₀⟩ := M.exists_no_segmentBondBelow hpath hacyclic hne
  have hbij : (M.bondsInSegment e).card =
      ((M.segmentAtoms e).erase a₀).card := by
    refine Finset.card_bij
      (fun f hf => M.atomAboveBond hpath ((M.mem_bondsInSegment e f).mp hf).2)
      ?_ ?_ ?_
    · intro f hf
      obtain ⟨hfsame, hfbond⟩ := (M.mem_bondsInSegment e f).mp hf
      have hspec := M.bondPortOnSide_spec hpath hfbond .bottom
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro hEq
        refine hna₀ ⟨M.bondPortOnSide hpath hfbond .bottom, hEq, hspec.2, ?_, ?_⟩
        · rw [hspec.1]; exact hfsame
        · rw [hspec.1]; exact hfbond
      · refine (M.mem_segmentAtoms e _).mpr
          ⟨M.bondPortOnSide hpath hfbond .bottom, rfl, ?_⟩
        rw [hspec.1]; exact hfsame
    · intro f hf g hg hEq
      obtain ⟨hfsame, hfbond⟩ := (M.mem_bondsInSegment e f).mp hf
      obtain ⟨hgsame, hgbond⟩ := (M.mem_bondsInSegment e g).mp hg
      have hfspec := M.bondPortOnSide_spec hpath hfbond .bottom
      have hgspec := M.bondPortOnSide_spec hpath hgbond .bottom
      have hline : M.lineOfEdge (M.portEdge (M.bondPortOnSide hpath hfbond .bottom))
          = M.lineOfEdge (M.portEdge (M.bondPortOnSide hpath hgbond .bottom)) := by
        rw [hfspec.1, hgspec.1]
        exact M.lineOfEdge_eq_of_sameMaximalOvSegment
          ((M.sameMaximalOvSegment_symm hfsame).trans hgsame)
      have hports := M.port_eq_of_same_atom_side_line hpath hacyclic hEq
        (by rw [hfspec.2, hgspec.2]) hline
      rw [← hfspec.1, ← hgspec.1, hports]
    · intro b hb
      obtain ⟨hbne, hbmem⟩ := Finset.mem_erase.mp hb
      have hhas : M.HasSegmentBondBelow e b := by
        by_contra hcon
        exact hbne (M.eq_of_no_segmentBondBelow hpath hbmem hcon ha₀ hna₀)
      obtain ⟨p, hpatom, hpside, hpsame, hpbond⟩ := hhas
      refine ⟨M.portEdge p, (M.mem_bondsInSegment e _).mpr ⟨hpsame, hpbond⟩, ?_⟩
      have hspec := M.bondPortOnSide_spec hpath hpbond .bottom
      have : p = M.bondPortOnSide hpath hpbond .bottom :=
        M.eq_bondPortOnSide hpath hpbond rfl hpside
      unfold atomAboveBond
      rw [← this]
      exact hpatom
  rw [hbij]
  exact Finset.card_erase_add_one ha₀

end RawIncidence

end Boltzmann.Molecule
