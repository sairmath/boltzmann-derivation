module

public import Boltzmann.Molecule.Cutting.SegmentLinear

/-!
# Remark 8.6(2): which side carries the new fixed end

Locked source: arXiv:2408.07818v3, Remark 8.6(2), printed page 70:

> "In particular, if we cut `A` as free, then this cutting generates (one or
> more) fixed end at every atom `n ∈ M\A` that is ov-adjacent to an atom in
> `A`, and not at any other atom.  When `n` is C-atom, this fixed end is bottom
> (resp. top) if `n` is ov-parent (resp. ov-child) of an atom in `A`."

The undirected half is `exists_cut_atom_of_mem_newlyFixedPortsAt`.  This module
supplies the directed half: a C-atom of a maximal ov-segment is an endpoint of
that segment, so every other atom of the segment lies strictly on the side that
the C-atom's port faces.  The proof is the linearity of `SegmentLinear`: an
ov-chain can only leave an edge through an O-atom, so it can never pass through
a C-atom.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## An ov-segment stops at every C-atom -/

/-- A maximal ov-segment reaching a C-atom from below lies entirely at or below
that atom. -/
theorem reflTransGen_oSerialNext_of_cAtom_bottom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {a : M.Atom} {e f : M.Edge}
    (hinc : M.EdgeAtAtomOnSide a .bottom e) (hC : M.atomKind a = .C)
    (hsame : M.SameMaximalOvSegment e f) :
    Relation.ReflTransGen M.OSerialNext f e := by
  rcases M.reflTransGen_oSerialNext_total hpath hsame with hforward | hbackward
  · rcases Relation.ReflTransGen.cases_head hforward with hEq | ⟨g, hstep, _⟩
    · exact hEq ▸ Relation.ReflTransGen.refl
    · exfalso
      obtain ⟨o, hO, hs⟩ := hstep
      have hoa : o = a := hpath.eq_atom_of_edgeAtAtomOnSide hs.1 hinc
      rw [hoa, hC] at hO
      exact AtomKind.noConfusion hO
  · exact hbackward

/-- A maximal ov-segment reaching a C-atom from above lies entirely at or above
that atom. -/
theorem reflTransGen_oSerialNext_of_cAtom_top (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {a : M.Atom} {e f : M.Edge}
    (hinc : M.EdgeAtAtomOnSide a .top e) (hC : M.atomKind a = .C)
    (hsame : M.SameMaximalOvSegment e f) :
    Relation.ReflTransGen M.OSerialNext e f := by
  rcases M.reflTransGen_oSerialNext_total hpath hsame with hforward | hbackward
  · exact hforward
  · rcases Relation.ReflTransGen.cases_tail hbackward with hEq | ⟨g, _, hstep⟩
    · exact hEq ▸ Relation.ReflTransGen.refl
    · exfalso
      obtain ⟨o, hO, hs⟩ := hstep
      have hoa : o = a := hpath.eq_atom_of_edgeAtAtomOnSide hs.2.1 hinc
      rw [hoa, hC] at hO
      exact AtomKind.noConfusion hO

/-! ## Every other atom of the segment is seen from a C-atom's port -/

/-- **Remark 8.6(2), directed half, bottom side.**  Every other atom of the
maximal ov-segment carried by a bottom port of a C-atom lies below that atom. -/
theorem seesAtom_of_cAtom_bottom (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {p : M.Port}
    (hside : M.portSide p = .bottom) (hC : M.atomKind (M.portAtom p) = .C)
    {b : M.Atom} (hb : b ∈ M.segmentAtoms (M.portEdge p))
    (hne : b ≠ M.portAtom p) : M.SeesAtom p b := by
  classical
  obtain ⟨r, hratom, hrsame⟩ := (M.mem_segmentAtoms _ _).mp hb
  have hinc : M.EdgeAtAtomOnSide (M.portAtom p) .bottom (M.portEdge p) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
  cases hrside : M.portSide r with
  | top =>
      refine Or.inl ⟨hside, M.portEdge r, ?_, ?_⟩
      · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hrside, rfl⟩
      · exact M.reflTransGen_oSerialNext_of_cAtom_bottom hpath hinc hC hrsame
  | bottom =>
      have hrinc : M.EdgeAtAtomOnSide b .bottom (M.portEdge r) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hrside, rfl⟩
      cases hbkind : M.atomKind b with
      | O =>
          obtain ⟨u, hu⟩ := M.exists_serialAt_upper hpath hrinc
          have husame : M.SameMaximalOvSegment (M.portEdge p) u :=
            hrsame.trans (M.sameMaximalOvSegment_of_oSerialNext ⟨b, hbkind, hu⟩)
          refine Or.inl ⟨hside, u, hu.2.1, ?_⟩
          exact M.reflTransGen_oSerialNext_of_cAtom_bottom hpath hinc hC husame
      | C =>
          exfalso
          by_cases hedge : M.portEdge r = M.portEdge p
          · rw [hedge] at hrinc
            exact hne (hpath.eq_atom_of_edgeAtAtomOnSide hrinc hinc)
          · have h₁ : Relation.ReflTransGen M.OSerialNext (M.portEdge r)
                (M.portEdge p) :=
              M.reflTransGen_oSerialNext_of_cAtom_bottom hpath hinc hC hrsame
            have h₂ : Relation.ReflTransGen M.OSerialNext (M.portEdge p)
                (M.portEdge r) :=
              M.reflTransGen_oSerialNext_of_cAtom_bottom hpath hrinc hbkind
                (M.sameMaximalOvSegment_symm hrsame)
            exact hpath.edgePrecedes_asymm
              (M.edgePrecedes_of_reflTransGen_oSerialNext h₁ hedge)
              (M.edgePrecedes_of_reflTransGen_oSerialNext h₂ (Ne.symm hedge))

/-- **Remark 8.6(2), directed half, top side.**  Every other atom of the
maximal ov-segment carried by a top port of a C-atom lies above that atom. -/
theorem seesAtom_of_cAtom_top (M : RawIncidence)
    (hpath : M.LinePathWellFormed) {p : M.Port}
    (hside : M.portSide p = .top) (hC : M.atomKind (M.portAtom p) = .C)
    {b : M.Atom} (hb : b ∈ M.segmentAtoms (M.portEdge p))
    (hne : b ≠ M.portAtom p) : M.SeesAtom p b := by
  classical
  obtain ⟨r, hratom, hrsame⟩ := (M.mem_segmentAtoms _ _).mp hb
  have hinc : M.EdgeAtAtomOnSide (M.portAtom p) .top (M.portEdge p) :=
    (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
  cases hrside : M.portSide r with
  | bottom =>
      refine Or.inr ⟨hside, M.portEdge r, ?_, ?_⟩
      · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hrside, rfl⟩
      · exact M.reflTransGen_oSerialNext_of_cAtom_top hpath hinc hC hrsame
  | top =>
      have hrinc : M.EdgeAtAtomOnSide b .top (M.portEdge r) :=
        (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨r, hratom, hrside, rfl⟩
      cases hbkind : M.atomKind b with
      | O =>
          obtain ⟨l, hl⟩ := M.exists_serialAt_lower hpath hrinc
          have hlsame : M.SameMaximalOvSegment (M.portEdge p) l :=
            hrsame.trans (M.sameMaximalOvSegment_symm
              (M.sameMaximalOvSegment_of_oSerialNext ⟨b, hbkind, hl⟩))
          refine Or.inr ⟨hside, l, hl.1, ?_⟩
          exact M.reflTransGen_oSerialNext_of_cAtom_top hpath hinc hC hlsame
      | C =>
          exfalso
          by_cases hedge : M.portEdge r = M.portEdge p
          · rw [hedge] at hrinc
            exact hne (hpath.eq_atom_of_edgeAtAtomOnSide hrinc hinc)
          · have h₁ : Relation.ReflTransGen M.OSerialNext (M.portEdge p)
                (M.portEdge r) :=
              M.reflTransGen_oSerialNext_of_cAtom_top hpath hinc hC hrsame
            have h₂ : Relation.ReflTransGen M.OSerialNext (M.portEdge r)
                (M.portEdge p) :=
              M.reflTransGen_oSerialNext_of_cAtom_top hpath hrinc hbkind
                (M.sameMaximalOvSegment_symm hrsame)
            exact hpath.edgePrecedes_asymm
              (M.edgePrecedes_of_reflTransGen_oSerialNext h₁ (Ne.symm hedge))
              (M.edgePrecedes_of_reflTransGen_oSerialNext h₂ hedge)

/-! ## Bridges to Definition 8.4's ov-parent and ov-child -/

/-- An atom seen from a bottom port is an ov-child of that port's atom. -/
theorem ovParent_of_seesAtom_bottom (M : RawIncidence) {p : M.Port}
    (hside : M.portSide p = .bottom) {b : M.Atom} (h : M.SeesAtom p b) :
    M.OvParent (M.portAtom p) b := by
  rcases h with ⟨_, low, hlow, hchain⟩ | ⟨htop, _⟩
  · exact ⟨M.portEdge p, low,
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩, hlow, hchain⟩
  · rw [hside] at htop
    exact absurd htop (fun hEq => Side.noConfusion hEq)

/-- An atom seen from a top port is an ov-parent of that port's atom. -/
theorem ovParent_of_seesAtom_top (M : RawIncidence) {p : M.Port}
    (hside : M.portSide p = .top) {b : M.Atom} (h : M.SeesAtom p b) :
    M.OvParent b (M.portAtom p) := by
  rcases h with ⟨hbot, _⟩ | ⟨_, high, hhigh, hchain⟩
  · rw [hside] at hbot
    exact absurd hbot (fun hEq => Side.noConfusion hEq)
  · exact ⟨high, M.portEdge p, hhigh,
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩, hchain⟩


/-! ## Ov-adjacency inside a cut state -/

/-- **Definition 8.4(1) in a cut state.**  Definition 12.1(3) reads ov-parents
and ov-children in the molecule as it stands after the previous cuts, so only
maximal ov-segments that are still intact count: by Definition 8.3(2b) a
destroyed segment carries only ends, and its surviving atoms are no longer
ov-adjacent to anything. -/
def OvParentIn (M : RawIncidence) (S : Finset M.Atom)
    (parent child : M.Atom) : Prop :=
  ∃ p : M.Port, M.portAtom p = parent ∧ M.portSide p = .bottom ∧
    M.SegmentIntact S (M.portEdge p) ∧ child ≠ parent ∧ M.SeesAtom p child

/-- Ov-adjacency in a cut state refines ov-adjacency in the molecule. -/
theorem ovParent_of_ovParentIn (M : RawIncidence) {S : Finset M.Atom}
    {parent child : M.Atom} (h : M.OvParentIn S parent child) :
    M.OvParent parent child := by
  obtain ⟨p, hatom, hside, _, _, hsees⟩ := h
  exact hatom ▸ M.ovParent_of_seesAtom_bottom hside hsees

/-- Both atoms of a state ov-adjacency survive in that state. -/
theorem mem_of_ovParentIn (M : RawIncidence) {S : Finset M.Atom}
    {parent child : M.Atom} (h : M.OvParentIn S parent child) :
    parent ∈ S ∧ child ∈ S := by
  obtain ⟨p, hatom, _, hintact, _, hsees⟩ := h
  exact ⟨hatom ▸ hintact (M.portAtom_mem_segmentAtoms p),
    hintact (M.mem_segmentAtoms_of_seesAtom hsees)⟩



/-! ## Turning a sight line around -/

/-- An atom seen from a bottom port carries a top port on the same maximal
ov-segment, from which the original atom is seen. -/
theorem exists_top_port_of_seesAtom_bottom (M : RawIncidence) {p : M.Port}
    (hside : M.portSide p = .bottom) {b : M.Atom} (h : M.SeesAtom p b) :
    ∃ q : M.Port, M.portAtom q = b ∧ M.portSide q = .top ∧
      M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) ∧
      M.SeesAtom q (M.portAtom p) := by
  rcases h with ⟨_, low, hlow, hchain⟩ | ⟨htop, _⟩
  · obtain ⟨q, hqatom, hqside, hqedge⟩ := M.exists_port_of_edgeAtAtomOnSide hlow
    refine ⟨q, hqatom, hqside, ?_, ?_⟩
    · refine M.sameMaximalOvSegment_symm ?_
      rw [hqedge]
      exact Relation.ReflTransGen.mono (fun _ _ hstep => Or.inl hstep) _ _ hchain
    · refine Or.inr ⟨hqside, M.portEdge p, ?_, ?_⟩
      · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
      · rw [hqedge]; exact hchain
  · rw [hside] at htop
    exact absurd htop (fun hEq => Side.noConfusion hEq)

/-- An atom seen from a top port carries a bottom port on the same maximal
ov-segment, from which the original atom is seen. -/
theorem exists_bottom_port_of_seesAtom_top (M : RawIncidence) {p : M.Port}
    (hside : M.portSide p = .top) {b : M.Atom} (h : M.SeesAtom p b) :
    ∃ q : M.Port, M.portAtom q = b ∧ M.portSide q = .bottom ∧
      M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) ∧
      M.SeesAtom q (M.portAtom p) := by
  rcases h with ⟨hbot, _⟩ | ⟨_, high, hhigh, hchain⟩
  · rw [hside] at hbot
    exact absurd hbot (fun hEq => Side.noConfusion hEq)
  · obtain ⟨q, hqatom, hqside, hqedge⟩ := M.exists_port_of_edgeAtAtomOnSide hhigh
    refine ⟨q, hqatom, hqside, ?_, ?_⟩
    · rw [hqedge]
      exact Relation.ReflTransGen.mono (fun _ _ hstep => Or.inl hstep) _ _ hchain
    · refine Or.inl ⟨hqside, M.portEdge p, ?_, ?_⟩
      · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
      · rw [hqedge]; exact hchain

/-- The witness port of a state ov-adjacency, seen from the child. -/
theorem exists_top_port_of_ovParentIn (M : RawIncidence) {S : Finset M.Atom}
    {parent child : M.Atom} (h : M.OvParentIn S parent child) :
    ∃ q : M.Port, M.portAtom q = child ∧ M.portSide q = .top ∧
      M.SegmentIntact S (M.portEdge q) ∧
      parent ∈ M.segmentAtoms (M.portEdge q) ∧ parent ≠ child := by
  obtain ⟨p, hatom, hside, hintact, hne, hsees⟩ := h
  obtain ⟨q, hqatom, hqside, hqsame, hqsees⟩ :=
    M.exists_top_port_of_seesAtom_bottom hside hsees
  refine ⟨q, hqatom, hqside, (M.segmentIntact_congr S hqsame).mp hintact, ?_,
    Ne.symm hne⟩
  rw [← hatom]
  exact M.mem_segmentAtoms_of_seesAtom hqsees

/-- The witness port of a state ov-adjacency, seen from the parent. -/
theorem exists_bottom_port_of_ovParentIn (M : RawIncidence)
    {S : Finset M.Atom} {parent child : M.Atom}
    (h : M.OvParentIn S parent child) :
    ∃ q : M.Port, M.portAtom q = parent ∧ M.portSide q = .bottom ∧
      M.SegmentIntact S (M.portEdge q) ∧
      child ∈ M.segmentAtoms (M.portEdge q) ∧ child ≠ parent := by
  obtain ⟨p, hatom, hside, hintact, hne, hsees⟩ := h
  exact ⟨p, hatom, hside, hintact, M.mem_segmentAtoms_of_seesAtom hsees, hne⟩


end RawIncidence

end Boltzmann.Molecule
