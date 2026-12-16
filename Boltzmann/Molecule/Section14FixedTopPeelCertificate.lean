module

public import Boltzmann.Molecule.Cutting.Elementary
public import Boltzmann.Molecule.Cutting.PieceShape

/-!
# The peel certificate of a Section 14 sided spine (node B4)

Locked arXiv:2408.07818v3, Definition 8.3, Definition 8.11 and Section 14.3
Point 5 (printed pp. 68--71, 176--177).

The sided spine (`Section14FixedTopCutStepLaw.SidedSpine`) peels the atoms of a
complete cutting in reverse: the atom `a` cut after the atoms `E` is the
one-atom FIXED leaf of the free output `E ∪ {a}`. In that free output a port
of `a` carries a bond exactly when it sees, along its maximal ov-segment and
looking outward, an atom of `E`. The peel has a law when the leaf is

* childless (no bottom port sees `E`): the Stage B top law;
* parentless without an original fixed end (no top port sees `E`): the bottom
  law;
* an O-site with no line carrying a fixed top end over a bottom port that sees
  `E`: the O-site law (lines untouched, pinned on one side, or serial).

The certificate is stated on the cutting's incidence, with the side
information that the cutting's `portForm` drops at O-atoms (a broken segment
at an O-atom always reads "bottom fixed, top free").

Contents:
* `RawIncidence.Section14SeesCut`, `RawIncidence.Section14FixedTopPeelAt`,
  `RawIncidence.Section14FixedTopPeelStep`: the certificate;
* `RawIncidence.Section14OFixedTopsBlind`: at an O-atom, the bottom port under
  a fixed top end sees no atom (gap (G2); structural for the Section 14
  regularized molecule);
* `RawIncidence.section14FixedTopPeelAt_of_cAtom`: at a C-atom the certificate
  follows when the fixed ends of the cutting state are on one side;
* `RawIncidence.section14FixedTopPeelAt_of_oAtom`: at an O-atom it follows from
  `Section14OFixedTopsBlind`, for every set of earlier atoms;
* `RawIncidence.section14FixedTopPeelStep_of_shape`: every `{2}`, `{3}` or
  `{33A}` step carries the certificate (pairs in their `{33A}` witness order).

No law and no estimate is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence}

/-- Port `p` sees, along its maximal ov-segment and looking outward, an atom of
`E` other than its own atom. In the free output `E ∪ {portAtom p}` this is
exactly when `p` carries a bond. -/
def Section14SeesCut (M : RawIncidence) (E : Finset M.Atom) (p : M.Port) : Prop :=
  ∃ b ∈ E, b ≠ M.portAtom p ∧ M.SeesAtom p b

/-- **The peel certificate at one atom.** `E` is the set of atoms cut before
`a`. The one-atom fixed leaf `a` of the free output `E ∪ {a}` is

* childless: no bottom port of `a` sees `E`; or
* parentless without an original fixed end: no top port of `a` sees `E`, and
  no port of `a` carries a fixed end; or
* an O-site: `a` is an O-atom and no line through `a` has a fixed top end at
  `a` while its bottom port sees `E`. -/
def Section14FixedTopPeelAt (M : RawIncidence) (E : Finset M.Atom) (a : M.Atom) : Prop :=
  (∀ p : M.Port, M.portAtom p = a → M.portSide p = .bottom → ¬ M.Section14SeesCut E p) ∨
    ((∀ p : M.Port, M.portAtom p = a → M.portSide p = .top → ¬ M.Section14SeesCut E p) ∧
      ∀ p : M.Port, M.portAtom p = a → M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed) ∨
    (M.atomKind a = .O ∧
      ∀ p q : M.Port, M.portAtom p = a → M.SerialPortsAt p q → M.portSide q = .bottom →
        M.Section14SeesCut E q → M.edgeForm (M.portEdge p) ≠ .nonemptyEnd .fixed)

/-- **Gap (G2) closed structurally.** At an O-atom, the bottom port serial to a
fixed top end sees no atom. (In the Section 14 regularized molecule this bottom
port is an end: the root end and the Point 4 split-top copies lie on the root
ov-segment, whose bonds are all split.) -/
def Section14OFixedTopsBlind (M : RawIncidence) : Prop :=
  ∀ p q : M.Port, M.atomKind (M.portAtom p) = .O → M.SerialPortsAt p q →
    M.portSide q = .bottom → M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed →
      ∀ b : M.Atom, ¬ M.SeesAtom q b

/-- **The peel certificate of a recorded step `(S, A)`** of a complete cutting
started at `univ` (`S` the atoms surviving before the step, `A` the piece it
cuts off as free). A singleton `{a}` peels at `E = univ \ S`; a pair is peeled
in the order `first`, `second`, at `univ \ S` and `insert first (univ \ S)`. -/
def Section14FixedTopPeelStep (M : RawIncidence) (S A : Finset M.Atom) : Prop :=
  (∃ a : M.Atom, A = {a} ∧ M.Section14FixedTopPeelAt (Finset.univ \ S) a) ∨
    ∃ first second : M.Atom, first ≠ second ∧ A = {first, second} ∧
      M.Section14FixedTopPeelAt (Finset.univ \ S) first ∧
      M.Section14FixedTopPeelAt (insert first (Finset.univ \ S)) second

/-! ## C-atoms: the certificate from the cutting state -/

/-- A port of a C-atom that sees a cut atom carries a fixed end in the state. -/
theorem mem_fixedPortsIn_of_section14SeesCut {S : Finset M.Atom} {a : M.Atom}
    (hC : M.atomKind a = .C) {p : M.Port} (hp : M.portAtom p = a)
    (sees : M.Section14SeesCut (Finset.univ \ S) p) : p ∈ M.fixedPortsIn S a := by
  obtain ⟨b, cut, _, seen⟩ := sees
  rw [mem_fixedPortsIn]
  refine ⟨hp, ?_⟩
  have broken : ¬ M.SegmentIntact S (M.portEdge p) := fun intact =>
    (Finset.mem_sdiff.mp cut).2 (intact (M.mem_segmentAtoms_of_seesAtom seen))
  exact M.portForm_of_broken_cAtom broken (by rw [hp]; exact hC)

/-- An original fixed end of a C-atom stays fixed in every state. -/
theorem mem_fixedPortsIn_of_fixed {S : Finset M.Atom} {a : M.Atom}
    (hC : M.atomKind a = .C) {p : M.Port} (hp : M.portAtom p = a)
    (fixed : M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed) : p ∈ M.fixedPortsIn S a := by
  rw [mem_fixedPortsIn]
  refine ⟨hp, ?_⟩
  by_cases intact : M.SegmentIntact S (M.portEdge p)
  · rw [M.portForm_of_intact intact]
    exact fixed
  · exact M.portForm_of_broken_cAtom intact (by rw [hp]; exact hC)

/-- **The certificate at a C-atom.** When every original fixed end is a top
end and the fixed ends of the state at the C-atom are all on one side, the
atom peels after the cut atoms `univ \ S`. -/
theorem section14FixedTopPeelAt_of_cAtom
    (fixedTop : ∀ p : M.Port, M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed →
      M.portSide p = .top)
    {S : Finset M.Atom} {a : M.Atom} (hC : M.atomKind a = .C)
    (side : (∀ p ∈ M.fixedPortsIn S a, M.portSide p = .top) ∨
      ∀ p ∈ M.fixedPortsIn S a, M.portSide p = .bottom) :
    M.Section14FixedTopPeelAt (Finset.univ \ S) a := by
  rcases side with top | bottom
  · left
    intro p hp hside sees
    have read := top p (mem_fixedPortsIn_of_section14SeesCut hC hp sees)
    rw [hside] at read
    cases read
  · right
    left
    refine ⟨fun p hp hside sees => ?_, fun p hp fixed => ?_⟩
    · have read := bottom p (mem_fixedPortsIn_of_section14SeesCut hC hp sees)
      rw [hside] at read
      cases read
    · have read := bottom p (mem_fixedPortsIn_of_fixed hC hp fixed)
      rw [fixedTop p fixed] at read
      cases read

/-- At most one fixed end is on one side. -/
theorem fixedPortsIn_oneSide_of_card_le_one {S : Finset M.Atom} {a : M.Atom}
    (card : (M.fixedPortsIn S a).card ≤ 1) :
    (∀ p ∈ M.fixedPortsIn S a, M.portSide p = .top) ∨
      ∀ p ∈ M.fixedPortsIn S a, M.portSide p = .bottom := by
  by_cases empty : M.fixedPortsIn S a = ∅
  · left
    intro p member
    rw [empty] at member
    exact absurd member (Finset.notMem_empty p)
  · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have unique : ∀ p ∈ M.fixedPortsIn S a, p = q := fun p hp =>
      Finset.card_le_one.mp card p hp q hq
    cases hside : M.portSide q with
    | top =>
        left
        intro p hp
        rw [unique p hp]
        exact hside
    | bottom =>
        right
        intro p hp
        rw [unique p hp]
        exact hside

/-- Degree 3 in the state leaves one fixed end. -/
theorem fixedPortsIn_oneSide_of_degreeIn_three (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) {S : Finset M.Atom} {a : M.Atom}
    (degree : M.degreeIn S a = 3) :
    (∀ p ∈ M.fixedPortsIn S a, M.portSide p = .top) ∨
      ∀ p ∈ M.fixedPortsIn S a, M.portSide p = .bottom := by
  apply fixedPortsIn_oneSide_of_card_le_one
  have sum := M.degreeIn_add_card_fixedPortsIn htop hbottom S a
  omega

/-- **The certificate at an O-atom**, for every set of earlier atoms, when the
bottom port under a fixed top end at an O-atom sees no atom. -/
theorem section14FixedTopPeelAt_of_oAtom (blind : M.Section14OFixedTopsBlind)
    (E : Finset M.Atom) {a : M.Atom} (hO : M.atomKind a = .O) :
    M.Section14FixedTopPeelAt E a := by
  refine Or.inr (Or.inr ⟨hO, fun p q hp serial side sees fixed => ?_⟩)
  obtain ⟨b, _, _, seen⟩ := sees
  exact blind p q (by rw [hp]; exact hO) serial side fixed b seen

/-- The certificate at an atom of either kind: a C-atom needs its fixed ends in
the state on one side, an O-atom needs nothing more. -/
theorem section14FixedTopPeelAt_of_kind
    (fixedTop : ∀ p : M.Port, M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed →
      M.portSide p = .top)
    (blind : M.Section14OFixedTopsBlind) {S : Finset M.Atom} {a : M.Atom}
    (side : M.atomKind a = .C → (∀ p ∈ M.fixedPortsIn S a, M.portSide p = .top) ∨
      ∀ p ∈ M.fixedPortsIn S a, M.portSide p = .bottom) :
    M.Section14FixedTopPeelAt (Finset.univ \ S) a := by
  cases hkind : M.atomKind a with
  | C => exact section14FixedTopPeelAt_of_cAtom fixedTop hkind (side hkind)
  | O => exact section14FixedTopPeelAt_of_oAtom blind _ hkind

/-- **The certificate of every step.** A `{2}`, `{3}` or `{33A}` step carries the
peel certificate when every original fixed end is a top end and gap (G2) is
closed; a `{33A}` pair is peeled in its witness order (the atom cut first as
free, then the `{2}` atom). -/
theorem section14FixedTopPeelStep_of_shape (path : M.LinePathWellFormed)
    (regular : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts)
    (fixedTop : ∀ p : M.Port, M.edgeForm (M.portEdge p) = .nonemptyEnd .fixed →
      M.portSide p = .top)
    (blind : M.Section14OFixedTopsBlind) {S A : Finset M.Atom}
    (shape : M.PieceIsTwo S A ∨ M.PieceIsThree S A ∨ M.PieceIsThirtyThreeA S A) :
    M.Section14FixedTopPeelStep S A := by
  have twoSide {T : Finset M.Atom} {n : M.Atom} (two : M.PieceIsTwoAt T {n} n)
      (hC : M.atomKind n = .C) :
      (∀ p ∈ M.fixedPortsIn T n, M.portSide p = .top) ∨
        ∀ p ∈ M.fixedPortsIn T n, M.portSide p = .bottom := by
    rw [← M.fixedPiecePortsAt_eq path regular (Finset.mem_singleton_self n)]
    exact two.2.1 hC
  rcases shape with ⟨n, rfl, two⟩ | ⟨n, rfl, degree⟩ | ⟨⟨m', n', _, pair', _, degreeM, degreeN⟩,
      m, n, different, pair, two⟩
  · exact Or.inl ⟨n, rfl, section14FixedTopPeelAt_of_kind fixedTop blind (twoSide two)⟩
  · rw [M.pieceDegree_eq_degreeIn path regular (Finset.mem_singleton_self n)] at degree
    exact Or.inl ⟨n, rfl, section14FixedTopPeelAt_of_kind fixedTop blind
      (fun _ => fixedPortsIn_oneSide_of_degreeIn_three htop hbottom degree)⟩
  · have memM : m ∈ A := by rw [pair]; exact Finset.mem_insert_self m _
    have degreeFirst : M.degreeIn S m = 3 := by
      rw [← M.pieceDegree_eq_degreeIn path regular memM]
      have member : m ∈ ({m', n'} : Finset M.Atom) := pair' ▸ memM
      rcases Finset.mem_insert.mp member with same | same
      · rw [same]
        exact degreeM
      · rw [Finset.mem_singleton.mp same]
        exact degreeN
    have sdiff : Finset.univ \ S.erase m = insert m (Finset.univ \ S) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert]
      tauto
    have second := section14FixedTopPeelAt_of_kind fixedTop blind (twoSide two)
    rw [sdiff] at second
    exact Or.inr ⟨m, n, different, pair, section14FixedTopPeelAt_of_kind fixedTop blind
      (fun _ => fixedPortsIn_oneSide_of_degreeIn_three htop hbottom degreeFirst), second⟩

end Boltzmann.Molecule.RawIncidence
