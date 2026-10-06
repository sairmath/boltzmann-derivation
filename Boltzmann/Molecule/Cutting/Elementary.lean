module

public import Boltzmann.Molecule.Cutting.CutSingle

/-!
# Definition 8.11: elementary molecules

Locked source: arXiv:2408.07818v3, Definition 8.11, printed page 71:

> "We define a molecule `M` to be elementary, if it satisfies one of the
> properties, see Figure 15:
>   (1) `{2}` molecules: `M` contains one atom of deg 2, with both fixed ends
>       being top (or both being bottom) in the case of C-atom, and with the two
>       fixed ends not serial in the case of O-atom.
>   (2) `{3}` molecules: `M` contains one atom of deg 3.
>   (3) `{4}` molecules: `M` contains one atom of deg 4.
>   (4) `{33}` molecules: `M` contains two atoms connected by a bond, which are
>       both deg 3.  We say `M` is `{33A}` molecule if we can cut one atom as
>       free such that the other atom becomes a `{2}` molecule as defined above.
>       Otherwise we say `M` is `{33B}` molecule.
>   (5) `{44}` molecules: `M` contains two atoms connected by a bond, which are
>       both deg 4."

The elementary molecules here are the pieces that Definition 8.3 cuts off as
free, so they are described through `piecePortForm` and `pieceDegree`.

Clause (4)'s auxiliary cut is expressed by cutting the partner atom out of the
ambient state first: cutting `{m, n}` as free and then `m` out of that piece
leaves `n` carrying exactly the ports it carries in the piece `{n}` cut from the
state `S.erase m`, because in both cases every port of `n` that faced `m` along
a maximal ov-segment has become a fixed end and no other port has changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Fixed ends of a piece -/

/-- The ports of an atom carrying a fixed end in a cut-off piece. -/
noncomputable def fixedPiecePortsAt (M : RawIncidence) (S A : Finset M.Atom)
    (a : M.Atom) : Finset M.Port := by
  classical
  exact (M.portsAtAtom a).filter fun p =>
    M.piecePortForm S A p = .nonemptyEnd .fixed

theorem mem_fixedPiecePortsAt (M : RawIncidence) (S A : Finset M.Atom)
    (a : M.Atom) (p : M.Port) :
    p ∈ M.fixedPiecePortsAt S A a ↔
      M.portAtom p = a ∧ M.piecePortForm S A p = .nonemptyEnd .fixed := by
  classical
  simp [fixedPiecePortsAt]

/-- Every atom carries four ports, so degree and number of fixed ends add to
four inside a piece. -/
theorem pieceDegree_add_card_fixedPiecePortsAt (M : RawIncidence)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    (S A : Finset M.Atom) (a : M.Atom) :
    M.pieceDegree S A a + (M.fixedPiecePortsAt S A a).card = 4 := by
  classical
  have hsplit :
      (M.nonFixedPiecePortsIn S A a).card + (M.fixedPiecePortsAt S A a).card =
        (M.portsAtAtom a).card := by
    unfold nonFixedPiecePortsIn fixedPiecePortsAt
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (s := M.portsAtAtom a)
      (fun p => M.piecePortForm S A p = .nonemptyEnd .fixed)
  have hports : (M.portsAtAtom a).card = 4 := by
    have hunion : M.portsAtAtom a = M.topPortsAt a ∪ M.bottomPortsAt a :=
      (M.topPortsAt_union_bottomPortsAt a).symm
    rw [hunion, Finset.card_union_of_disjoint (M.disjoint_topPortsAt_bottomPortsAt a),
      M.card_topPortsAt htop a, M.card_bottomPortsAt hbottom a]
  unfold pieceDegree
  omega

/-! ## Definition 8.11(1): the `{2}` shape at one atom -/

/-- **Definition 8.11(1).**  The atom carries degree 2, and its two fixed ends
are both top or both bottom at a C-atom, and not serial at an O-atom. -/
def PieceIsTwoAt (M : RawIncidence) (S A : Finset M.Atom) (n : M.Atom) :
    Prop :=
  M.pieceDegree S A n = 2 ∧
    (M.atomKind n = .C →
      (∀ p ∈ M.fixedPiecePortsAt S A n, M.portSide p = .top) ∨
        (∀ p ∈ M.fixedPiecePortsAt S A n, M.portSide p = .bottom)) ∧
    (M.atomKind n = .O →
      ∀ p ∈ M.fixedPiecePortsAt S A n, ∀ q ∈ M.fixedPiecePortsAt S A n,
        p ≠ q → ¬ M.SerialPortsAt p q)

/-! ## Definition 8.11: the elementary shapes -/

/-- **Definition 8.11(1).** -/
def PieceIsTwo (M : RawIncidence) (S A : Finset M.Atom) : Prop :=
  ∃ n : M.Atom, A = {n} ∧ M.PieceIsTwoAt S A n

/-- **Definition 8.11(2).** -/
def PieceIsThree (M : RawIncidence) (S A : Finset M.Atom) : Prop :=
  ∃ n : M.Atom, A = {n} ∧ M.pieceDegree S A n = 3

/-- **Definition 8.11(3).** -/
def PieceIsFour (M : RawIncidence) (S A : Finset M.Atom) : Prop :=
  ∃ n : M.Atom, A = {n} ∧ M.pieceDegree S A n = 4

/-- Two atoms of a piece joined by one of its bonds. -/
def PieceBondBetween (M : RawIncidence) (S A : Finset M.Atom)
    (m n : M.Atom) : Prop :=
  ∃ p q : M.Port, M.portAtom p = m ∧ M.portAtom q = n ∧
    M.piecePortForm S A p = .bond ∧ M.piecePortForm S A q = .bond ∧
    M.SeesAtom p n ∧ M.SeesAtom q m

/-- **Definition 8.11(4).**  Two atoms of degree 3 joined by a bond. -/
def PieceIsThirtyThree (M : RawIncidence) (S A : Finset M.Atom) : Prop :=
  ∃ m n : M.Atom, m ≠ n ∧ A = {m, n} ∧ M.PieceBondBetween S A m n ∧
    M.pieceDegree S A m = 3 ∧ M.pieceDegree S A n = 3

/-- **Definition 8.11(5).**  Two atoms of degree 4 joined by a bond. -/
def PieceIsFortyFour (M : RawIncidence) (S A : Finset M.Atom) : Prop :=
  ∃ m n : M.Atom, m ≠ n ∧ A = {m, n} ∧ M.PieceBondBetween S A m n ∧
    M.pieceDegree S A m = 4 ∧ M.pieceDegree S A n = 4

/-- **Definition 8.11(4), the `{33A}` case.**  One of the two atoms can be cut
as free so that the other becomes a `{2}` molecule. -/
def PieceIsThirtyThreeA (M : RawIncidence) (S A : Finset M.Atom) : Prop :=
  M.PieceIsThirtyThree S A ∧
    ∃ m n : M.Atom, m ≠ n ∧ A = {m, n} ∧
      M.PieceIsTwoAt (S.erase m) {n} n

/-- **Definition 8.11(4), the `{33B}` case.** -/
def PieceIsThirtyThreeB (M : RawIncidence) (S A : Finset M.Atom) : Prop :=
  M.PieceIsThirtyThree S A ∧ ¬ M.PieceIsThirtyThreeA S A

/-- **Definition 8.11.**  A piece cut off as free is elementary. -/
def PieceIsElementary (M : RawIncidence) (S A : Finset M.Atom) : Prop :=
  M.PieceIsTwo S A ∨ M.PieceIsThree S A ∨ M.PieceIsFour S A ∨
    M.PieceIsThirtyThree S A ∨ M.PieceIsFortyFour S A

theorem pieceIsElementary_of_pieceIsTwo (M : RawIncidence)
    {S A : Finset M.Atom} (h : M.PieceIsTwo S A) : M.PieceIsElementary S A :=
  Or.inl h

theorem pieceIsElementary_of_pieceIsThree (M : RawIncidence)
    {S A : Finset M.Atom} (h : M.PieceIsThree S A) : M.PieceIsElementary S A :=
  Or.inr (Or.inl h)

theorem pieceIsElementary_of_pieceIsFour (M : RawIncidence)
    {S A : Finset M.Atom} (h : M.PieceIsFour S A) : M.PieceIsElementary S A :=
  Or.inr (Or.inr (Or.inl h))

theorem pieceIsElementary_of_pieceIsThirtyThree (M : RawIncidence)
    {S A : Finset M.Atom} (h : M.PieceIsThirtyThree S A) :
    M.PieceIsElementary S A :=
  Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem pieceIsElementary_of_pieceIsThirtyThreeA (M : RawIncidence)
    {S A : Finset M.Atom} (h : M.PieceIsThirtyThreeA S A) :
    M.PieceIsElementary S A :=
  M.pieceIsElementary_of_pieceIsThirtyThree h.1

/-! ## Single-atom pieces are classified by the degree they had -/

/-- A one-atom piece has degree 2, 3 or 4 exactly when the atom had that degree
in the state it was cut from. -/
theorem pieceDegree_singleton_eq_degreeIn (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) (S : Finset M.Atom)
    (n : M.Atom) : M.pieceDegree S {n} n = M.degreeIn S n :=
  M.pieceDegree_singleton hpath hreg S n

/-- A one-atom piece cut from an atom of degree 3 is a `{3}` molecule. -/
theorem pieceIsThree_of_degreeIn_eq_three (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) {S : Finset M.Atom}
    {n : M.Atom} (h : M.degreeIn S n = 3) : M.PieceIsThree S {n} :=
  ⟨n, rfl, (M.pieceDegree_singleton hpath hreg S n).trans h⟩

/-- A one-atom piece cut from an atom of degree 4 is a `{4}` molecule. -/
theorem pieceIsFour_of_degreeIn_eq_four (M : RawIncidence)
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular) {S : Finset M.Atom}
    {n : M.Atom} (h : M.degreeIn S n = 4) : M.PieceIsFour S {n} :=
  ⟨n, rfl, (M.pieceDegree_singleton hpath hreg S n).trans h⟩

end RawIncidence

end Boltzmann.Molecule
