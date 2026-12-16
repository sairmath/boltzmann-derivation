module

public import Boltzmann.Molecule.Cutting.Elementary
public import Boltzmann.Molecule.Cutting.ToyGoodness
public import Boltzmann.Molecule.Cutting.CutComponent

/-!
# Section 15 trees: matching piece states of two molecules

Source: arXiv:2408.07818v3, Definition 8.3 (printed page 68) and Definition
8.11 (printed page 71).

The Chapter 15 word carries the components produced by Proposition 15.1 on
three different molecules: the native outputs of its cutting tree, the native
source on which the tree runs, and the legacy class molecule.  All three
describe one component as a piece state `(S, B)` of Definition 8.3, read
through `piecePortForm`.  `PieceMatch X Y SX BX SY BY` records a
correspondence of the piece state `(SX, BX)` of `X` with `(SY, BY)` of `Y`: a
bijection of the atoms of `BX` onto `BY` and of their ports onto the ports of
`BY`, preserving incidence and sides, between C-atoms, with the same piece
forms and the same atoms seen inside the piece.

Under such a correspondence the piece degree, the fixed ends and all shapes of
Definition 8.11 agree (`pieceIsTwo_iff`, ..., `pieceIsFortyFour_iff`); the
`{33A}` clause, which cuts one atom off the pair, agrees as soon as the
corresponding `{2}` clauses of the erased states agree
(`pieceIsThirtyThreeA_iff`).  Correspondences compose (`trans`) and may be re-indexed along equalities of
the target state (`congrRight`).  With a phase map `Φ` from the variables of
`Y` to those of `X` carrying the support of `Y` into that of `X` and reading
the same edge phases and atom times (`PhaseMatch`), the toy good `{33A}` and
`{33B}` clauses of Definition 9.4 pass from `X` to `Y`
(`toyGoodThirtyThreeA`, `toyGoodThirtyThreeB`).

Nonclaims: no correspondence is constructed here, and nothing about a word,
a classification or Proposition 15.1 or 6.3 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTree

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section
attribute [local instance] Classical.propDecidable

/-- **A correspondence of piece states.**  The atoms of `BX` correspond
bijectively to those of `BY`, and their ports to the ports of `BY`, with the
same incidence and sides, between C-atoms, carrying the same piece forms and
seeing the same atoms of the piece. -/
structure PieceMatch (X Y : RawIncidence) (SX BX : Finset X.Atom) (SY BY : Finset Y.Atom) where
  atom : X.Atom → Y.Atom
  atom_inj : ∀ a ∈ BX, ∀ b ∈ BX, atom a = atom b → a = b
  atom_mem : ∀ a ∈ BX, atom a ∈ BY
  atom_surj : ∀ y ∈ BY, ∃ a ∈ BX, atom a = y
  port : X.Port → Y.Port
  port_inj : ∀ p q : X.Port, X.portAtom p ∈ BX → X.portAtom q ∈ BX → port p = port q → p = q
  port_surj : ∀ p' : Y.Port, Y.portAtom p' ∈ BY → ∃ p, X.portAtom p ∈ BX ∧ port p = p'
  portAtom_eq : ∀ p, X.portAtom p ∈ BX → Y.portAtom (port p) = atom (X.portAtom p)
  portSide_eq : ∀ p, X.portAtom p ∈ BX → Y.portSide (port p) = X.portSide p
  kindX : ∀ a ∈ BX, X.atomKind a = .C
  kindY : ∀ y ∈ BY, Y.atomKind y = .C
  form_eq : ∀ p, X.portAtom p ∈ BX →
    Y.piecePortForm SY BY (port p) = X.piecePortForm SX BX p
  sees_iff : ∀ p, X.portAtom p ∈ BX → ∀ t ∈ BX,
    (Y.SeesAtom (port p) (atom t) ↔ X.SeesAtom p t)

/-- Definition 8.11(1) at a C-atom. -/
theorem pieceIsTwoAt_iff_of_C {M : RawIncidence} {S A : Finset M.Atom} {n : M.Atom}
    (hC : M.atomKind n = .C) :
    M.PieceIsTwoAt S A n ↔ M.pieceDegree S A n = 2 ∧
      ((∀ p ∈ M.fixedPiecePortsAt S A n, M.portSide p = .top) ∨
        (∀ p ∈ M.fixedPiecePortsAt S A n, M.portSide p = .bottom)) := by
  unfold PieceIsTwoAt
  constructor
  · rintro ⟨hdeg, hside, _⟩
    exact ⟨hdeg, hside hC⟩
  · rintro ⟨hdeg, hside⟩
    refine ⟨hdeg, fun _ => hside, fun hO => ?_⟩
    rw [hC] at hO
    exact absurd hO (by decide)

namespace PieceMatch

variable {X Y Z : RawIncidence} {SX BX : Finset X.Atom} {SY BY : Finset Y.Atom}
  {SZ BZ : Finset Z.Atom} (P : PieceMatch X Y SX BX SY BY)
include P

theorem portAtom_mem {p : X.Port} (hp : X.portAtom p ∈ BX) : Y.portAtom (P.port p) ∈ BY := by
  rw [P.portAtom_eq p hp]
  exact P.atom_mem _ hp

/-- A port of `Y` at a corresponding atom is the image of a port at that atom. -/
theorem exists_port_at {a : X.Atom} (ha : a ∈ BX) {p' : Y.Port}
    (hp' : Y.portAtom p' = P.atom a) : ∃ p, X.portAtom p = a ∧ P.port p = p' := by
  obtain ⟨p, hpX, rfl⟩ := P.port_surj p' (hp' ▸ P.atom_mem a ha)
  refine ⟨p, P.atom_inj _ hpX a ha ?_, rfl⟩
  rw [← P.portAtom_eq p hpX, hp']

/-- The non-fixed ports of corresponding atoms correspond. -/
theorem image_nonFixed {a : X.Atom} (ha : a ∈ BX) :
    (X.nonFixedPiecePortsIn SX BX a).image P.port = Y.nonFixedPiecePortsIn SY BY (P.atom a) := by
  ext p'
  rw [Finset.mem_image, mem_nonFixedPiecePortsIn]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hpa, hpF⟩ := (mem_nonFixedPiecePortsIn _ _ _ _ _).mp hp
    have hpB : X.portAtom p ∈ BX := hpa ▸ ha
    exact ⟨by rw [P.portAtom_eq p hpB, hpa], by rw [P.form_eq p hpB]; exact hpF⟩
  · rintro ⟨hpa, hpF⟩
    obtain ⟨p, hpa', rfl⟩ := P.exists_port_at ha hpa
    have hpB : X.portAtom p ∈ BX := hpa' ▸ ha
    exact ⟨p, (mem_nonFixedPiecePortsIn _ _ _ _ _).mpr
      ⟨hpa', by rw [← P.form_eq p hpB]; exact hpF⟩, rfl⟩

/-- The fixed ports of corresponding atoms correspond. -/
theorem image_fixed {a : X.Atom} (ha : a ∈ BX) :
    (X.fixedPiecePortsAt SX BX a).image P.port = Y.fixedPiecePortsAt SY BY (P.atom a) := by
  ext p'
  rw [Finset.mem_image, mem_fixedPiecePortsAt]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hpa, hpF⟩ := (mem_fixedPiecePortsAt _ _ _ _ _).mp hp
    have hpB : X.portAtom p ∈ BX := hpa ▸ ha
    exact ⟨by rw [P.portAtom_eq p hpB, hpa], by rw [P.form_eq p hpB]; exact hpF⟩
  · rintro ⟨hpa, hpF⟩
    obtain ⟨p, hpa', rfl⟩ := P.exists_port_at ha hpa
    have hpB : X.portAtom p ∈ BX := hpa' ▸ ha
    exact ⟨p, (mem_fixedPiecePortsAt _ _ _ _ _).mpr
      ⟨hpa', by rw [← P.form_eq p hpB]; exact hpF⟩, rfl⟩

theorem pieceDegree_eq {a : X.Atom} (ha : a ∈ BX) :
    Y.pieceDegree SY BY (P.atom a) = X.pieceDegree SX BX a := by
  unfold pieceDegree
  rw [← P.image_nonFixed ha, Finset.card_image_of_injOn]
  intro p hp q hq hpq
  have hpa := ((mem_nonFixedPiecePortsIn _ _ _ _ _).mp (Finset.mem_coe.mp hp)).1
  have hqa := ((mem_nonFixedPiecePortsIn _ _ _ _ _).mp (Finset.mem_coe.mp hq)).1
  exact P.port_inj p q (hpa ▸ ha) (hqa ▸ ha) hpq

theorem fixedSide_iff {a : X.Atom} (ha : a ∈ BX) (s : Side) :
    (∀ p' ∈ Y.fixedPiecePortsAt SY BY (P.atom a), Y.portSide p' = s) ↔
      ∀ p ∈ X.fixedPiecePortsAt SX BX a, X.portSide p = s := by
  rw [← P.image_fixed ha]
  constructor
  · intro hall p hp
    have hpa := ((mem_fixedPiecePortsAt _ _ _ _ _).mp hp).1
    rw [← P.portSide_eq p (hpa ▸ ha)]
    exact hall _ (Finset.mem_image_of_mem _ hp)
  · intro hall p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    have hpa := ((mem_fixedPiecePortsAt _ _ _ _ _).mp hp).1
    rw [P.portSide_eq p (hpa ▸ ha)]
    exact hall p hp

/-- **Definition 8.11(1) at one atom agrees.** -/
theorem pieceIsTwoAt_iff {a : X.Atom} (ha : a ∈ BX) :
    Y.PieceIsTwoAt SY BY (P.atom a) ↔ X.PieceIsTwoAt SX BX a := by
  rw [pieceIsTwoAt_iff_of_C (P.kindY _ (P.atom_mem a ha)), pieceIsTwoAt_iff_of_C (P.kindX a ha),
    P.pieceDegree_eq ha, P.fixedSide_iff ha .top, P.fixedSide_iff ha .bottom]

/-- One-atom piece states correspond. -/
theorem exists_singleton_iff (Q : X.Atom → Prop) (Q' : Y.Atom → Prop)
    (hQ : ∀ n ∈ BX, Q' (P.atom n) ↔ Q n) :
    (∃ n', BY = {n'} ∧ Q' n') ↔ ∃ n, BX = {n} ∧ Q n := by
  constructor
  · rintro ⟨n', hB, hQ'⟩
    obtain ⟨n, hn, rfl⟩ := P.atom_surj n' (hB ▸ Finset.mem_singleton_self n')
    refine ⟨n, ?_, (hQ n hn).mp hQ'⟩
    ext x
    rw [Finset.mem_singleton]
    constructor
    · intro hx
      have hxB := (Finset.ext_iff.mp hB (P.atom x)).mp (P.atom_mem x hx)
      rw [Finset.mem_singleton] at hxB
      exact P.atom_inj x hx n hn hxB
    · rintro rfl
      exact hn
  · rintro ⟨n, hB, hQn⟩
    have hn : n ∈ BX := hB ▸ Finset.mem_singleton_self n
    refine ⟨P.atom n, ?_, (hQ n hn).mpr hQn⟩
    ext y
    rw [Finset.mem_singleton]
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := P.atom_surj y hy
      rw [hB, Finset.mem_singleton] at ha
      rw [ha]
    · rintro rfl
      exact P.atom_mem n hn

/-- Two-atom piece states correspond. -/
theorem exists_pair_iff (Q : X.Atom → X.Atom → Prop) (Q' : Y.Atom → Y.Atom → Prop)
    (hQ : ∀ m ∈ BX, ∀ n ∈ BX, m ≠ n → (Q' (P.atom m) (P.atom n) ↔ Q m n)) :
    (∃ m' n', m' ≠ n' ∧ BY = {m', n'} ∧ Q' m' n') ↔ ∃ m n, m ≠ n ∧ BX = {m, n} ∧ Q m n := by
  constructor
  · rintro ⟨m', n', hmn', hB, hQ'⟩
    obtain ⟨m, hm, rfl⟩ := P.atom_surj m' (hB ▸ by simp)
    obtain ⟨n, hn, rfl⟩ := P.atom_surj n' (hB ▸ by simp)
    have hmn : m ≠ n := fun h => hmn' (h ▸ rfl)
    refine ⟨m, n, hmn, ?_, (hQ m hm n hn hmn).mp hQ'⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hxB := (Finset.ext_iff.mp hB (P.atom x)).mp (P.atom_mem x hx)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxB
      rcases hxB with h | h
      · exact Or.inl (P.atom_inj x hx m hm h)
      · exact Or.inr (P.atom_inj x hx n hn h)
    · rintro (rfl | rfl)
      · exact hm
      · exact hn
  · rintro ⟨m, n, hmn, hB, hQmn⟩
    have hm : m ∈ BX := hB ▸ by simp
    have hn : n ∈ BX := hB ▸ by simp
    refine ⟨P.atom m, P.atom n, fun h => hmn (P.atom_inj m hm n hn h), ?_,
      (hQ m hm n hn hmn).mpr hQmn⟩
    ext y
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := P.atom_surj y hy
      rw [hB] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact P.atom_mem m hm
      · exact P.atom_mem n hn

/-! ## The shapes of Definition 8.11 -/

theorem pieceIsTwo_iff : Y.PieceIsTwo SY BY ↔ X.PieceIsTwo SX BX :=
  P.exists_singleton_iff _ _ fun _ hn => P.pieceIsTwoAt_iff hn

theorem pieceIsThree_iff : Y.PieceIsThree SY BY ↔ X.PieceIsThree SX BX :=
  P.exists_singleton_iff _ _ fun _ hn => by rw [P.pieceDegree_eq hn]

theorem pieceIsFour_iff : Y.PieceIsFour SY BY ↔ X.PieceIsFour SX BX :=
  P.exists_singleton_iff _ _ fun _ hn => by rw [P.pieceDegree_eq hn]

/-- The bonds of the piece correspond. -/
theorem pieceBondBetween_iff {m n : X.Atom} (hm : m ∈ BX) (hn : n ∈ BX) :
    Y.PieceBondBetween SY BY (P.atom m) (P.atom n) ↔ X.PieceBondBetween SX BX m n := by
  constructor
  · rintro ⟨p', q', hp', hq', hpf, hqf, hps, hqs⟩
    obtain ⟨p, hpa, rfl⟩ := P.exists_port_at hm hp'
    obtain ⟨q, hqa, rfl⟩ := P.exists_port_at hn hq'
    have hpB : X.portAtom p ∈ BX := hpa ▸ hm
    have hqB : X.portAtom q ∈ BX := hqa ▸ hn
    refine ⟨p, q, hpa, hqa, ?_, ?_, (P.sees_iff p hpB n hn).mp hps,
      (P.sees_iff q hqB m hm).mp hqs⟩
    · rw [← P.form_eq p hpB]; exact hpf
    · rw [← P.form_eq q hqB]; exact hqf
  · rintro ⟨p, q, hpa, hqa, hpf, hqf, hps, hqs⟩
    have hpB : X.portAtom p ∈ BX := hpa ▸ hm
    have hqB : X.portAtom q ∈ BX := hqa ▸ hn
    refine ⟨P.port p, P.port q, by rw [P.portAtom_eq p hpB, hpa], by rw [P.portAtom_eq q hqB, hqa],
      by rw [P.form_eq p hpB]; exact hpf, by rw [P.form_eq q hqB]; exact hqf,
      (P.sees_iff p hpB n hn).mpr hps, (P.sees_iff q hqB m hm).mpr hqs⟩

theorem pieceIsThirtyThree_iff : Y.PieceIsThirtyThree SY BY ↔ X.PieceIsThirtyThree SX BX := by
  unfold PieceIsThirtyThree
  refine P.exists_pair_iff (fun m n => X.PieceBondBetween SX BX m n ∧
      X.pieceDegree SX BX m = 3 ∧ X.pieceDegree SX BX n = 3)
    (fun m n => Y.PieceBondBetween SY BY m n ∧
      Y.pieceDegree SY BY m = 3 ∧ Y.pieceDegree SY BY n = 3) ?_
  intro m hm n hn _
  rw [P.pieceBondBetween_iff hm hn, P.pieceDegree_eq hm, P.pieceDegree_eq hn]

theorem pieceIsFortyFour_iff : Y.PieceIsFortyFour SY BY ↔ X.PieceIsFortyFour SX BX := by
  unfold PieceIsFortyFour
  refine P.exists_pair_iff (fun m n => X.PieceBondBetween SX BX m n ∧
      X.pieceDegree SX BX m = 4 ∧ X.pieceDegree SX BX n = 4)
    (fun m n => Y.PieceBondBetween SY BY m n ∧
      Y.pieceDegree SY BY m = 4 ∧ Y.pieceDegree SY BY n = 4) ?_
  intro m hm n hn _
  rw [P.pieceBondBetween_iff hm hn, P.pieceDegree_eq hm, P.pieceDegree_eq hn]

/-- **The `{33A}` shape agrees** once the `{2}` clauses of the erased states,
which cut one atom off the pair, agree. -/
theorem pieceIsThirtyThreeA_iff
    (erase : ∀ m ∈ BX, ∀ n ∈ BX, m ≠ n →
      (Y.PieceIsTwoAt (SY.erase (P.atom m)) {P.atom n} (P.atom n) ↔
        X.PieceIsTwoAt (SX.erase m) {n} n)) :
    Y.PieceIsThirtyThreeA SY BY ↔ X.PieceIsThirtyThreeA SX BX := by
  unfold PieceIsThirtyThreeA
  rw [P.pieceIsThirtyThree_iff]
  exact and_congr_right fun _ => P.exists_pair_iff _ _ erase

theorem pieceIsThirtyThreeB_iff
    (erase : ∀ m ∈ BX, ∀ n ∈ BX, m ≠ n →
      (Y.PieceIsTwoAt (SY.erase (P.atom m)) {P.atom n} (P.atom n) ↔
        X.PieceIsTwoAt (SX.erase m) {n} n)) :
    Y.PieceIsThirtyThreeB SY BY ↔ X.PieceIsThirtyThreeB SX BX := by
  unfold PieceIsThirtyThreeB
  rw [P.pieceIsThirtyThree_iff, P.pieceIsThirtyThreeA_iff erase]

/-! ## Composition -/

/-- Correspondences of piece states compose. -/
def trans (Q : PieceMatch Y Z SY BY SZ BZ) : PieceMatch X Z SX BX SZ BZ where
  atom a := Q.atom (P.atom a)
  atom_inj a ha b hb h := P.atom_inj a ha b hb (Q.atom_inj _ (P.atom_mem a ha) _ (P.atom_mem b hb) h)
  atom_mem a ha := Q.atom_mem _ (P.atom_mem a ha)
  atom_surj z hz := by
    obtain ⟨y, hy, rfl⟩ := Q.atom_surj z hz
    obtain ⟨a, ha, rfl⟩ := P.atom_surj y hy
    exact ⟨a, ha, rfl⟩
  port p := Q.port (P.port p)
  port_inj p q hp hq h :=
    P.port_inj p q hp hq (Q.port_inj _ _ (P.portAtom_mem hp) (P.portAtom_mem hq) h)
  port_surj p'' hp'' := by
    obtain ⟨p', hp', rfl⟩ := Q.port_surj p'' hp''
    obtain ⟨p, hp, rfl⟩ := P.port_surj p' hp'
    exact ⟨p, hp, rfl⟩
  portAtom_eq p hp := by
    rw [Q.portAtom_eq _ (P.portAtom_mem hp), P.portAtom_eq p hp]
  portSide_eq p hp := by
    rw [Q.portSide_eq _ (P.portAtom_mem hp), P.portSide_eq p hp]
  kindX := P.kindX
  kindY := Q.kindY
  form_eq p hp := by
    rw [Q.form_eq _ (P.portAtom_mem hp), P.form_eq p hp]
  sees_iff p hp t ht := by
    rw [Q.sees_iff _ (P.portAtom_mem hp) _ (P.atom_mem t ht), P.sees_iff p hp t ht]

theorem trans_atom (Q : PieceMatch Y Z SY BY SZ BZ) (a : X.Atom) :
    (P.trans Q).atom a = Q.atom (P.atom a) := rfl

theorem trans_port (Q : PieceMatch Y Z SY BY SZ BZ) (p : X.Port) :
    (P.trans Q).port p = Q.port (P.port p) := rfl

/-- Re-index the target state along equalities. -/
def congrRight {SY' BY' : Finset Y.Atom} (hS : SY = SY') (hB : BY = BY') :
    PieceMatch X Y SX BX SY' BY' := hS ▸ hB ▸ P

theorem congrRight_atom {SY' BY' : Finset Y.Atom} (hS : SY = SY') (hB : BY = BY') :
    (P.congrRight hS hB).atom = P.atom := by
  subst hS hB
  rfl

theorem congrRight_port {SY' BY' : Finset Y.Atom} (hS : SY = SY') (hB : BY = BY') :
    (P.congrRight hS hB).port = P.port := by
  subst hS hB
  rfl

/-- The image of a one-atom state. -/
theorem image_singleton {n : X.Atom} (hB : BX = {n}) : BY = {P.atom n} := by
  have hn : n ∈ BX := hB ▸ Finset.mem_singleton_self n
  ext y
  rw [Finset.mem_singleton]
  constructor
  · intro hy
    obtain ⟨a, ha, rfl⟩ := P.atom_surj y hy
    rw [hB, Finset.mem_singleton] at ha
    rw [ha]
  · rintro rfl
    exact P.atom_mem n hn

/-- The image of a two-atom state. -/
theorem image_pair {m n : X.Atom} (hB : BX = {m, n}) : BY = {P.atom m, P.atom n} := by
  have hm : m ∈ BX := hB ▸ by simp
  have hn : n ∈ BX := hB ▸ by simp
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hy
    obtain ⟨a, ha, rfl⟩ := P.atom_surj y hy
    rw [hB] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact P.atom_mem m hm
    · exact P.atom_mem n hn

/-! ## Phases and the toy good `{33}` clauses -/

section Phase

variable {d : ℕ} (suppX : Set (Definition73AllEdgeRealAssociatedVariables d X))
  (suppY : Set (Definition73AllEdgeRealAssociatedVariables d Y))
  (Φ : Definition73AllEdgeRealAssociatedVariables d Y → Definition73AllEdgeRealAssociatedVariables d X)

/-- **A phase map for a piece correspondence**: it carries the support of `Y`
into the support of `X` and reads, at corresponding ports and atoms, the
same edge phases and atom times. -/
structure PhaseMatch : Prop where
  maps : ∀ z ∈ suppY, Φ z ∈ suppX
  phase : ∀ z p, X.portAtom p ∈ BX → (Φ z).1 (X.portEdge p) = z.1 (Y.portEdge (P.port p))
  time : ∀ z a, a ∈ BX → (Φ z).2 a = z.2 (P.atom a)

variable {P suppX suppY Φ}

/-- **The toy good `{33A}` clause passes along a correspondence**, the layer
alternative through a layer comparison. -/
theorem toyGoodThirtyThreeA (H : PhaseMatch P suppX suppY Φ)
    (erase : ∀ m ∈ BX, ∀ n ∈ BX, m ≠ n →
      (Y.PieceIsTwoAt (SY.erase (P.atom m)) {P.atom n} (P.atom n) ↔
        X.PieceIsTwoAt (SX.erase m) {n} n))
    (epsilon : ℝ) (layersX : LayerData X) (layersY : LayerData Y)
    (hlayer : ∀ m ∈ BX, ∀ n ∈ BX, layersX.atomLayer m ≠ layersX.atomLayer n →
      layersY.atomLayer (P.atom m) ≠ layersY.atomLayer (P.atom n))
    (good : X.ToyGoodThirtyThreeA layersX d epsilon suppX SX BX) :
    Y.ToyGoodThirtyThreeA layersY d epsilon suppY SY BY := by
  obtain ⟨h33A, m, n, hmn, hB, p, q, hp, hq, hcond⟩ := good
  have hm : m ∈ BX := hB ▸ by simp
  have hn : n ∈ BX := hB ▸ by simp
  have hpm := ((mem_fixedPiecePortsAt _ _ _ _ _).mp hp).1
  have hqn := ((mem_fixedPiecePortsAt _ _ _ _ _).mp hq).1
  have hpB : X.portAtom p ∈ BX := hpm ▸ hm
  have hqB : X.portAtom q ∈ BX := hqn ▸ hn
  refine ⟨(P.pieceIsThirtyThreeA_iff erase).mpr h33A, P.atom m, P.atom n,
    fun h => hmn (P.atom_inj m hm n hn h), P.image_pair hB, P.port p, P.port q,
    P.image_fixed hm ▸ Finset.mem_image_of_mem _ hp,
    P.image_fixed hn ▸ Finset.mem_image_of_mem _ hq, ?_⟩
  rcases hcond with hpos | hvel | htime | hlay
  · refine Or.inl fun z hz => ?_
    have h := hpos (Φ z) (H.maps z hz)
    rwa [H.phase z p hpB, H.phase z q hqB] at h
  · refine Or.inr (Or.inl fun z hz => ?_)
    have h := hvel (Φ z) (H.maps z hz)
    rwa [H.phase z p hpB, H.phase z q hqB] at h
  · refine Or.inr (Or.inr (Or.inl fun z hz => ?_))
    have h := htime (Φ z) (H.maps z hz)
    rwa [H.time z m hm, H.time z n hn] at h
  · exact Or.inr (Or.inr (Or.inr (hlayer m hm n hn hlay)))

omit P in
/-- Distinct ports of one atom have distinct edges in a path-well-formed,
acyclic incidence. -/
theorem portEdge_ne_of_ne {M : RawIncidence} (hpath : M.LinePathWellFormed)
    (hacyclic : M.ParentAcyclic) {p q : M.Port} (hpq : p ≠ q)
    (hatom : M.portAtom p = M.portAtom q) : M.portEdge p ≠ M.portEdge q := by
  intro hedge
  by_cases hside : M.portSide p = M.portSide q
  · exact hpq (M.eq_of_portEdge_eq_of_portSide_eq hpath hedge hside)
  · cases hform : M.edgeForm (M.portEdge p) with
    | bond =>
        exact M.portAtom_ne_of_bond_ports hacyclic hform hedge.symm (Ne.symm hside) hatom.symm
    | nonemptyEnd status =>
        exact hpq (M.nonemptyEnd_unique_port hpath hform rfl hedge.symm)
    | emptyEnd =>
        exact M.edgeForm_portEdge_ne_emptyEnd hpath p hform

/-- **The toy good `{33B}` clause passes along a correspondence.** -/
theorem toyGoodThirtyThreeB (H : PhaseMatch P suppX suppY Φ)
    (erase : ∀ m ∈ BX, ∀ n ∈ BX, m ≠ n →
      (Y.PieceIsTwoAt (SY.erase (P.atom m)) {P.atom n} (P.atom n) ↔
        X.PieceIsTwoAt (SX.erase m) {n} n))
    (hYpath : Y.LinePathWellFormed) (hYacyclic : Y.ParentAcyclic) (epsilon : ℝ)
    (good : X.ToyGoodThirtyThreeB d epsilon suppX SX BX) :
    Y.ToyGoodThirtyThreeB d epsilon suppY SY BY := by
  obtain ⟨h33B, m, n, hmn, hB, _, _, a, haB, p, q, hpa, hqa, hpq, ⟨sp, hsp⟩, ⟨sq, hsq⟩,
    hvel, htime⟩ := good
  have hm : m ∈ BX := hB ▸ by simp
  have hn : n ∈ BX := hB ▸ by simp
  have hpB : X.portAtom p ∈ BX := hpa ▸ haB
  have hqB : X.portAtom q ∈ BX := hqa ▸ haB
  have hpq' : p ≠ q := fun h => hpq (h ▸ rfl)
  refine ⟨(P.pieceIsThirtyThreeB_iff erase).mpr h33B, P.atom m, P.atom n,
    fun h => hmn (P.atom_inj m hm n hn h), P.image_pair hB,
    P.kindY _ (P.atom_mem m hm), P.kindY _ (P.atom_mem n hn), P.atom a, P.atom_mem a haB,
    P.port p, P.port q, by rw [P.portAtom_eq p hpB, hpa], by rw [P.portAtom_eq q hqB, hqa], ?_,
    ⟨sp, by rw [P.form_eq p hpB]; exact hsp⟩, ⟨sq, by rw [P.form_eq q hqB]; exact hsq⟩,
    fun z hz => ?_, fun z hz => ?_⟩
  · apply portEdge_ne_of_ne hYpath hYacyclic
    · exact fun h => hpq' (P.port_inj p q hpB hqB h)
    · rw [P.portAtom_eq p hpB, P.portAtom_eq q hqB, hpa, hqa]
  · have h := hvel (Φ z) (H.maps z hz)
    rwa [H.phase z p hpB, H.phase z q hqB] at h
  · have h := htime (Φ z) (H.maps z hz)
    rwa [H.time z m hm, H.time z n hn] at h

end Phase

end PieceMatch

end
end Boltzmann.Estimates.Section15QuantitativeTree
