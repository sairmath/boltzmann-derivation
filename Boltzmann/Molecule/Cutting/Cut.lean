module

public import Boltzmann.Molecule.Cutting.SegmentOrder

/-!
# Definition 8.3: cutting a subset as free (and its complement as fixed)

Locked source: arXiv:2408.07818v3, Definition 8.3, printed page 68:

> "Let `M` be a regular molecule and `A ⊆ M` be a set of atoms.  The operation
> of cutting `A` as free (resp. `M\A` as fixed) turns `M` into a new molecule
> `M′` which is the disjoint union of two molecules, i.e. `M′ = M1 ⊔ M2`. ...
> (1) The atom sets of `M1` and `M2` are `A` and `M\A` respectively.  If `M`
> contains only C-atoms (so each maximal ov-segment is just a bond), then we
> simply break each bond `e` between an atom in `A` and an atom in `M\A`, by
> removing it and drawing a free end `e1` (resp. fixed end `e2`) at the
> corresponding atom in `A` (resp. `M\A`).
> (2) Now, suppose `M` contains O-atoms.  For each maximal ov-segment `σ` that
> contains an atom in `A` and an atom in `M\A` (other maximal ov-segments are
> not affected), let the highest and lowest atoms of `σ` be `n+` and `n−`, and
> let `(p1, ..., ps)` be the atoms in `A ∩ σ` (ordered high to low).  Then ...
>   (a) First remove every bond in `σ`.  Then, for `1 ≤ j ≤ s − 1`, draw a bond
>       between `pj` and `pj+1`.  Then, if `p1 ≠ n+`, draw a top free end at
>       `p1`; if `ps ≠ n−`, draw a bottom free end at `ps`.  Let `M1` be formed
>       by atoms in `A` and these edges (constructed from different `σ`).
>   (b) Next, if `n+ ∈ σ\A`, draw a bottom fixed end at `n+`; if `n− ∈ σ\A`,
>       draw a top fixed end at `n−`.  Then, for any `n± ≠ n ∈ σ\A`, draw a
>       simple pair at `n` consisting of a free and and a (serial) fixed end.
>       Let `M2` be formed by atoms in `M\A` and these edges (constructed from
>       different `σ`)."

## The representation used here

Cutting never creates, destroys or moves an atom, a port, a local side, or a
particle line: it only changes which edge form each port carries, and which
ports are joined into a bond.  This module therefore represents a cut state by
the **surviving atom set** together with the induced port decoration, which is
exactly the data Definition 8.3 produces:

* every atom, port, side and particle-line owner of `M` is retained verbatim;
* `portForm` gives the edge form that a port carries in the cut state;
* `piecePortForm` gives the edge form that a port carries in the piece that is
  cut off as free.

That this is a faithful reading of Definition 8.3 rests on the following two
observations, both proved in the companion modules.

*The remaining state depends only on the surviving atom set.*  A maximal
ov-segment `σ` that is affected by a cut is destroyed on the fixed side: by
Definition 8.3(2b) every atom of `σ\A` carries only ends afterwards, so `σ`
never reconnects, and the resulting one-atom classes can never be affected by
any later cut.  Consequently an original segment is intact in a state exactly
when all of its atoms survive, which is what `SegmentIntact` records.

*Every atom of `σ\A` loses exactly one unit of degree.*  A C-atom of `σ` is an
endpoint `n±` of `σ` and carries a single `σ`-port, which becomes a fixed end
(bottom at `n+`, top at `n−`: both are recovered by `portForm` because the port
side already records which endpoint it is).  An interior atom of `σ` is an
O-atom carrying two serial `σ`-ports, which become the simple pair of
Definition 8.3(2b).

Clause (2b) does not say which of the two serial ports of an interior O-atom
carries the fixed end of the simple pair; Remark 8.7 explains that the choice is
immaterial, since the pair is detached from the rest of the molecule.  The
canonical choice made here puts the fixed end on the bottom port.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The atoms of a maximal ov-segment -/

/-- The atoms incident to the maximal ov-segment through an edge. -/
noncomputable def segmentAtoms (M : RawIncidence) (e : M.Edge) :
    Finset M.Atom := by
  classical
  exact M.atomFinset.filter fun a =>
    ∃ p : M.Port, M.portAtom p = a ∧ M.SameMaximalOvSegment e (M.portEdge p)

theorem mem_segmentAtoms (M : RawIncidence) (e : M.Edge) (a : M.Atom) :
    a ∈ M.segmentAtoms e ↔
      ∃ p : M.Port, M.portAtom p = a ∧
        M.SameMaximalOvSegment e (M.portEdge p) := by
  classical
  simp [segmentAtoms, atomFinset]

/-- The atom of any port of any edge of a segment lies in that segment. -/
theorem portAtom_mem_segmentAtoms (M : RawIncidence) (p : M.Port) :
    M.portAtom p ∈ M.segmentAtoms (M.portEdge p) :=
  (M.mem_segmentAtoms _ _).mpr ⟨p, rfl, M.sameMaximalOvSegment_refl _⟩

/-- The atom set of a maximal ov-segment depends only on the segment. -/
theorem segmentAtoms_congr (M : RawIncidence) {e f : M.Edge}
    (h : M.SameMaximalOvSegment e f) : M.segmentAtoms e = M.segmentAtoms f := by
  classical
  ext a
  simp only [mem_segmentAtoms]
  constructor
  · rintro ⟨p, hp, hseg⟩
    exact ⟨p, hp, (M.sameMaximalOvSegment_symm h).trans hseg⟩
  · rintro ⟨p, hp, hseg⟩
    exact ⟨p, hp, h.trans hseg⟩

/-- A port of an edge in the segment of `e` has its atom in the segment of
`e`. -/
theorem portAtom_mem_segmentAtoms_of_sameMaximalOvSegment (M : RawIncidence)
    {e : M.Edge} {p : M.Port} (h : M.SameMaximalOvSegment e (M.portEdge p)) :
    M.portAtom p ∈ M.segmentAtoms e := by
  rw [M.segmentAtoms_congr h]
  exact M.portAtom_mem_segmentAtoms p

/-! ## Cut states -/

/-- A maximal ov-segment is intact in a state when all of its atoms survive.

Definition 8.3(2) affects exactly the maximal ov-segments that contain an atom
of the cut set and an atom outside it, and destroys every such segment on the
fixed side; a segment therefore survives a cut sequence precisely while all of
its atoms survive. -/
def SegmentIntact (M : RawIncidence) (S : Finset M.Atom) (e : M.Edge) : Prop :=
  M.segmentAtoms e ⊆ S

theorem segmentIntact_univ (M : RawIncidence) (e : M.Edge) :
    M.SegmentIntact Finset.univ e := fun _ _ => Finset.mem_univ _

theorem SegmentIntact.mono {S T : Finset M.Atom} {e : M.Edge}
    (h : M.SegmentIntact S e) (hsub : S ⊆ T) : M.SegmentIntact T e :=
  fun _ ha => hsub (h ha)

theorem segmentIntact_congr (M : RawIncidence) (S : Finset M.Atom)
    {e f : M.Edge} (h : M.SameMaximalOvSegment e f) :
    M.SegmentIntact S e ↔ M.SegmentIntact S f := by
  unfold SegmentIntact
  rw [M.segmentAtoms_congr h]

/-- **Definition 8.3(2b).**  The edge form carried by a port after the atoms
outside `S` have been cut away as fixed.

An intact segment is untouched.  On a broken segment the port carries an end:
a fixed end at a C-atom (bottom at the highest atom `n+`, top at the lowest
atom `n−`, both recorded by the port side), and the canonical simple pair at an
interior O-atom, whose fixed end is placed on the bottom port. -/
noncomputable def portForm (M : RawIncidence) (S : Finset M.Atom)
    (p : M.Port) : EdgeForm := by
  classical
  exact
    if M.SegmentIntact S (M.portEdge p) then M.edgeForm (M.portEdge p)
    else if M.atomKind (M.portAtom p) = .C then .nonemptyEnd .fixed
    else if M.portSide p = .bottom then .nonemptyEnd .fixed
    else .nonemptyEnd .free

theorem portForm_of_intact (M : RawIncidence) {S : Finset M.Atom} {p : M.Port}
    (h : M.SegmentIntact S (M.portEdge p)) :
    M.portForm S p = M.edgeForm (M.portEdge p) := by
  classical
  simp [portForm, h]

@[simp] theorem portForm_univ (M : RawIncidence) (p : M.Port) :
    M.portForm Finset.univ p = M.edgeForm (M.portEdge p) :=
  M.portForm_of_intact (M.segmentIntact_univ _)

theorem portForm_of_broken_cAtom (M : RawIncidence) {S : Finset M.Atom}
    {p : M.Port} (h : ¬ M.SegmentIntact S (M.portEdge p))
    (hC : M.atomKind (M.portAtom p) = .C) :
    M.portForm S p = .nonemptyEnd .fixed := by
  classical
  simp [portForm, h, hC]

theorem portForm_of_broken_oAtom_bottom (M : RawIncidence) {S : Finset M.Atom}
    {p : M.Port} (h : ¬ M.SegmentIntact S (M.portEdge p))
    (hO : M.atomKind (M.portAtom p) = .O) (hside : M.portSide p = .bottom) :
    M.portForm S p = .nonemptyEnd .fixed := by
  classical
  have hC : ¬ M.atomKind (M.portAtom p) = .C := by
    rw [hO]; exact fun hEq => AtomKind.noConfusion hEq
  simp [portForm, h, hC, hside]

theorem portForm_of_broken_oAtom_top (M : RawIncidence) {S : Finset M.Atom}
    {p : M.Port} (h : ¬ M.SegmentIntact S (M.portEdge p))
    (hO : M.atomKind (M.portAtom p) = .O) (hside : M.portSide p = .top) :
    M.portForm S p = .nonemptyEnd .free := by
  classical
  have hC : ¬ M.atomKind (M.portAtom p) = .C := by
    rw [hO]; exact fun hEq => AtomKind.noConfusion hEq
  have hside' : ¬ M.portSide p = .bottom := by
    rw [hside]; exact fun hEq => Side.noConfusion hEq
  simp [portForm, h, hC, hside']

/-- On a broken segment every port carries a nonempty end. -/
theorem portForm_of_broken (M : RawIncidence) {S : Finset M.Atom} {p : M.Port}
    (h : ¬ M.SegmentIntact S (M.portEdge p)) :
    M.portForm S p = .nonemptyEnd .fixed ∨
      M.portForm S p = .nonemptyEnd .free := by
  classical
  by_cases hC : M.atomKind (M.portAtom p) = .C
  · exact Or.inl (M.portForm_of_broken_cAtom h hC)
  · by_cases hside : M.portSide p = .bottom
    · left; simp [portForm, h, hC, hside]
    · right; simp [portForm, h, hC, hside]

/-! ## Degree in a cut state -/

/-- The ports of an atom that do not carry a fixed end in the given state. -/
noncomputable def nonFixedPortsIn (M : RawIncidence) (S : Finset M.Atom)
    (a : M.Atom) : Finset M.Port := by
  classical
  exact (M.portsAtAtom a).filter fun p => M.portForm S p ≠ .nonemptyEnd .fixed

theorem mem_nonFixedPortsIn (M : RawIncidence) (S : Finset M.Atom)
    (a : M.Atom) (p : M.Port) :
    p ∈ M.nonFixedPortsIn S a ↔
      M.portAtom p = a ∧ M.portForm S p ≠ .nonemptyEnd .fixed := by
  classical
  simp [nonFixedPortsIn]

/-- **Definition 8.1(2) in a cut state.**  The degree of a surviving atom. -/
noncomputable def degreeIn (M : RawIncidence) (S : Finset M.Atom)
    (a : M.Atom) : ℕ :=
  (M.nonFixedPortsIn S a).card

/-! ## Reading an ov-segment outward from a port -/

/-- The atoms that a port sees along its own maximal ov-segment, looking
outward: downward from a bottom port and upward from a top port.

This is the choice-free form of the order used in Definition 8.3(2a) to decide
whether the next atom of the cut set exists in a given direction. -/
def SeesAtom (M : RawIncidence) (p : M.Port) (target : M.Atom) : Prop :=
  (M.portSide p = .bottom ∧ ∃ low : M.Edge,
      M.EdgeAtAtomOnSide target .top low ∧
      Relation.ReflTransGen M.OSerialNext low (M.portEdge p)) ∨
    (M.portSide p = .top ∧ ∃ high : M.Edge,
      M.EdgeAtAtomOnSide target .bottom high ∧
      Relation.ReflTransGen M.OSerialNext (M.portEdge p) high)

/-- Every atom seen from a port lies on that port's maximal ov-segment. -/
theorem mem_segmentAtoms_of_seesAtom (M : RawIncidence) {p : M.Port}
    {target : M.Atom} (h : M.SeesAtom p target) :
    target ∈ M.segmentAtoms (M.portEdge p) := by
  classical
  rcases h with ⟨_, low, hlow, hchain⟩ | ⟨_, high, hhigh, hchain⟩
  · obtain ⟨q, hq, _, hqedge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hlow
    refine (M.mem_segmentAtoms _ _).mpr ⟨q, hq, ?_⟩
    rw [hqedge]
    refine M.sameMaximalOvSegment_symm ?_
    exact Relation.ReflTransGen.mono (fun _ _ hstep => Or.inl hstep) _ _ hchain
  · obtain ⟨q, hq, _, hqedge⟩ := (M.edgeAtAtomOnSide_iff _ _ _).mp hhigh
    refine (M.mem_segmentAtoms _ _).mpr ⟨q, hq, ?_⟩
    rw [hqedge]
    exact Relation.ReflTransGen.mono (fun _ _ hstep => Or.inl hstep) _ _ hchain

/-! ## Definition 8.3(2a): the piece cut off as free -/

/-- **Definition 8.3(2a).**  The edge form carried by a port of an atom of `A`
in the piece that `A` contributes when it is cut as free out of the state `S`.

Segments already broken in `S` are untouched, and so are segments entirely
inside `A`.  On an affected segment the port carries a bond when the cut set
continues along the segment in that port's direction, and a free end
otherwise; this is exactly the rule "for `1 ≤ j ≤ s − 1`, draw a bond between
`pj` and `pj+1`; ... if `p1 ≠ n+`, draw a top free end at `p1`; if `ps ≠ n−`,
draw a bottom free end at `ps`". -/
noncomputable def piecePortForm (M : RawIncidence) (S A : Finset M.Atom)
    (p : M.Port) : EdgeForm := by
  classical
  letI : Decidable (∃ target ∈ A, target ≠ M.portAtom p ∧ M.SeesAtom p target) :=
    Classical.dec _
  exact
    if ¬ M.SegmentIntact S (M.portEdge p) then M.portForm S p
    else if M.SegmentIntact A (M.portEdge p) then M.edgeForm (M.portEdge p)
    else if ∃ target ∈ A, target ≠ M.portAtom p ∧ M.SeesAtom p target then
      .bond
    else .nonemptyEnd .free

theorem piecePortForm_of_broken (M : RawIncidence) {S A : Finset M.Atom}
    {p : M.Port} (h : ¬ M.SegmentIntact S (M.portEdge p)) :
    M.piecePortForm S A p = M.portForm S p := by
  classical
  simp [piecePortForm, h]

theorem piecePortForm_of_inside (M : RawIncidence) {S A : Finset M.Atom}
    {p : M.Port} (hS : M.SegmentIntact S (M.portEdge p))
    (hA : M.SegmentIntact A (M.portEdge p)) :
    M.piecePortForm S A p = M.edgeForm (M.portEdge p) := by
  classical
  simp [piecePortForm, hS, hA]

theorem piecePortForm_eq_bond (M : RawIncidence) {S A : Finset M.Atom}
    {p : M.Port} (hS : M.SegmentIntact S (M.portEdge p))
    (hA : ¬ M.SegmentIntact A (M.portEdge p))
    (hnext : ∃ target ∈ A, target ≠ M.portAtom p ∧ M.SeesAtom p target) :
    M.piecePortForm S A p = .bond := by
  classical
  simp [piecePortForm, hS, hA, hnext]

theorem piecePortForm_eq_free (M : RawIncidence) {S A : Finset M.Atom}
    {p : M.Port} (hS : M.SegmentIntact S (M.portEdge p))
    (hA : ¬ M.SegmentIntact A (M.portEdge p))
    (hnext : ¬ ∃ target ∈ A, target ≠ M.portAtom p ∧ M.SeesAtom p target) :
    M.piecePortForm S A p = .nonemptyEnd .free := by
  classical
  simp [piecePortForm, hS, hA, hnext]

/-- On an affected segment the piece never carries a fixed end: this is the
half of Definition 8.3 that says the free side gains no fixed end. -/
theorem piecePortForm_ne_fixed_of_affected (M : RawIncidence)
    {S A : Finset M.Atom} {p : M.Port}
    (hS : M.SegmentIntact S (M.portEdge p))
    (hA : ¬ M.SegmentIntact A (M.portEdge p)) :
    M.piecePortForm S A p ≠ .nonemptyEnd .fixed := by
  classical
  by_cases hnext : ∃ target ∈ A, target ≠ M.portAtom p ∧ M.SeesAtom p target
  · rw [M.piecePortForm_eq_bond hS hA hnext]
    exact fun h => EdgeForm.noConfusion h
  · rw [M.piecePortForm_eq_free hS hA hnext]
    intro h
    exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj h)

/-- The ports of an atom that do not carry a fixed end in a cut-off piece. -/
noncomputable def nonFixedPiecePortsIn (M : RawIncidence) (S A : Finset M.Atom)
    (a : M.Atom) : Finset M.Port := by
  classical
  exact (M.portsAtAtom a).filter fun p =>
    M.piecePortForm S A p ≠ .nonemptyEnd .fixed

theorem mem_nonFixedPiecePortsIn (M : RawIncidence) (S A : Finset M.Atom)
    (a : M.Atom) (p : M.Port) :
    p ∈ M.nonFixedPiecePortsIn S A a ↔
      M.portAtom p = a ∧ M.piecePortForm S A p ≠ .nonemptyEnd .fixed := by
  classical
  simp [nonFixedPiecePortsIn]

/-- The degree of an atom inside the piece cut off as free. -/
noncomputable def pieceDegree (M : RawIncidence) (S A : Finset M.Atom)
    (a : M.Atom) : ℕ :=
  (M.nonFixedPiecePortsIn S A a).card

end RawIncidence

end Boltzmann.Molecule
