module

public import Boltzmann.Molecule.Cutting.CutEffect

/-!
# Lemma 8.5: regularity is preserved by cutting

Locked source: arXiv:2408.07818v3, Lemma 8.5, printed page 69:

> "Regularity is preserved after deleting an O-atom or cutting a subset `A` as
> fixed or free."

and its proof, printed page 70:

> "Simply note that, the forbidden configuration, where a fixed end at an
> O-atom is serial with another fixed end or a bond, cannot be constructed in
> the deleting or cutting process."

Both halves are proved here for cutting: the state that survives a cut is
regular (`isRegularIn`), and so is the piece that is cut off as free
(`isRegularInPiece`).  The argument is the one the paper gives: on a segment
that the cut destroys, the two serial ports of an O-atom receive the simple
pair of Definition 8.3(2b), and on a segment the cut leaves alone the original
regularity of `M` is inherited verbatim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Serial partners exist at every incidence -/

/-- Every bottom-side incidence has a serial partner above it. -/
theorem exists_serialAt_upper (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {atom : M.Atom} {edge : M.Edge}
    (hbottom : M.EdgeAtAtomOnSide atom .bottom edge) :
    ∃ upper : M.Edge, M.SerialAt atom edge upper := by
  classical
  let line : M.Line := M.lineOfEdge edge
  have hbot : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro hempty
    have hmem : edge ∈ M.edgesOfLine line :=
      (M.mem_edgesOfLine line edge).mpr rfl
    rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty] at hmem
    have heq : edge = (hpath.lineEnds.bottomEndOf line).1 := by simpa using hmem
    rw [heq] at hbottom
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hempty atom .bottom hbottom
  obtain ⟨htop, start, walk, _, _, hedges⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd line hbot
  have hedgeMem : edge ∈ walk.edges := by
    have hmem : edge ∈ walk.edges.toFinset := by
      rw [hedges, M.mem_edgesOfLine]
    simpa using hmem
  rcases hpath.exists_transition_or_eq_top_of_bottom_incidence walk hedgeMem
      hbottom with ⟨upper, hupper⟩ | hEq
  · exact ⟨upper, walk.serialAt_of_mem_transitions hupper⟩
  · exfalso
    rw [hEq] at hbottom
    exact hpath.not_edgeAtAtomOnSide_bottom_of_topEnd
      (hpath.lineEnds.topEndOf line).2 htop atom hbottom

/-- Every top-side incidence has a serial partner below it. -/
theorem exists_serialAt_lower (M : RawIncidence) (hpath : M.LinePathWellFormed)
    {atom : M.Atom} {edge : M.Edge}
    (htopSide : M.EdgeAtAtomOnSide atom .top edge) :
    ∃ lower : M.Edge, M.SerialAt atom lower edge := by
  classical
  let line : M.Line := M.lineOfEdge edge
  have hbot : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro hempty
    have hmem : edge ∈ M.edgesOfLine line :=
      (M.mem_edgesOfLine line edge).mpr rfl
    rw [hpath.edgesOfLine_eq_singleton_of_bottom_emptyEnd line hempty] at hmem
    have heq : edge = (hpath.lineEnds.bottomEndOf line).1 := by simpa using hmem
    rw [heq] at htopSide
    exact hpath.not_edgeAtAtomOnSide_of_emptyEnd hempty atom .top htopSide
  obtain ⟨htop, start, walk, _, _, hedges⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd line hbot
  have hedgeMem : edge ∈ walk.edges := by
    have hmem : edge ∈ walk.edges.toFinset := by
      rw [hedges, M.mem_edgesOfLine]
    simpa using hmem
  rcases hpath.eq_incoming_or_exists_transition_of_top_incidence walk hedgeMem
      htopSide with hEq | ⟨lower, hlower⟩
  · exfalso
    rw [hEq] at htopSide
    exact hpath.not_edgeAtAtomOnSide_top_of_bottomEnd
      (hpath.lineEnds.bottomEndOf line).2 hbot atom htopSide
  · exact ⟨lower, walk.serialAt_of_mem_transitions hlower⟩

/-! ## Serial ports -/

/-- Two ports of one atom are serial when they lie on opposite sides and carry
the same particle line.  Cutting preserves atoms, ports, sides and particle
lines, so this relation is the same in every cut state. -/
def SerialPortsAt (M : RawIncidence) (p q : M.Port) : Prop :=
  M.portAtom p = M.portAtom q ∧ M.portSide p ≠ M.portSide q ∧
    M.lineOfEdge (M.portEdge p) = M.lineOfEdge (M.portEdge q)

/-- The port realising a bottom incidence at an atom. -/
theorem exists_port_of_edgeAtAtomOnSide (M : RawIncidence) {atom : M.Atom}
    {side : Side} {edge : M.Edge} (h : M.EdgeAtAtomOnSide atom side edge) :
    ∃ p : M.Port, M.portAtom p = atom ∧ M.portSide p = side ∧
      M.portEdge p = edge :=
  (M.edgeAtAtomOnSide_iff atom side edge).mp h

/-- The two edges of a serial passage through an O-atom lie on one maximal
ov-segment. -/
theorem sameMaximalOvSegment_of_serialAt_oAtom (M : RawIncidence)
    {atom : M.Atom} (hO : M.atomKind atom = .O) {lower upper : M.Edge}
    (h : M.SerialAt atom lower upper) :
    M.SameMaximalOvSegment lower upper :=
  M.sameMaximalOvSegment_of_oSerialNext ⟨atom, hO, h⟩

/-- Serial ports at an O-atom carry edges of one maximal ov-segment. -/
theorem sameMaximalOvSegment_of_serialPortsAt (M : RawIncidence) {p q : M.Port}
    (hO : M.atomKind (M.portAtom p) = .O) (h : M.SerialPortsAt p q) :
    M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) := by
  obtain ⟨hatom, hside, hline⟩ := h
  cases hp : M.portSide p with
  | bottom =>
      have hq : M.portSide q = .top := by
        cases hq' : M.portSide q with
        | bottom => exact absurd (hp.trans hq'.symm) hside
        | top => rfl
      refine M.sameMaximalOvSegment_of_serialAt_oAtom hO
        (lower := M.portEdge p) (upper := M.portEdge q) ⟨?_, ?_, hline⟩
      · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hp, rfl⟩
      · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hatom.symm, hq, rfl⟩
  | top =>
      have hq : M.portSide q = .bottom := by
        cases hq' : M.portSide q with
        | bottom => rfl
        | top => exact absurd (hp.trans hq'.symm) hside
      refine M.sameMaximalOvSegment_symm
        (M.sameMaximalOvSegment_of_serialAt_oAtom hO
          (lower := M.portEdge q) (upper := M.portEdge p) ⟨?_, ?_, hline.symm⟩)
      · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨q, hatom.symm, hq, rfl⟩
      · exact (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hp, rfl⟩

/-! ## Definition 8.2 in a cut state -/

/-- **Definition 8.2 in a cut state.**  Every fixed end at a surviving O-atom
is serial with a free end there. -/
def IsRegularIn (M : RawIncidence) (S : Finset M.Atom) : Prop :=
  ∀ p : M.Port, M.portAtom p ∈ S → M.atomKind (M.portAtom p) = .O →
    M.portForm S p = .nonemptyEnd .fixed →
      ∃ q : M.Port, M.SerialPortsAt p q ∧
        M.portForm S q = .nonemptyEnd .free

/-- **Lemma 8.5, cut-as-fixed half.**  The state that survives any cut of a
regular molecule is regular. -/
theorem isRegularIn (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) (S : Finset M.Atom) : M.IsRegularIn S := by
  classical
  intro p _ hO hfix
  by_cases hintact : M.SegmentIntact S (M.portEdge p)
  · -- untouched segment: the original simple pair survives
    rw [M.portForm_of_intact hintact] at hfix
    have hfixedAt : M.IsFixedEndAt (M.portAtom p) (M.portEdge p) :=
      ⟨(M.mem_edgesAtAtom _ _).mpr ⟨p, rfl, rfl⟩, hfix⟩
    obtain ⟨f, _, hfree, hpair⟩ := hreg (M.portAtom p) hO _ hfixedAt
    rcases hpair with hs | hs
    · -- the fixed end is below, the free end above
      obtain ⟨q, hqatom, hqside, hqedge⟩ :=
        M.exists_port_of_edgeAtAtomOnSide hs.2.1
      obtain ⟨p', _, hp'side, hp'edge⟩ :=
        M.exists_port_of_edgeAtAtomOnSide hs.1
      have hp' : p' = p := M.nonemptyEnd_unique_port hpath hfix hp'edge rfl
      have hpside : M.portSide p = .bottom := hp' ▸ hp'side
      have hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) := by
        rw [hqedge]
        exact M.sameMaximalOvSegment_of_serialAt_oAtom hO hs
      refine ⟨q, ⟨hqatom.symm, ?_, ?_⟩, ?_⟩
      · rw [hpside, hqside]; exact fun hEq => Side.noConfusion hEq
      · rw [hqedge]; exact hs.2.2
      · rw [M.portForm_of_intact ((M.segmentIntact_congr S hsame).mp hintact),
          hqedge]
        exact hfree
    · -- the fixed end is above, the free end below
      obtain ⟨q, hqatom, hqside, hqedge⟩ :=
        M.exists_port_of_edgeAtAtomOnSide hs.1
      obtain ⟨p', _, hp'side, hp'edge⟩ :=
        M.exists_port_of_edgeAtAtomOnSide hs.2.1
      have hp' : p' = p := M.nonemptyEnd_unique_port hpath hfix hp'edge rfl
      have hpside : M.portSide p = .top := hp' ▸ hp'side
      have hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) := by
        rw [hqedge]
        exact M.sameMaximalOvSegment_symm
          (M.sameMaximalOvSegment_of_serialAt_oAtom hO hs)
      refine ⟨q, ⟨hqatom.symm, ?_, ?_⟩, ?_⟩
      · rw [hpside, hqside]; exact fun hEq => Side.noConfusion hEq
      · rw [hqedge]; exact hs.2.2.symm
      · rw [M.portForm_of_intact ((M.segmentIntact_congr S hsame).mp hintact),
          hqedge]
        exact hfree
  · -- destroyed segment: Definition 8.3(2b) draws the simple pair
    have hside : M.portSide p = .bottom := by
      by_contra hne
      have htop : M.portSide p = .top := by
        cases hs : M.portSide p with
        | bottom => exact absurd hs hne
        | top => rfl
      rw [M.portForm_of_broken_oAtom_top hintact hO htop] at hfix
      exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj hfix)
    have hincidence : M.EdgeAtAtomOnSide (M.portAtom p) .bottom (M.portEdge p) :=
      (M.edgeAtAtomOnSide_iff _ _ _).mpr ⟨p, rfl, hside, rfl⟩
    obtain ⟨upper, hserial⟩ := M.exists_serialAt_upper hpath hincidence
    obtain ⟨q, hqatom, hqside, hqedge⟩ :=
      M.exists_port_of_edgeAtAtomOnSide hserial.2.1
    have hsame : M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q) := by
      rw [hqedge]
      exact M.sameMaximalOvSegment_of_serialAt_oAtom hO hserial
    have hbrokenq : ¬ M.SegmentIntact S (M.portEdge q) := by
      intro hq
      exact hintact ((M.segmentIntact_congr S hsame).mpr hq)
    refine ⟨q, ⟨hqatom.symm, ?_, ?_⟩, ?_⟩
    · rw [hside, hqside]; exact fun hEq => Side.noConfusion hEq
    · rw [hqedge]; exact hserial.2.2
    · exact M.portForm_of_broken_oAtom_top hbrokenq (hqatom ▸ hO) hqside

/-- **Definition 8.2 in a cut-off piece.** -/
def IsRegularInPiece (M : RawIncidence) (S A : Finset M.Atom) : Prop :=
  ∀ p : M.Port, M.portAtom p ∈ A → M.atomKind (M.portAtom p) = .O →
    M.piecePortForm S A p = .nonemptyEnd .fixed →
      ∃ q : M.Port, M.SerialPortsAt p q ∧
        M.piecePortForm S A q = .nonemptyEnd .free

/-- **Lemma 8.5, cut-as-free half.**  The piece cut off as free out of a regular
state is regular. -/
theorem isRegularInPiece (M : RawIncidence) (hpath : M.LinePathWellFormed)
    (hreg : M.IsRegular) (S A : Finset M.Atom) (hAS : A ⊆ S) :
    M.IsRegularInPiece S A := by
  classical
  intro p hpA hO hfix
  by_cases hS : M.SegmentIntact S (M.portEdge p)
  · by_cases hA : M.SegmentIntact A (M.portEdge p)
    · -- the segment lies entirely inside the piece: nothing changed
      rw [M.piecePortForm_of_inside hS hA] at hfix
      obtain ⟨q, hserial, hfree⟩ :=
        M.isRegularIn hpath hreg A p hpA hO
          (by rw [M.portForm_of_intact hA]; exact hfix)
      refine ⟨q, hserial, ?_⟩
      have hsame := M.sameMaximalOvSegment_of_serialPortsAt hO hserial
      have hAq : M.SegmentIntact A (M.portEdge q) :=
        (M.segmentIntact_congr A hsame).mp hA
      rw [M.piecePortForm_of_inside (hAq.mono hAS) hAq,
        ← M.portForm_of_intact hAq]
      exact hfree
    · exact absurd hfix (M.piecePortForm_ne_fixed_of_affected hS hA)
  · -- the segment was already destroyed before this cut
    rw [M.piecePortForm_of_broken hS] at hfix
    obtain ⟨q, hserial, hfree⟩ :=
      M.isRegularIn hpath hreg S p (hAS hpA) hO hfix
    refine ⟨q, hserial, ?_⟩
    have hsame := M.sameMaximalOvSegment_of_serialPortsAt hO hserial
    have hSq : ¬ M.SegmentIntact S (M.portEdge q) := fun hq =>
      hS ((M.segmentIntact_congr S hsame).mpr hq)
    rw [M.piecePortForm_of_broken hSq]
    exact hfree

end RawIncidence

end Boltzmann.Molecule
