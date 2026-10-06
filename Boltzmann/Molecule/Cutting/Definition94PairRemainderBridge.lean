module

public import Boltzmann.Molecule.Cutting.StrongDegeneracy
public import Boltzmann.Molecule.Cutting.Good

/-!
# The actual after-fixing remainder of a raw `{44}` pair (Choice 1 bridge)

Locked arXiv:2408.07818v3, Definition 8.3(2a,b) (printed p. 68),
Definition 8.11(1,4), Definition 9.4(3d) (pp. 83-84) and Remark 9.6: a `{44}`
pair cut in Choice 1 of Proposition 12.5 is good when its two chosen free ends
make it a `{33A}` molecule after fixing them, as decided by the actual cut.

The repaired `CutComponent.FixedAfterFixing` reads the fixed side of that cut
from `X.remainder (X.atoms.erase k)`. For the pair piece cut off the whole
molecule this remainder is the raw piece `{n'}` of `Finset.univ.erase n`, so the
raw `IsThirtyThreeAAfterFixing` of the primitive-port witnesses gives the
repaired `{2}` conditions at the survivor, for C- and O-survivors alike, and
either orientation gives `BecomesThirtyThreeA` for the same pair and ends.

The first two declarations are GAIN's frozen author-PASS reader
`ActualAfterFixingPortReader.lean` (sha256 2def2a3f0762c514…), lines 183-304,
restated for the inline repaired definition; only the target predicate name
changes. The general reader itself is not imported.

## Nonclaims

No near-threshold, Good44, Choice 1 run or count is asserted here; this is the
same-pair after-fixing bridge only.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

attribute [local instance] Classical.propDecidable

private theorem pair_remainder_portForm {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    {n n' : M.Atom} (different : n ≠ n') {p : M.Port} (owner : M.portAtom p = n') :
    (((CutComponent.whole M).piece {n, n'}).remainder
      (((CutComponent.whole M).piece {n, n'}).atoms.erase n')).portForm p =
      M.piecePortForm (Finset.univ.erase n) {n'} p := by
  classical
  let X := (CutComponent.whole M).piece {n, n'}
  let Y := X.remainder (X.atoms.erase n')
  let Z := (CutComponent.remainderOf M (Finset.univ.erase n)).piece {n'}
  have cut : X.atoms.erase n' = {n} := by
    change ({n, n'} : Finset M.Atom).erase n' = {n}
    ext a
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨absent, member⟩
      rcases member with same | same
      · exact same
      · exact False.elim (absent same)
    · intro same
      subst a
      exact ⟨different, Or.inl rfl⟩
  have atoms : Y.atoms = {n'} := by
    change X.atoms \ X.atoms.erase n' = {n'}
    rw [cut]
    change ({n, n'} : Finset M.Atom) \ {n} = {n'}
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨member, absent⟩
      rcases member with same | same
      · exact False.elim (absent same)
      · exact same
    · intro same
      subst a
      exact ⟨Or.inr rfl, different.symm⟩
  have zDead (e : M.Edge) : Z.dead e ↔ n ∈ M.segmentAtoms e := by
    change ¬ M.segmentAtoms e ⊆ Finset.univ.erase n ↔ _
    constructor
    · intro notSubset
      by_contra absent
      apply notSubset
      intro a member
      exact Finset.mem_erase.mpr ⟨fun same => absent (same ▸ member), Finset.mem_univ a⟩
    · intro member subset
      exact (Finset.mem_erase.mp (subset member)).1 rfl
  have wholeLive (e : M.Edge) : ¬ X.dead e := by
    change ¬ ¬ M.SegmentIntact Finset.univ e
    exact not_not.mpr (M.segmentIntact_univ e)
  have equivalent : Y.Equiv Z := by
    refine ⟨atoms, ?_⟩
    intro q _member
    change (X.dead (M.portEdge q) ∨
      ∃ a ∈ X.atoms.erase n', a ∈ M.segmentAtoms (M.portEdge q)) ↔ _
    rw [cut, zDead]
    simp only [wholeLive, false_or, Finset.mem_singleton, exists_eq_left]
  have form := equivalent.portForm_eq (p := p) (by rw [atoms, owner]; simp)
  exact form.trans (CutComponent.piece_remainderOf_portForm M path acyclic regular _ _
    (by simp only [Finset.mem_singleton, owner]))

/-- The raw auxiliary cut gives the repaired after-fixing `{2}` conditions at
the survivor of the pair piece, including O serial-lane breakage. -/
theorem pairPiece_isTwoAfterFixing_of_raw {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {n n' : M.Atom} (different : n ≠ n') {f : M.Port} (owner : M.portAtom f = n')
    (after : M.IsThirtyThreeAAfterFixing Finset.univ n n' f) :
    (M.pairPiece n n').IsTwoAfterFixing n' f := by
  classical
  let X := (CutComponent.whole M).piece {n, n'}
  let rawFixed := M.fixedPiecePortsAt (Finset.univ.erase n) {n'} n'
  have form (p : M.Port) (atAtom : M.portAtom p = n') :
      (X.remainder (X.atoms.erase n')).portForm p =
        M.piecePortForm (Finset.univ.erase n) {n'} p :=
    pair_remainder_portForm path acyclic regular different atAtom
  have fixed (p : M.Port) (member : p ∈ M.portsAtAtom n') :
      X.FixedAfterFixing n' f p ↔ p ∈ insert f rawFixed := by
    have atAtom := (M.mem_portsAtAtom _ _).mp member
    unfold CutComponent.FixedAfterFixing
    rw [form p atAtom, Finset.mem_insert, M.mem_fixedPiecePortsAt]
    simp only [atAtom, true_and]
  have notRaw : f ∉ rawFixed := fun member => after.2.1
    ((M.mem_fixedPiecePortsAt _ _ _ _).mp member).2
  have fixedSubset : insert f rawFixed ⊆ M.portsAtAtom n' := by
    intro p member
    rcases Finset.mem_insert.mp member with same | old
    · subst p
      exact (M.mem_portsAtAtom _ _).mpr owner
    · exact (M.mem_portsAtAtom _ _).mpr ((M.mem_fixedPiecePortsAt _ _ _ _).mp old).1
  have fixedFilter : ((M.portsAtAtom n').filter fun p =>
      X.FixedAfterFixing n' f p) = insert f rawFixed := by
    ext p
    constructor
    · intro member
      obtain ⟨inPorts, isFixed⟩ := Finset.mem_filter.mp member
      exact (fixed p inPorts).mp isFixed
    · intro member
      exact Finset.mem_filter.mpr ⟨fixedSubset member, (fixed p (fixedSubset member)).mpr member⟩
  have rawCard : rawFixed.card = 1 := by
    have sum := M.pieceDegree_add_card_fixedPiecePortsAt top bottom
      (Finset.univ.erase n) {n'} n'
    change M.pieceDegree (Finset.univ.erase n) {n'} n' + rawFixed.card = 4 at sum
    rw [after.1] at sum
    omega
  have portsCard : (M.portsAtAtom n').card = 4 := by
    rw [← M.topPortsAt_union_bottomPortsAt n',
      Finset.card_union_of_disjoint (M.disjoint_topPortsAt_bottomPortsAt n'),
      M.card_topPortsAt top n', M.card_bottomPortsAt bottom n']
  refine ⟨?_, ?_, ?_⟩
  · change ((M.portsAtAtom n').filter fun p =>
      ¬ X.FixedAfterFixing n' f p).card = 2
    have partition := Finset.card_filter_add_card_filter_not (s := M.portsAtAtom n')
      (fun p => X.FixedAfterFixing n' f p)
    rw [fixedFilter, Finset.card_insert_of_notMem notRaw, rawCard, portsCard] at partition
    omega
  · intro kind
    rcases after.2.2.1 kind with allTop | allBottom
    · exact Or.inl fun p member isFixed => allTop p ((fixed p member).mp isFixed)
    · exact Or.inr fun p member isFixed => allBottom p ((fixed p member).mp isFixed)
  · intro kind p member isFixed q member' isFixed' differentPorts
    exact after.2.2.2 kind p ((fixed p member).mp isFixed)
      q ((fixed q member').mp isFixed') differentPorts

/-- **The Choice 1 same-pair bridge.**  Either orientation of the raw
after-fixing `{33A}` test, with the chosen free end owned by the survivor,
gives the repaired `BecomesThirtyThreeA` of the same pair piece for the same
two ends. -/
theorem pairPiece_becomesThirtyThreeA_of_raw {M : RawIncidence}
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic) (regular : M.IsRegular)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {n n' : M.Atom} (different : n ≠ n') {e e' : M.Port}
    (owner : M.portAtom e = n) (owner' : M.portAtom e' = n')
    (raw : M.IsThirtyThreeAAfterFixing Finset.univ n n' e' ∨
      M.IsThirtyThreeAAfterFixing Finset.univ n' n e) :
    (M.pairPiece n n').BecomesThirtyThreeA n n' e e' := by
  rcases raw with forward | backward
  · exact Or.inl (pairPiece_isTwoAfterFixing_of_raw path acyclic regular top bottom
      different owner' forward)
  · have swapped : M.pairPiece n' n = M.pairPiece n n' := by
      unfold pairPiece
      rw [Finset.pair_comm]
    have reversed := pairPiece_isTwoAfterFixing_of_raw path acyclic regular top bottom
      different.symm owner backward
    rw [swapped] at reversed
    exact Or.inr reversed

end Boltzmann.Molecule.RawIncidence
