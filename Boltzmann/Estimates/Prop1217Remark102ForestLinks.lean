module

public import Boltzmann.Estimates.Prop1217ActualPrefixedForestLinks

/-!
# Remark 10.2 link classification on the same actual forest cutting

Remark 10.2 explicitly changes the initial-link clauses of Definition 9.4
when using the replacement links. Parameterize those clauses separately;
never replace the source D.initialLink field. All geometric clauses and
actual cut history are unchanged. One geometry-only forest tail then
provides genuine own-piece or strictly-earlier-piece link witnesses for
every symmetric, ov-segment-inherited replacement relation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Definition 9.4(3a), with the explicit Remark 10.2 link relation. -/
def q1217Remark102GoodThree (M : RawIncidence) (S A : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) (links : M.Edge → M.Edge → Prop) : Prop :=
  ∃ n : M.Atom, A = {n} ∧ M.pieceDegree S A n = 3 ∧
    ∃ p₁ : M.Port, M.PieceFixedEndAt S A n p₁ ∧
      ((∃ n' : M.Atom, M.PriorAtom D A n' ∧
          |D.t n - D.t n'| ≤ D.epsUpsilon) ∨
        (∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧ M.PieceEndAt S A n pJ ∧
          M.portEdge pI ≠ M.portEdge pJ ∧
          (M.atomKind n = .O → ¬ M.SerialPortsAt pI pJ) ∧
          dist (D.v (M.portEdge pI)) (D.v (M.portEdge pJ)) ≤
            D.epsUpsilon) ∨
        (∃ p : M.Port, M.PieceFreeEndAt S A n p ∧
          ∃ n' : M.Atom, ∃ p' : M.Port, M.PriorFreeEndOrBond D A n' p' ∧
            (M.atomKind n = .O →
              ¬ M.SerialPortsAt p p₁ ∧ ¬ M.SerialPortsAt p' p₁) ∧
            dist (D.x (M.portEdge p)) (D.x (M.portEdge p')) ≤
              D.epsOneMinusUpsilon) ∨
        (∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧ M.PieceEndAt S A n pJ ∧
          M.portEdge pI ≠ M.portEdge pJ ∧
          (M.atomKind n = .O → ¬ M.SerialPortsAt pI pJ) ∧
          dist (D.x (M.portEdge pI)) (D.x (M.portEdge pJ)) ≤
            D.epsOneMinusUpsilon) ∨
        (∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧ M.PieceEndAt S A n pJ ∧
          M.portEdge pI ≠ M.portEdge pJ ∧
          (M.atomKind n = .O → ¬ M.SerialPortsAt pI pJ) ∧
          links (M.portEdge pI) (M.portEdge pJ)) ∨
        (∃ p : M.Port, M.PieceFreeEndAt S A n p ∧
          ∃ n' : M.Atom, ∃ p' : M.Port, M.PriorFreeEndOrBond D A n' p' ∧
            (M.atomKind n = .O →
              ¬ M.SerialPortsAt p p₁ ∧ ¬ M.SerialPortsAt p' p₁) ∧
            links (M.portEdge p) (M.portEdge p')))

/-- Definition 9.4(3e), with the explicit Remark 10.2 link relation. -/
def q1217Remark102GoodFour (M : RawIncidence) (S A : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) (links : M.Edge → M.Edge → Prop) : Prop :=
  ∃ n : M.Atom, A = {n} ∧ M.pieceDegree S A n = 4 ∧
    ((∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧ M.PieceEndAt S A n pJ ∧
        M.portEdge pI ≠ M.portEdge pJ ∧
        (M.atomKind n = .O → ¬ M.SerialPortsAt pI pJ) ∧
        dist (D.v (M.portEdge pI)) (D.v (M.portEdge pJ)) ≤
          D.epsUpsilon) ∨
      (∃ p : M.Port, M.PieceFreeEndAt S A n p ∧
        ∃ n' : M.Atom, ∃ p' : M.Port, M.PriorFreeEndOrBond D A n' p' ∧
          dist (D.x (M.portEdge p)) (D.x (M.portEdge p')) ≤
            D.epsOneMinusUpsilon) ∨
      (∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧ M.PieceEndAt S A n pJ ∧
        M.portEdge pI ≠ M.portEdge pJ ∧
        (M.atomKind n = .O → ¬ M.SerialPortsAt pI pJ) ∧
        dist (D.x (M.portEdge pI)) (D.x (M.portEdge pJ)) ≤
          D.epsOneMinusUpsilon) ∨
      (∃ pI pJ : M.Port, M.PieceEndAt S A n pI ∧ M.PieceEndAt S A n pJ ∧
        M.portEdge pI ≠ M.portEdge pJ ∧
        (M.atomKind n = .O → ¬ M.SerialPortsAt pI pJ) ∧
        links (M.portEdge pI) (M.portEdge pJ)) ∨
      (∃ p : M.Port, M.PieceFreeEndAt S A n p ∧
        ∃ n' : M.Atom, ∃ p' : M.Port, M.PriorFreeEndOrBond D A n' p' ∧
          links (M.portEdge p) (M.portEdge p')))

/-- Definition 9.4(3a)--(3e) after Remark 10.2. The source D is unchanged. -/
def q1217Remark102IsGoodPiece (M : RawIncidence) (S A : Finset M.Atom) {d : ℕ}
    (D : M.SplittingData d) (links : M.Edge → M.Edge → Prop) : Prop :=
  q1217Remark102GoodThree M S A D links ∨ M.GoodThirtyThreeA S A D ∨
    M.GoodThirtyThreeB S A D ∨ M.GoodFortyFour S A D ∨ q1217Remark102GoodFour M S A D links

/-- Supplying the original relation recovers the original classification
literally; the separate parameter does not silently change D. -/
theorem q1217_remark102_original_links {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (S A : Finset M.Atom) :
    q1217Remark102IsGoodPiece M S A D D.initialLink ↔ M.IsGoodPiece S A D := Iff.rfl

private theorem same_piece_link_good
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (links : M.Edge → M.Edge → Prop) (T : M.proposition1217Tally)
    (S : Finset M.Atom) (n : M.Atom) (p q : M.Port)
    (ownerP : M.portAtom p = n) (ownerQ : M.portAtom q = n)
    (intactP : M.SegmentIntact S (M.portEdge p)) (intactQ : M.SegmentIntact S (M.portEdge q))
    (different : ¬ M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q))
    (degree : M.pieceDegree S {n} n = 3 ∨ M.pieceDegree S {n} n = 4)
    (linked : links (M.portEdge p) (M.portEdge q)) :
    q1217Remark102IsGoodPiece M S {n} (q1217_actual_tally_splittingData D T) links := by
  have freeP := q1217_intact_singleton_free path acyclic full S n p ownerP intactP
  have freeQ := q1217_intact_singleton_free path acyclic full S n q ownerQ intactQ
  have endP : M.PieceEndAt S {n} n p := ⟨ownerP, by rw [freeP.2]; intro h; cases h⟩
  have endQ : M.PieceEndAt S {n} n q := ⟨ownerQ, by rw [freeQ.2]; intro h; cases h⟩
  have edges : M.portEdge p ≠ M.portEdge q := by
    intro equal
    exact different (equal ▸ M.sameMaximalOvSegment_refl (M.portEdge p))
  have serial : M.atomKind n = .O → ¬ M.SerialPortsAt p q := by
    intro kind serial
    exact different (M.sameMaximalOvSegment_of_serialPortsAt (ownerP ▸ kind) serial)
  rcases degree with three | four
  · obtain ⟨fixed, fixedEnd⟩ := M.exists_pieceFixedEndAt_of_pieceDegree_eq_three top bottom three
    exact Or.inl ⟨n, rfl, three, fixed, fixedEnd,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, endP, endQ, edges, serial, linked⟩))))⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n, rfl, four,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, endP, endQ, edges, serial, linked⟩)))⟩)))

/-- A linked port in an actual earlier step makes the later singleton
good. The same tally supplies its true order and free/bond history. -/
private theorem earlier_link_good
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (links : M.Edge → M.Edge → Prop) (T : M.proposition1217Tally)
    (sa sb : Finset M.Atom × Finset M.Atom) (current : sa ∈ T.steps) (prior : sb ∈ T.steps)
    (earlier : M.CutPrecedes (q1217StepsCutTree M T.steps) sb.2 sa.2)
    (n : M.Atom) (single : sa.2 = {n}) (p q : M.Port)
    (owner : M.portAtom p = n) (intact : M.SegmentIntact sa.1 (M.portEdge p))
    (priorOwner : M.portAtom q ∈ sb.2)
    (priorLive : M.piecePortForm sb.1 sb.2 q = .bond ∨ M.piecePortForm sb.1 sb.2 q = .nonemptyEnd .free)
    (degree : M.pieceDegree sa.1 sa.2 n = 3 ∨ M.pieceDegree sa.1 sa.2 n = 4)
    (linked : links (M.portEdge p) (M.portEdge q)) :
    q1217Remark102IsGoodPiece M sa.1 sa.2 (q1217_actual_tally_splittingData D T) links := by
  have different : sb ≠ sa := by
    intro equal
    subst sb
    exact M.cutPrecedes_irrefl (q1217StepsCutTree M T.steps)
      (q1217_tally_cut_tree_disjointed T)
      (proposition1217_pieceIsElementary_nonempty (T.elementary sa current)) earlier
  have apart : Disjoint sb.2 sa.2 := by
    rcases q1217_tally_steps_compare T prior current different with ⟨_, split⟩ | ⟨_, split⟩
    · exact split.mono_right (T.piece_subset sa current)
    · exact (split.mono_right (T.piece_subset sb prior)).symm
  have other : M.portAtom q ≠ n := by
    intro equal
    have inCurrent : M.portAtom q ∈ sa.2 := by rw [single, equal]; simp
    exact Finset.disjoint_left.mp apart priorOwner inCurrent
  have history : M.PriorFreeEndOrBond (q1217_actual_tally_splittingData D T) sa.2 (M.portAtom q) q :=
    ⟨sb.2, earlier, priorOwner, rfl,
      (q1217_actual_tally_port_history D T sb prior q).mpr ⟨priorOwner, priorLive⟩⟩
  have free := q1217_intact_singleton_free path acyclic full sa.1 n p owner intact
  rw [single] at degree history ⊢
  rcases degree with three | four
  · obtain ⟨fixed, fixedEnd⟩ := M.exists_pieceFixedEndAt_of_pieceDegree_eq_three top bottom three
    have serial : M.atomKind n = .O → ¬ M.SerialPortsAt p fixed ∧ ¬ M.SerialPortsAt q fixed := by
      intro kind
      constructor
      · intro joined
        have same := M.sameMaximalOvSegment_of_serialPortsAt (owner ▸ kind) joined
        have live := q1217_intact_singleton_free path acyclic full sa.1 n fixed fixedEnd.1
          ((M.segmentIntact_congr sa.1 same).mp intact)
        have form := live.2
        rw [fixedEnd.2] at form
        exact EndStatus.noConfusion (EdgeForm.nonemptyEnd.inj form)
      · intro joined
        exact other (joined.1.trans fixedEnd.1)
    exact Or.inl ⟨n, rfl, three, fixed, fixedEnd,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, free, M.portAtom q, q, history, serial, linked⟩))))⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n, rfl, four,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨p, free, M.portAtom q, q, history, linked⟩)))⟩)))

private theorem singleton_or_good
    {M : RawIncidence} {d : ℕ} (D : M.SplittingData d) (links : M.Edge → M.Edge → Prop) (T : M.proposition1217Tally)
    (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ T.steps) (n : M.Atom) (inPiece : n ∈ sa.2)
    (shape : M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    (reductionOne : ∀ H : Finset M.Atom, H ⊆ T.start → ∀ B : Finset M.Atom, B ⊆ H →
      M.PieceIsThirtyThreeA H B → M.IsGoodPiece H B D) :
    q1217Remark102IsGoodPiece M sa.1 sa.2 (q1217_actual_tally_splittingData D T) links ∨
      sa.2 = {n} ∧ (M.pieceDegree sa.1 sa.2 n = 3 ∨ M.pieceDegree sa.1 sa.2 n = 4) := by
  rcases shape with ⟨m, single, degree⟩ | ⟨m, single, degree⟩ | pair
  · have same : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
    subst m
    exact Or.inr ⟨single, Or.inl degree⟩
  · have same : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
    subst m
    exact Or.inr ⟨single, Or.inr degree⟩
  · apply Or.inl
    have good := reductionOne sa.1
      (proposition1217_state_subset_of_mem T.chain T.piece_subset T.head member)
      sa.2 (T.piece_subset sa member) pair
    have goodA : M.GoodThirtyThreeA sa.1 sa.2 D := by
      by_contra absent
      exact M.not_isNormalPiece_of_isGoodPiece good (Or.inr (Or.inr ⟨pair, absent⟩))
    exact Or.inr (Or.inl goodA)

/-- An original link between two intact distinct segments yields a
real good step on one of them. First cuts and their order are constructed;
the only local shape premise is discharged by the retained forest producer. -/
private theorem linked_segments_good_step
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (links : M.Edge → M.Edge → Prop) (T : M.proposition1217Tally)
    (first second : M.Edge)
    (firstNonempty : (M.segmentAtoms first).Nonempty) (secondNonempty : (M.segmentAtoms second).Nonempty)
    (firstIntact : M.SegmentIntact T.start first) (secondIntact : M.SegmentIntact T.start second)
    (different : ¬ M.SameMaximalOvSegment first second)
    (symmetric : ∀ e f, links e f → links f e)
    (inherited : ∀ e f e' f', M.SameMaximalOvSegment e e' →
      M.SameMaximalOvSegment f f' → links e f → links e' f')
    (linked : links first second)
    (shapes : ∀ sa ∈ T.steps, ∀ e ∈ ({first, second} : Finset M.Edge),
      M.SegmentIntact sa.1 e → (sa.2 ∩ M.segmentAtoms e).Nonempty →
        M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    (reductionOne : ∀ H : Finset M.Atom, H ⊆ T.start → ∀ B : Finset M.Atom, B ⊆ H →
      M.PieceIsThirtyThreeA H B → M.IsGoodPiece H B D) :
    ∃ sa ∈ T.steps, q1217Remark102IsGoodPiece M sa.1 sa.2 (q1217_actual_tally_splittingData D T) links ∧
      (sa.2 ∩ (M.segmentAtoms first ∪ M.segmentAtoms second)).Nonempty := by
  obtain ⟨_preA, sa, _postA, n, p, _recordedA, memberA, inA, onFirst, ownerP, sameP, intactA,
    _earlierA, liveP, _historyP⟩ := q1217_actual_first_segment_cut path full
      D T first firstNonempty firstIntact
  obtain ⟨_preB, sb, _postB, m, q, _recordedB, memberB, inB, onSecond, ownerQ, sameQ, intactB,
    _earlierB, liveQ, _historyQ⟩ := q1217_actual_first_segment_cut path full
      D T second secondNonempty secondIntact
  have hitA : (sa.2 ∩ (M.segmentAtoms first ∪ M.segmentAtoms second)).Nonempty :=
    ⟨n, Finset.mem_inter.mpr ⟨inA, Finset.mem_union_left _ onFirst⟩⟩
  have hitB : (sb.2 ∩ (M.segmentAtoms first ∪ M.segmentAtoms second)).Nonempty :=
    ⟨m, Finset.mem_inter.mpr ⟨inB, Finset.mem_union_right _ onSecond⟩⟩
  rcases singleton_or_good D links T sa memberA n inA
      (shapes sa memberA first (by simp) intactA ⟨n, Finset.mem_inter.mpr ⟨inA, onFirst⟩⟩)
      reductionOne with good | ⟨singleA, degreeA⟩
  · exact ⟨sa, memberA, good, hitA⟩
  rcases singleton_or_good D links T sb memberB m inB
      (shapes sb memberB second (by simp) intactB ⟨m, Finset.mem_inter.mpr ⟨inB, onSecond⟩⟩)
      reductionOne with good | ⟨singleB, degreeB⟩
  · exact ⟨sb, memberB, good, hitB⟩
  have portsLinked : links
      (M.portEdge p) (M.portEdge q) := inherited first second _ _ sameP sameQ linked
  have pIntact := (M.segmentIntact_congr sa.1 sameP).mp intactA
  have qIntact := (M.segmentIntact_congr sb.1 sameQ).mp intactB
  by_cases equal : sa = sb
  · subst sb
    have sameAtom : n = m := Finset.singleton_inj.mp (singleA.symm.trans singleB)
    have ownerQHere : M.portAtom q = n := ownerQ.trans sameAtom.symm
    refine ⟨sa, memberA, ?_, hitA⟩
    rw [singleA] at degreeA ⊢
    exact same_piece_link_good path acyclic top bottom full
      D links T sa.1 n p q
      ownerP ownerQHere pIntact qIntact (fun same => different
        (sameP.trans (same.trans (M.sameMaximalOvSegment_symm sameQ)))) degreeA portsLinked
  · rcases q1217_tally_steps_compare T memberA memberB equal with ⟨earlier, _⟩ | ⟨earlier, _⟩
    · refine ⟨sb, memberB, ?_, hitB⟩
      exact earlier_link_good path acyclic top bottom full
        D links T sb sa
        memberB memberA earlier m singleB q p ownerQ qIntact (ownerP ▸ inA) liveP degreeB
        (symmetric _ _ portsLinked)
    · refine ⟨sa, memberA, ?_, hitA⟩
      exact earlier_link_good path acyclic top bottom full
        D links T sa sb
        memberA memberB earlier n singleA p q ownerP pIntact (ownerQ ▸ inB) liveQ degreeA portsLinked

private theorem broken_partner_good_step
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (links : M.Edge → M.Edge → Prop) (T : M.proposition1217Tally)
    (sa : Finset M.Atom × Finset M.Atom) (current : sa ∈ T.steps)
    (first second : M.Edge) (intact : M.SegmentIntact sa.1 first)
    (hit : (sa.2 ∩ M.segmentAtoms first).Nonempty)
    (secondNonempty : (M.segmentAtoms second).Nonempty)
    (secondInitial : M.SegmentIntact T.start second) (broken : ¬ M.SegmentIntact sa.1 second)
    (inherited : ∀ e f e' f', M.SameMaximalOvSegment e e' →
      M.SameMaximalOvSegment f f' → links e f → links e' f')
    (linked : links first second)
    (shape : M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2)
    (reductionOne : ∀ H : Finset M.Atom, H ⊆ T.start → ∀ B : Finset M.Atom, B ⊆ H →
      M.PieceIsThirtyThreeA H B → M.IsGoodPiece H B D) :
    q1217Remark102IsGoodPiece M sa.1 sa.2
      (q1217_actual_tally_splittingData D T) links := by
  obtain ⟨n, hit⟩ := hit
  obtain ⟨inPiece, onSegment⟩ := Finset.mem_inter.mp hit
  obtain ⟨p, owner, same⟩ := (M.mem_segmentAtoms first n).mp onSegment
  have singleton : q1217Remark102IsGoodPiece M sa.1 sa.2
      (q1217_actual_tally_splittingData D T) links ∨
      sa.2 = {n} ∧ (M.pieceDegree sa.1 sa.2 n = 3 ∨ M.pieceDegree sa.1 sa.2 n = 4) := by
    rcases shape with ⟨m, single, degree⟩ | ⟨m, single, degree⟩ | pair
    · have equal : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
      subst m
      exact Or.inr ⟨single, Or.inl degree⟩
    · have equal : n = m := Finset.mem_singleton.mp (single ▸ inPiece)
      subst m
      exact Or.inr ⟨single, Or.inr degree⟩
    · apply Or.inl
      have good := reductionOne sa.1
        (proposition1217_state_subset_of_mem T.chain T.piece_subset T.head current)
        sa.2 (T.piece_subset sa current) pair
      have goodA : M.GoodThirtyThreeA sa.1 sa.2 D := by
        by_contra absent
        exact M.not_isNormalPiece_of_isGoodPiece good (Or.inr (Or.inr ⟨pair, absent⟩))
      exact Or.inr (Or.inl goodA)
  rcases singleton with good | ⟨single, degree⟩
  · exact good
  obtain ⟨sb, prior, q, earlier, priorOwner, sameQ, live⟩ :=
    q1217_actual_broken_segment_prior path full D T sa current second secondNonempty secondInitial broken
  exact earlier_link_good path acyclic top bottom full
    D links T sa sb current prior earlier n single p q owner
    ((M.segmentIntact_congr sa.1 same).mp intact) priorOwner live degree
    (inherited first second _ _ same sameQ linked)

private theorem remaining_subset {M : RawIncidence} (steps : List (Finset M.Atom × Finset M.Atom))
    (S : Finset M.Atom) : M.proposition1217Remaining S steps ⊆ S := by
  induction steps generalizing S with
  | nil => exact Finset.Subset.refl _
  | cons sa rest ih => exact (ih (S \ sa.2)).trans Finset.sdiff_subset

private theorem piece_disjoint_remaining {M : RawIncidence}
    (steps : List (Finset M.Atom × Finset M.Atom)) (S : Finset M.Atom)
    {sa : Finset M.Atom × Finset M.Atom} (member : sa ∈ steps) :
    Disjoint sa.2 (M.proposition1217Remaining S steps) := by
  induction steps generalizing S with
  | nil => simp at member
  | cons sb rest ih =>
      rcases List.mem_cons.mp member with equal | later
      · subst sb
        apply Finset.disjoint_left.mpr
        intro a cut alive
        exact (Finset.mem_sdiff.mp (remaining_subset rest (S \ sa.2) alive)).2 cut
      · exact ih (S \ sb.2) later

private theorem bottom_segment_nonempty
    {M : RawIncidence} (e : M.BottomEnd) (nonempty : M.edgeForm e.val ≠ .emptyEnd) :
    (M.segmentAtoms e.val).Nonempty := by
  obtain ⟨_, empty | ⟨p, member, _⟩⟩ := (M.isBottomEnd_iff e.val).mp e.property
  · exact False.elim (nonempty empty)
  · have edge : M.portEdge p = e.val := (M.mem_portsOfEdge e.val p).mp member
    exact ⟨M.portAtom p, edge ▸ M.portAtom_mem_segmentAtoms p⟩

/-- One actual tail is chosen solely from the retained forest geometry.
For every source D and every symmetric inherited link relation, literal
first cuts and earlier ports certify Remark 10.2 good pieces. No change
to D.initialLink, physical coordinates, layer, or cut sequence is made. -/
theorem q1217_exists_remark102_forest_linked_tally
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (full : data.incidence.IsFull) (hbond : data.incidence.BondOrientationWellFormed)
    (runBefore : data.incidence.proposition1217Run) (initial : runBefore.start = Finset.univ)
    (forest : data.incidence.IsForestIn hbond runBefore.remaining)
    (noTop : data.incidence.NoCTopFixedEndIn runBefore.remaining runBefore.remaining)
    :
    ∃ (tail : data.incidence.proposition1217Tally) (middle : tail.start = runBefore.remaining),
      tail.thirtyThreeBCount = 0 ∧ tail.fortyFourCount = 0 ∧
      tail.fourCount ≤ (Finset.univ.filter (fun c : data.incidence.BondComponent Finset.univ =>
        (∀ a ∈ data.incidence.toyBondComponentAtoms Finset.univ c,
          data.incidence.degreeIn Finset.univ a = 4) ∧
          data.incidence.toyBondComponentAtoms Finset.univ c ⊆ runBefore.remaining)).card ∧
      let T := runBefore.appendTally tail middle
      T.start = Finset.univ ∧ T.steps = runBefore.steps ++ tail.steps ∧
      T.fourCount = runBefore.fourCount + tail.fourCount ∧
      ∀ (d : ℕ) (D : data.incidence.SplittingData d)
    (_reductionOne : ∀ H B : Finset data.incidence.Atom, B ⊆ H →
      data.incidence.PieceIsThirtyThreeA H B → data.incidence.IsGoodPiece H B D)
    (links : data.incidence.Edge → data.incidence.Edge → Prop)
    (_symmetric : ∀ e f, links e f → links f e)
    (_inherited : ∀ e f e' f', data.incidence.SameMaximalOvSegment e e' →
      data.incidence.SameMaximalOvSegment f f' → links e f → links e' f'),
      ∀ first second : data.incidence.BottomEnd, first ≠ second →
        data.incidence.edgeForm first.val ≠ .emptyEnd →
        data.incidence.edgeForm second.val ≠ .emptyEnd →
        data.incidence.SegmentIntact runBefore.remaining first.val →
        links first.val second.val →
        ∃ sa ∈ T.steps,
          q1217Remark102IsGoodPiece data.incidence sa.1 sa.2
            (q1217_actual_tally_splittingData D T) links ∧
          (sa.2 ∩ (data.incidence.segmentAtoms first.val ∪
            data.incidence.segmentAtoms second.val)).Nonempty := by
  let M := data.incidence
  obtain ⟨tail, middle, noB, no44, budget, _shapes, firstShapes⟩ :=
    q1217_exists_original_forest_up_segment_tally data wf regular noTwo full hbond runBefore.remaining forest noTop
  let T := runBefore.appendTally tail middle
  have start : T.start = Finset.univ := initial
  have wholeFirst (e : M.BottomEnd) (nonempty : M.edgeForm e.val ≠ .emptyEnd)
      (retained : M.SegmentIntact runBefore.remaining e.val)
      (sa : Finset M.Atom × Finset M.Atom) (member : sa ∈ T.steps)
      (intact : M.SegmentIntact sa.1 e.val) (hit : (sa.2 ∩ M.segmentAtoms e.val).Nonempty) :
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    change sa ∈ runBefore.steps ++ tail.steps at member
    rcases List.mem_append.mp member with old | later
    · obtain ⟨a, member⟩ := hit
      obtain ⟨inPiece, onSegment⟩ := Finset.mem_inter.mp member
      exact False.elim (Finset.disjoint_left.mp
        (piece_disjoint_remaining runBefore.steps runBefore.start old) inPiece (retained onSegment))
    · exact firstShapes sa later e nonempty intact hit
  refine ⟨tail, middle, noB, no44, budget, start, rfl,
    proposition1217_appendTally_fourCount runBefore tail middle, ?_⟩
  intro d D reductionOne links symmetric inherited
  have reduce (H : Finset M.Atom) (_inside : H ⊆ T.start) (B : Finset M.Atom)
      (subset : B ⊆ H) (pair : M.PieceIsThirtyThreeA H B) : M.IsGoodPiece H B D :=
    reductionOne H B subset pair
  intro first second different firstNonempty secondNonempty firstIntact pair
  have linked := pair
  have initialFirst : M.SegmentIntact T.start first.val := by rw [start]; exact Finset.subset_univ _
  have initialSecond : M.SegmentIntact T.start second.val := by rw [start]; exact Finset.subset_univ _
  by_cases secondIntact : M.SegmentIntact runBefore.remaining second.val
  · have separate : ¬ M.SameMaximalOvSegment first.val second.val := by
      intro same
      apply different
      apply wf.linePathWellFormed.lineEnds.lineEquivBottomEnd.symm.injective
      exact M.lineOfEdge_eq_of_sameMaximalOvSegment same
    apply linked_segments_good_step wf.linePathWellFormed wf.parentAcyclic
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full D links T first.val second.val
      (bottom_segment_nonempty first firstNonempty) (bottom_segment_nonempty second secondNonempty)
      initialFirst initialSecond separate symmetric inherited linked ?_ reduce
    intro sa member e selected intact hit
    rcases Finset.mem_insert.mp selected with equal | equal
    · subst e
      exact wholeFirst first firstNonempty firstIntact sa member intact hit
    · have same := Finset.mem_singleton.mp equal
      subst e
      exact wholeFirst second secondNonempty secondIntact sa member intact hit
  · obtain ⟨_pre, sa, _post, n, _p, _recorded, inTail, inPiece, onFirst, _owner, _same, intact,
      _earlier, _live, _history⟩ := q1217_actual_first_segment_cut wf.linePathWellFormed full D tail
        first.val (bottom_segment_nonempty first firstNonempty) (by rwa [middle])
    have member : sa ∈ T.steps := List.mem_append_right _ inTail
    have hit : (sa.2 ∩ M.segmentAtoms first.val).Nonempty := ⟨n, Finset.mem_inter.mpr ⟨inPiece, onFirst⟩⟩
    have subset : sa.1 ⊆ runBefore.remaining := middle ▸
      proposition1217_state_subset_of_mem tail.chain tail.piece_subset tail.head inTail
    have broken : ¬ M.SegmentIntact sa.1 second.val := fun live => secondIntact (live.mono subset)
    refine ⟨sa, member, ?_, n, Finset.mem_inter.mpr ⟨inPiece, Finset.mem_union_left _ onFirst⟩⟩
    exact broken_partner_good_step wf.linePathWellFormed wf.parentAcyclic
      wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts full D links T sa member
      first.val second.val intact hit (bottom_segment_nonempty second secondNonempty)
      initialSecond broken inherited linked (firstShapes sa inTail first firstNonempty intact hit) reduce

end Boltzmann.HardSphere
