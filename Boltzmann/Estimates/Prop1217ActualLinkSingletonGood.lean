module

public import Boltzmann.Estimates.Prop1217ActualInheritedLinkReader

/-!
# Initial-link alternatives with the same tally's actual history

Use the own-piece and earlier-piece link clauses of Definition 9.4.
The free-end and non-serial conditions follow from the intact segment;
the earlier port and chronological relation come from the SAME tally.
No close-distance premise or fabricated history is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- Linked variables on distinct intact segments make the actual
singleton good by the own-piece link alternative of Definition 9.4. -/
theorem q1217_actual_same_piece_link_singleton_good
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally)
    (S : Finset M.Atom) (n : M.Atom) (p q : M.Port)
    (ownerP : M.portAtom p = n) (ownerQ : M.portAtom q = n)
    (intactP : M.SegmentIntact S (M.portEdge p)) (intactQ : M.SegmentIntact S (M.portEdge q))
    (different : ¬ M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q))
    (degree : M.pieceDegree S {n} n = 3 ∨ M.pieceDegree S {n} n = 4)
    (linked : D.initialLink (M.portEdge p) (M.portEdge q)) :
    M.IsGoodPiece S {n} (q1217_actual_tally_splittingData D T) := by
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
theorem q1217_actual_earlier_link_singleton_good
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally)
    (sa sb : Finset M.Atom × Finset M.Atom) (current : sa ∈ T.steps) (prior : sb ∈ T.steps)
    (earlier : M.CutPrecedes (q1217StepsCutTree M T.steps) sb.2 sa.2)
    (n : M.Atom) (single : sa.2 = {n}) (p q : M.Port)
    (owner : M.portAtom p = n) (intact : M.SegmentIntact sa.1 (M.portEdge p))
    (priorOwner : M.portAtom q ∈ sb.2)
    (priorLive : M.piecePortForm sb.1 sb.2 q = .bond ∨ M.piecePortForm sb.1 sb.2 q = .nonemptyEnd .free)
    (degree : M.pieceDegree sa.1 sa.2 n = 3 ∨ M.pieceDegree sa.1 sa.2 n = 4)
    (linked : D.initialLink (M.portEdge p) (M.portEdge q)) :
    M.IsGoodPiece sa.1 sa.2 (q1217_actual_tally_splittingData D T) := by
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


end Boltzmann.HardSphere
