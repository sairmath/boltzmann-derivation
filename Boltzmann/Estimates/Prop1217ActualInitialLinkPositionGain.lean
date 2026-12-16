module

public import Boltzmann.Estimates.Prop1217ActualFirstSegmentCut
public import Boltzmann.Molecule.Definition73RegularOvSegmentPhases

/-!
# Initial-link position support gives actual singleton gain

Keep the original physical initialLink relation unchanged. Regular contact
states identify positions along each original maximal ov-segment, so an
initial-link distance restriction can be read at its first-cut ports.
The same-piece and earlier-piece position alternatives of Definition 9.4
then give actual Three/Four goodness with the tally's generated history.
The source selection and UP first-step shape are separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The original regular contact constraints transport the exact position
between any two edges of one original maximal ov-segment. -/
theorem q1217_regular_segment_position
    {M : RawIncidence} (path : M.LinePathWellFormed) {d : ℕ} (D : M.SplittingData d)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, ((fun e => (D.x e, D.v e)), D.t) ∈
      (presentations atom).definition73RegularContactStateSet D.eps)
    {e f : M.Edge} (same : M.SameMaximalOvSegment e f) : D.x e = D.x f :=
  congrArg Prod.fst (path.definition73EdgePhase_eq_of_regular_sameMaximalOvSegment
    presentations D.eps ((fun edge => (D.x edge, D.v edge)), D.t) regular same)

/-- The first-cut port of a singleton on an intact full-source segment
is an actual free end, including when the whole segment lies in that atom. -/
theorem q1217_intact_singleton_free
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (full : M.IsFull) (S : Finset M.Atom) (n : M.Atom) (p : M.Port)
    (owner : M.portAtom p = n) (intact : M.SegmentIntact S (M.portEdge p)) :
    M.PieceFreeEndAt S {n} n p := by
  refine ⟨owner, ?_⟩
  by_cases within : M.SegmentIntact {n} (M.portEdge p)
  · rw [M.piecePortForm_of_inside intact within]
    cases form : M.edgeForm (M.portEdge p) with
    | emptyEnd => exact False.elim (M.edgeForm_portEdge_ne_emptyEnd path p form)
    | nonemptyEnd status =>
      cases status with
      | free => rfl
      | fixed => exact False.elim ((M.isFull_iff_no_fixedEnd.mp full) _ form)
    | bond =>
      let bond : M.BondEdge := ⟨M.portEdge p, form⟩
      have parent : path.bondOrientation.parentAtom bond = n :=
        Finset.mem_singleton.mp (within (M.bcb_parentAtom_mem_segmentAtoms path.bondOrientation bond))
      have child : path.bondOrientation.childAtom bond = n :=
        Finset.mem_singleton.mp (within (M.bcb_childAtom_mem_segmentAtoms path.bondOrientation bond))
      have via := path.bondOrientation.parentVia_endpoints bond
      rw [parent, child] at via
      exact False.elim (acyclic n (Relation.TransGen.single ⟨bond.val, via⟩))
  · exact M.piecePortForm_singleton_eq_free owner intact within

/-- Two distinct intact segments with the original spatial restriction
make the actual singleton good, with no inherited-link extension. -/
theorem q1217_actual_same_piece_close_singleton_good
    {M : RawIncidence} (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) (full : M.IsFull)
    {d : ℕ} (D : M.SplittingData d) (T : M.proposition1217Tally)
    (S : Finset M.Atom) (n : M.Atom) (p q : M.Port)
    (ownerP : M.portAtom p = n) (ownerQ : M.portAtom q = n)
    (intactP : M.SegmentIntact S (M.portEdge p)) (intactQ : M.SegmentIntact S (M.portEdge q))
    (different : ¬ M.SameMaximalOvSegment (M.portEdge p) (M.portEdge q))
    (degree : M.pieceDegree S {n} n = 3 ∨ M.pieceDegree S {n} n = 4)
    (close : dist (D.x (M.portEdge p)) (D.x (M.portEdge q)) ≤ D.epsOneMinusUpsilon) :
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
      Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, endP, endQ, edges, serial, close⟩)))⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n, rfl, four,
      Or.inr (Or.inr (Or.inl ⟨p, q, endP, endQ, edges, serial, close⟩))⟩)))

/-- A spatially close port in an actual earlier step makes the later
intact-segment singleton good. Earlier membership and free/bond history
are derived from the same tally; arbitrary input history is never read. -/
theorem q1217_actual_earlier_close_singleton_good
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
    (close : dist (D.x (M.portEdge p)) (D.x (M.portEdge q)) ≤ D.epsOneMinusUpsilon) :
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
      Or.inr (Or.inr (Or.inl ⟨p, free, M.portAtom q, q, history, serial, close⟩))⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨n, rfl, four,
      Or.inr (Or.inl ⟨p, free, M.portAtom q, q, history, close⟩)⟩)))

end Boltzmann.HardSphere
