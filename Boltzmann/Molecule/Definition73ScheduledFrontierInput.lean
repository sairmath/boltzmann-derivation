module

public import Boltzmann.Molecule.Definition73ScheduledFrontierEdges
public import Boltzmann.Molecule.LineTraversalIncidenceCoverage

/-!
# The actual next input is the latest original-line frontier edge

Locked source: arXiv:2408.07818v3, Definitions 3.1(2), 3.5 and
7.3, with Remark 7.4(1), printed pages 26--27 and 64--65. A
phase-independent cut of each genuine full line traversal identifies
the recursively updated frontier. The schedule's actual parent order
places the cut immediately before and after each recorded transition
at that transition's literal lower and upper edges.

Actual two-bottom-port exhaustivity and serial-line uniqueness identify
the update branch. Their owners are proved distinct from the genuine
bottom-port pair. No incoming-edge alignment, latest-writer invariant,
chosen traversal compatibility, phase, real clock, contact, regularity
or event-time injectivity is supplied. The public result applies to any
actual bottom port of the next scheduled atom. Empty original lines
remain in the frontier carrier and are handled by the preceding module.
This is the structural reader bridge, not a measure or kernel assertion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization

open Classical

noncomputable section

variable {M : RawIncidence}

private def traversalCut (schedule : M.Definition73AtomLinearization)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) : ℕ → M.Edge :=
  match walk with
  | .finish _ => fun count ↦
      if (schedule.indexOf start).val < count then top else incoming
  | @LineTraversal.step _ incoming _ _ child _ _ _ rest => fun count ↦
      if (schedule.indexOf child).val < count then traversalCut schedule rest count
      else incoming

private theorem traversalCut_of_le (schedule : M.Definition73AtomLinearization)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) {count : ℕ}
    (hcount : count ≤ (schedule.indexOf start).val) :
    traversalCut schedule walk count = incoming := by
  have notBefore : ¬ (schedule.indexOf start).val < count := Nat.not_lt.mpr hcount
  cases walk <;> simp only [traversalCut, ite_eq_right notBefore]

private theorem startIndex_le_of_mem_atoms (schedule : M.Definition73AtomLinearization)
    {incoming top : M.Edge} {start atom : M.Atom}
    (walk : M.LineTraversal incoming start top) (member : atom ∈ walk.atoms) :
    (schedule.indexOf start).val ≤ (schedule.indexOf atom).val := by
  induction walk generalizing atom with
  | finish serial =>
      simp only [LineTraversal.atoms, List.mem_singleton] at member
      subst atom
      exact le_rfl
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [LineTraversal.atoms, List.mem_cons] at member
      rcases member with rfl | member
      · exact le_rfl
      · exact (schedule.indexOf_lt_of_parentVia parentVia).le.trans (ih member)

private theorem traversalCut_recorded_transition
    (schedule : M.Definition73AtomLinearization)
    {incoming top lower upper : M.Edge} {start atom : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (member : (lower, atom, upper) ∈ walk.transitions) :
    traversalCut schedule walk (schedule.indexOf atom).val = lower ∧
      traversalCut schedule walk ((schedule.indexOf atom).val + 1) = upper := by
  induction walk with
  | finish serial =>
      simp only [LineTraversal.transitions, List.mem_singleton, Prod.mk.injEq] at member
      rcases member with ⟨rfl, rfl, rfl⟩
      simp only [traversalCut, lt_self_iff_false, ite_false, Nat.lt_succ_self, ite_true,
        and_self]
  | @step incoming bond top child parent serial parentVia rest ih =>
      simp only [LineTraversal.transitions, List.mem_cons] at member
      rcases member with head | tail
      · rcases head with ⟨rfl, rfl, rfl⟩
        constructor
        · exact traversalCut_of_le schedule (LineTraversal.step serial parentVia rest) le_rfl
        · dsimp only [traversalCut]
          rw [ite_eq_left (Nat.lt_succ_self _)]
          exact traversalCut_of_le schedule rest
            (Nat.succ_le_of_lt (schedule.indexOf_lt_of_parentVia parentVia))
      · have before : (schedule.indexOf child).val < (schedule.indexOf atom).val :=
          Nat.lt_of_lt_of_le (schedule.indexOf_lt_of_parentVia parentVia)
            (startIndex_le_of_mem_atoms schedule rest
              (rest.atom_mem_atoms_of_mem_transitions tail))
        have beforeSucc : (schedule.indexOf child).val < (schedule.indexOf atom).val + 1 :=
          before.trans (Nat.lt_succ_self _)
        simpa only [traversalCut, ite_eq_left before, ite_eq_left beforeSucc] using ih tail

private theorem traversalCut_succ_of_absent
    (schedule : M.Definition73AtomLinearization)
    {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top) (count : ℕ)
    (absent : ∀ atom ∈ walk.atoms, (schedule.indexOf atom).val ≠ count) :
    traversalCut schedule walk (count + 1) = traversalCut schedule walk count := by
  induction walk with
  | @finish incoming top atom serial =>
      have different := absent atom (by simp)
      have condition : (schedule.indexOf atom).val < count + 1 ↔
          (schedule.indexOf atom).val < count := by omega
      simp only [traversalCut, condition]
  | @step incoming bond top child parent serial parentVia rest ih =>
      have different := absent child (by simp)
      have condition : (schedule.indexOf child).val < count + 1 ↔
          (schedule.indexOf child).val < count := by omega
      by_cases before : (schedule.indexOf child).val < count
      · have beforeSucc := condition.mpr before
        simpa only [traversalCut, ite_eq_left before, ite_eq_left beforeSucc] using
          ih (fun atom member ↦ absent atom (List.mem_cons_of_mem child member))
      · have notBeforeSucc : ¬ (schedule.indexOf child).val < count + 1 :=
          fun h ↦ before (condition.mp h)
        simp only [traversalCut, ite_eq_right before, ite_eq_right notBeforeSucc]

private theorem serialAt_of_port_pair {atom : M.Atom} {lower upper : M.Port}
    (serial : M.Definition73SerialPairAt atom lower upper) :
    M.SerialAt atom (M.portEdge lower) (M.portEdge upper) := by
  refine ⟨M.edgeAtAtomOnBottom_portEdge serial.1, ?_, serial.2.2⟩
  rw [M.edgeAtAtomOnSide_iff]
  exact ⟨upper, ((M.mem_topPortsAt atom upper).mp serial.2.1).1,
    ((M.mem_topPortsAt atom upper).mp serial.2.1).2, rfl⟩

private theorem frontier_eq_traversalCut
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (line : M.Line) {start : M.Atom}
    (walk : M.LineTraversal (hpath.lineEnds.bottomEndOf line).1 start
      (hpath.lineEnds.topEndOf line).1)
    (coverage : walk.edges.toFinset = M.edgesOfLine line)
    (count : ℕ) (hcount : count ≤ M.atomCount) :
    schedule.definition73ScheduledFrontierEdges hpath presentations count hcount line =
      traversalCut schedule walk count := by
  have owner := hpath.lineEnds.lineOfEdge_bottomEndOf line
  have allAtoms (atom : M.Atom) : atom ∈ walk.atoms ↔ M.AtomOnLine atom line := by
    constructor
    · exact walk.atomOnLine_of_mem_atoms owner
    · intro onLine
      exact List.mem_toFinset.mp
        (M.atomsOnLine_subset_traversal_atoms hpath line walk coverage
          ((M.mem_atomsOnLine line atom).mpr onLine))
  revert hcount
  induction count with
  | zero =>
      intro hcount
      exact (traversalCut_of_le schedule walk (Nat.zero_le _)).symm
  | succ count ih =>
      intro hcount
      let index : Fin M.atomCount := ⟨count, Nat.lt_of_succ_le hcount⟩
      let current := schedule.atomAt index
      let presentation := presentations current
      have currentIndex : (schedule.indexOf current).val = count :=
        congrArg Fin.val (schedule.indexOf_atomAt index)
      let pair : M.BottomPortPair current :=
        ⟨presentation.bottomFirst, presentation.bottomSecond,
          presentation.bottomFirst_ne_second, presentation.bottomPortsAt_eq_pair⟩
      have different : M.lineOfEdge (M.portEdge presentation.bottomFirst) ≠
          M.lineOfEdge (M.portEdge presentation.bottomSecond) := pair.lineOfPortEdge_ne hpath
      by_cases member : current ∈ walk.atoms
      · obtain ⟨lower, upper, transition⟩ := walk.exists_transition_of_mem_atoms member
        have serial := walk.serialAt_of_mem_transitions transition
        have lowerOwner := walk.lineOfEdge_eq_of_mem_edges owner
          (walk.edges_mem_of_mem_transitions transition).1
        have cutAfter : traversalCut schedule walk (count + 1) = upper := by
          simpa only [currentIndex] using
            (traversalCut_recorded_transition schedule walk transition).2
        obtain ⟨port, atomEq, sideEq, edgeEq⟩ :=
          (M.edgeAtAtomOnSide_iff current .bottom lower).mp serial.1
        have portMember : port ∈ M.bottomPortsAt current :=
          (M.mem_bottomPortsAt current port).mpr ⟨atomEq, sideEq⟩
        rcases presentation.bottom_exhaustive port portMember with first | second
        · subst port
          have firstOwner : M.lineOfEdge (M.portEdge presentation.bottomFirst) = line :=
            (congrArg M.lineOfEdge edgeEq).trans lowerOwner
          have same := M.serialAt_edges_eq_of_same_atom_line hpath lowerOwner firstOwner
            serial (serialAt_of_port_pair presentation.first_serial)
          rw [definition73ScheduledFrontierEdges_succ, cutAfter, ← firstOwner,
            Function.update_of_ne different, Function.update_self]
          exact same.2.symm
        · subst port
          have secondOwner : M.lineOfEdge (M.portEdge presentation.bottomSecond) = line :=
            (congrArg M.lineOfEdge edgeEq).trans lowerOwner
          have same := M.serialAt_edges_eq_of_same_atom_line hpath lowerOwner secondOwner
            serial (serialAt_of_port_pair presentation.second_serial)
          rw [definition73ScheduledFrontierEdges_succ, cutAfter, ← secondOwner,
            Function.update_self]
          exact same.2.symm
      · have notOwner (port : M.Port) (portMember : port ∈ M.bottomPortsAt current) :
            line ≠ M.lineOfEdge (M.portEdge port) := by
          intro same
          exact member ((allAtoms current).mpr
            ⟨port, ((M.mem_bottomPortsAt current port).mp portMember).1, same.symm⟩)
        rw [definition73ScheduledFrontierEdges_succ,
          Function.update_of_ne (notOwner _ presentation.bottomSecond_mem),
          Function.update_of_ne (notOwner _ presentation.bottomFirst_mem),
          ih (Nat.le_trans (Nat.le_succ count) hcount)]
        symm
        apply traversalCut_succ_of_absent schedule walk count
        intro atom atomMember sameIndex
        have same : atom = current := by
          calc
            atom = schedule.atomAt (schedule.indexOf atom) :=
              (schedule.atomAt_indexOf atom).symm
            _ = schedule.atomAt index := congrArg schedule.atomAt (Fin.ext sameIndex)
            _ = current := rfl
        exact member (same ▸ atomMember)

/-- Immediately before an actual scheduled atom, every one of its literal
bottom ports is the current frontier edge of its original particle line.
The latest-writer assertion is derived from full actual path coverage. -/
theorem definition73ScheduledFrontierEdges_bottomPort
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (index : Fin M.atomCount) (port : M.Port)
    (portMember : port ∈ M.bottomPortsAt (schedule.atomAt index)) :
    schedule.definition73ScheduledFrontierEdges hpath presentations index.val
        (Nat.le_of_lt index.isLt) (M.lineOfEdge (M.portEdge port)) = M.portEdge port := by
  let line := M.lineOfEdge (M.portEdge port)
  have onLine : M.AtomOnLine (schedule.atomAt index) line :=
    ⟨port, ((M.mem_bottomPortsAt _ port).mp portMember).1, rfl⟩
  have nonempty : M.edgeForm (hpath.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
    intro empty
    have member := (M.mem_atomsOnLine line (schedule.atomAt index)).mpr onLine
    rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd hpath line empty] at member
    exact Finset.notMem_empty _ member
  obtain ⟨_, start, walk, _, _, coverage⟩ :=
    hpath.exists_traversal_of_bottom_not_emptyEnd line nonempty
  have member : schedule.atomAt index ∈ walk.atoms :=
    List.mem_toFinset.mp
      (M.atomsOnLine_subset_traversal_atoms hpath line walk coverage
        ((M.mem_atomsOnLine line _).mpr onLine))
  obtain ⟨lower, upper, transition⟩ := walk.exists_transition_of_mem_atoms member
  obtain ⟨actualUpper, actualSerial⟩ := hpath.exists_serialAt_portEdge portMember
  have lowerOwner := walk.lineOfEdge_eq_of_mem_edges
    (hpath.lineEnds.lineOfEdge_bottomEndOf line)
    (walk.edges_mem_of_mem_transitions transition).1
  have same := M.serialAt_edges_eq_of_same_atom_line hpath lowerOwner
    (show M.lineOfEdge (M.portEdge port) = line from rfl)
    (walk.serialAt_of_mem_transitions transition) actualSerial
  calc
    _ = traversalCut schedule walk index.val :=
      frontier_eq_traversalCut schedule hpath presentations line walk coverage _ _
    _ = lower := by
      simpa only [indexOf_atomAt] using
        (traversalCut_recorded_transition schedule walk transition).1
    _ = M.portEdge port := same.1

end

end Boltzmann.Molecule.RawIncidence.Definition73AtomLinearization
