module

public import Boltzmann.Molecule.LineCollisionGraph

/-!
# Exact skeleton-bond counting on each original particle line

Locked source: arXiv:2408.07818v3, printed page 93, Proposition 9.8 Part 3.
This is the missing exact line count in the comparison between original
C-cluster recollision ranks and the raw layer recollision number.


The actual lower endpoint of every skeleton bond supplies its unique
collision top port. A traversal induction finds the final C-atom on
every collision-bearing line: the remaining traversal contains only
O-atoms, so its outgoing edge belongs to the original top-end segment.
That segment cannot be a bond. The existing uniqueness theorem makes
it the one exceptional collision top port. Collision-free lines,
including O-only lines and original isolated empty lines, have no bonds.

No terminal O-deletion, supplied counting equality, global parent
acyclicity, or exclusion of parallel bonds or empty lines is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualLineSkeletonBondCount

noncomputable section

private theorem traversal_sameSegment_of_allO
    (M : RawIncidence) {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (allO : ∀ atom ∈ walk.atoms, M.atomKind atom = .O) :
    M.SameMaximalOvSegment incoming top := by
  revert allO
  induction walk with
  | @finish incoming top atom serial =>
      intro allO
      exact M.sameMaximalOvSegment_of_oSerialNext
        ⟨atom, allO atom (by simp), serial⟩
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro allO
      exact M.sameMaximalOvSegment_trans
        (M.sameMaximalOvSegment_of_oSerialNext
          ⟨child, allO child (by simp), serial⟩)
        (ih (fun atom member => allO atom (List.mem_cons_of_mem _ member)))

private theorem traversal_exists_last_collision
    (M : RawIncidence) {incoming top : M.Edge} {start : M.Atom}
    (walk : M.LineTraversal incoming start top)
    (hasCollision : ∃ atom ∈ walk.atoms, M.atomKind atom = .C) :
    ∃ (atom : M.Atom) (edge : M.Edge), M.atomKind atom = .C ∧
      M.EdgeAtAtomOnSide atom .top edge ∧ M.SameMaximalOvSegment edge top := by
  classical
  revert hasCollision
  induction walk with
  | @finish incoming top atom serial =>
      intro hasCollision
      obtain ⟨chosen, member, kind⟩ := hasCollision
      have same : chosen = atom := List.mem_singleton.mp member
      subst chosen
      exact ⟨atom, top, kind, serial.2.1, M.sameMaximalOvSegment_refl top⟩
  | @step incoming bond top child parent serial parentVia rest ih =>
      intro hasCollision
      by_cases remains : ∃ atom ∈ rest.atoms, M.atomKind atom = .C
      · exact ih remains
      · obtain ⟨chosen, member, kind⟩ := hasCollision
        simp only [RawIncidence.LineTraversal.atoms, List.mem_cons] at member
        rcases member with same | member
        · subst chosen
          have allO : ∀ atom ∈ rest.atoms, M.atomKind atom = .O := by
            intro atom member
            cases atomKind : M.atomKind atom with
            | C => exact False.elim (remains ⟨atom, member, atomKind⟩)
            | O => rfl
          exact ⟨child, bond, kind, serial.2.1,
            traversal_sameSegment_of_allO M rest allO⟩
        · exact False.elim (remains ⟨chosen, member, kind⟩)

private theorem bottom_nonempty_of_collision
    (M : RawIncidence) (path : M.LinePathWellFormed) (line : M.Line)
    (nonempty : (M.collisionsOnLine line).Nonempty) :
    M.edgeForm (path.lineEnds.bottomEndOf line).1 ≠ .emptyEnd := by
  intro empty
  obtain ⟨atom, member⟩ := nonempty
  have onLine : atom ∈ M.atomsOnLine line :=
    (M.mem_atomsOnLine line atom).mpr ((M.mem_collisionsOnLine line atom).mp member).1
  rw [M.atomsOnLine_eq_empty_of_bottom_emptyEnd path line empty] at onLine
  exact Finset.notMem_empty atom onLine

private theorem exists_nonbond_topPort
    (M : RawIncidence) (path : M.LinePathWellFormed) (line : M.Line)
    (nonempty : (M.collisionsOnLine line).Nonempty) :
    ∃ port ∈ M.collisionTopPortsOnLine line,
      M.cSkeletonEdgeForm path (M.maximalOvSegmentOf (M.portEdge port)) ≠ .bond := by
  classical
  have bottomNonempty := bottom_nonempty_of_collision M path line nonempty
  obtain ⟨topNonempty, start, walk, _, _, exhaustive⟩ :=
    path.exists_traversal_of_bottom_not_emptyEnd line bottomNonempty
  obtain ⟨chosen, chosenMember⟩ := nonempty
  obtain ⟨onLine, chosenKind⟩ := (M.mem_collisionsOnLine line chosen).mp chosenMember
  have inWalk : chosen ∈ walk.atoms := List.mem_toFinset.mp
    (M.atomsOnLine_subset_traversal_atoms path line walk exhaustive
      ((M.mem_atomsOnLine line chosen).mpr onLine))
  obtain ⟨atom, edge, kind, incident, sameTop⟩ :=
    traversal_exists_last_collision M walk ⟨chosen, inWalk, chosenKind⟩
  obtain ⟨port, portAtom, portSide, portEdge⟩ :=
    (M.edgeAtAtomOnSide_iff atom .top edge).mp incident
  have portMember : port ∈ M.collisionTopPortsOnLine line :=
    (M.mem_collisionTopPortsOnLine line port).mpr
      ⟨portSide, by rw [portAtom]; exact kind,
        by
          rw [portEdge]
          exact (M.lineOfEdge_eq_of_sameMaximalOvSegment sameTop).trans
            (path.lineEnds.lineOfEdge_topEndOf line)⟩
  refine ⟨port, portMember, ?_⟩
  intro form
  rw [portEdge] at form
  let bond : M.CSkeletonBond path := ⟨M.maximalOvSegmentOf edge, form⟩
  have sameLast : M.SameMaximalOvSegment edge
      (M.orientedCSkeletonEdge path (M.maximalOvSegmentOf edge)).lastEdge :=
    (M.mem_maximalOvSegmentEdges _ _).mp
      (M.lastEdge_mem_segment path (M.maximalOvSegmentOf edge))
  have lastEq : (M.orientedCSkeletonEdge path
      (M.maximalOvSegmentOf edge)).lastEdge = (path.lineEnds.topEndOf line).1 :=
    M.eq_of_sameMaximalOvSegment_of_no_next path
      (M.not_oSerialNext_lastEdge path
        (M.orientedCSkeletonEdge_isMaximal path (M.maximalOvSegmentOf edge)))
      (M.not_oSerialNext_of_topEnd path (path.lineEnds.topEndOf line).2 topNonempty)
      (M.sameMaximalOvSegment_trans (M.sameMaximalOvSegment_symm sameLast) sameTop)
  have upper : M.EdgeAtAtomOnSide (M.cSkeletonBondUpperCAtom path bond).1 .bottom
      (M.orientedCSkeletonEdge path (M.maximalOvSegmentOf edge)).lastEdge :=
    (M.mem_cAtomsAtEdgeSide _ _ _).mp (M.cSkeletonBondUpperCAtom_mem path bond)
  rw [lastEq] at upper
  exact path.not_edgeAtAtomOnSide_bottom_of_topEnd
    (path.lineEnds.topEndOf line).2 topNonempty _ upper

private theorem card_bond_topPorts_eq_bonds
    (M : RawIncidence) (path : M.LinePathWellFormed) (line : M.Line) :
    ((M.collisionTopPortsOnLine line).filter (fun port =>
      M.cSkeletonEdgeForm path (M.maximalOvSegmentOf (M.portEdge port)) = .bond)).card =
      (M.bondsOnLine path line).card := by
  classical
  refine Finset.card_bij (fun port _ => M.maximalOvSegmentOf (M.portEdge port))
    ?_ ?_ ?_
  · intro port member
    obtain ⟨portMember, form⟩ := Finset.mem_filter.mp member
    obtain ⟨_, _, onLine⟩ := (M.mem_collisionTopPortsOnLine line port).mp portMember
    refine Finset.mem_filter.mpr ⟨?_, form⟩
    exact Finset.mem_image.mpr
      ⟨M.portEdge port, (M.mem_edgesOfLine line _).mpr onLine, rfl⟩
  · intro first firstMember second secondMember same
    exact M.injOn_maximalOvSegmentOf_topPortEdge path line
      (Finset.mem_filter.mp firstMember).1 (Finset.mem_filter.mp secondMember).1 same
  · intro segment member
    obtain ⟨onLine, form⟩ := Finset.mem_filter.mp member
    let bond : M.CSkeletonBond path := ⟨segment, form⟩
    have lower : M.EdgeAtAtomOnSide (M.cSkeletonBondLowerCAtom path bond).1 .top
        (M.orientedCSkeletonEdge path segment).firstEdge :=
      (M.mem_cAtomsAtEdgeSide _ _ _).mp (M.cSkeletonBondLowerCAtom_mem path bond)
    obtain ⟨port, portAtom, portSide, portEdge⟩ :=
      (M.edgeAtAtomOnSide_iff _ _ _).mp lower
    have segmentEq : M.maximalOvSegmentOf (M.portEdge port) = segment := by
      apply Subtype.ext
      rw [portEdge]
      exact M.eq_of_mem_maximalOvSegments_of_mem
        (M.maximalOvSegmentEdges_mem_maximalOvSegments _) segment.2
        (M.self_mem_maximalOvSegmentEdges _) (M.firstEdge_mem_segment path segment)
    have portMember : port ∈ M.collisionTopPortsOnLine line :=
      (M.mem_collisionTopPortsOnLine line port).mpr
        ⟨portSide, by rw [portAtom]; exact (M.cSkeletonBondLowerCAtom path bond).2,
          by rw [portEdge]; exact (M.mem_ovSegmentsOfLine_iff path line segment).mp onLine⟩
    refine ⟨port, Finset.mem_filter.mpr ⟨portMember, ?_⟩, segmentEq⟩
    rw [segmentEq]
    exact form

/-- A collision-bearing original line has exactly one more collision than
skeleton bond. A collision-free line has no skeleton bond, so the same
formula retains its explicit one-unit correction. -/
theorem card_bondsOnLine_add_one_eq_collisions
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (line : M.Line) :
    (M.bondsOnLine path line).card + 1 =
      (M.collisionsOnLine line).card +
        if M.collisionsOnLine line = ∅ then 1 else 0 := by
  classical
  have bondCount := card_bond_topPorts_eq_bonds M path line
  have portCount := M.card_collisionTopPortsOnLine path top bottom line
  have split := Finset.card_filter_add_card_filter_not
    (s := M.collisionTopPortsOnLine line)
    (p := fun port =>
      M.cSkeletonEdgeForm path (M.maximalOvSegmentOf (M.portEdge port)) = .bond)
  rw [bondCount, portCount] at split
  by_cases empty : M.collisionsOnLine line = ∅
  · rw [empty, Finset.card_empty] at portCount
    rw [empty, Finset.card_empty] at split
    rw [ite_eq_left empty, empty, Finset.card_empty]
    omega
  · rw [ite_eq_right empty]
    have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    have bottomNonempty := bottom_nonempty_of_collision M path line nonempty
    have atMostOne : ((M.collisionTopPortsOnLine line).filter (fun port =>
        ¬ M.cSkeletonEdgeForm path (M.maximalOvSegmentOf (M.portEdge port)) = .bond)).card
        ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro first firstMember second secondMember
      obtain ⟨firstOn, firstNot⟩ := Finset.mem_filter.mp firstMember
      obtain ⟨secondOn, secondNot⟩ := Finset.mem_filter.mp secondMember
      exact M.eq_of_collisionTopPorts_of_not_bond path bottomNonempty
        firstOn secondOn firstNot secondNot
    have positive : 0 < ((M.collisionTopPortsOnLine line).filter (fun port =>
        ¬ M.cSkeletonEdgeForm path (M.maximalOvSegmentOf (M.portEdge port)) = .bond)).card := by
      obtain ⟨port, member, notBond⟩ := exists_nonbond_topPort M path line nonempty
      exact Finset.card_pos.mpr ⟨port, Finset.mem_filter.mpr ⟨member, notBond⟩⟩
    have nonbondCount : ((M.collisionTopPortsOnLine line).filter (fun port =>
        ¬ M.cSkeletonEdgeForm path (M.maximalOvSegmentOf (M.portEdge port)) = .bond)).card
        = 1 := Nat.le_antisymm atMostOne positive
    rw [nonbondCount] at split
    simpa only [Nat.add_zero] using split

/-- Exact global skeleton-bond/line count, with the original collision-free
lines retained. Together with the component identity this removes the
global skeleton-versus-collision-line-graph rank discrepancy. -/
theorem card_skeletonBond_add_lines_eq_twice_collisions_add_free
    (M : RawIncidence) (path : M.LinePathWellFormed)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    Fintype.card (M.CSkeletonBond path) + Fintype.card M.Line =
      2 * Fintype.card M.CAtom + M.collisionFreeLines.card := by
  classical
  have handshake : (∑ line : M.Line, (M.collisionsOnLine line).card) =
      2 * Fintype.card M.CAtom := by
    rw [← M.sum_card_incidentEdges_cCollisionLineGraph path bottom]
    exact (Finset.sum_congr rfl fun line _ =>
      M.card_incidentEdges_eq_card_collisionsOnLine path top bottom line).symm
  have freeCount : (∑ line : M.Line,
      if M.collisionsOnLine line = ∅ then 1 else 0) = M.collisionFreeLines.card := by
    rw [Finset.sum_boole]
    rfl
  have summed : (∑ line : M.Line, ((M.bondsOnLine path line).card + 1)) =
      ∑ line : M.Line, ((M.collisionsOnLine line).card +
        if M.collisionsOnLine line = ∅ then 1 else 0) :=
    Finset.sum_congr rfl
      (fun line _ => card_bondsOnLine_add_one_eq_collisions M path top bottom line)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Nat.mul_one] at summed
  rw [← M.card_cSkeletonBond_eq_sum_card_bondsOnLine path, handshake, freeCount] at summed
  exact summed

end

end Boltzmann.Molecule.ActualLineSkeletonBondCount
