module

public import Boltzmann.Molecule.Cutting.Prop1218StageFiveLiveFocus

/-!
# The first actual cut of a Stage 5 upper phase

A degree-three anchor pairs with a current degree-three ov-neighbour when
one exists, and is cut alone otherwise. Both possibilities are recorded
in the original Run at the unchanged whole state. The pair is 33A: erase
its child in the defining shape test, leaving degree two at its parent
with all C-fixed ports on the bottom side.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

attribute [local instance] Classical.propDecidable

/-- The source first-cut rule uses the current whole-state neighbour test. -/
inductive proposition1218StageFiveFirstCut (M : RawIncidence)
    (S : Finset M.Atom) (n : M.Atom) : Finset M.Atom → Prop
  | single (noNeighbour : ¬ M.HasDegThreeOvNeighbour S n) :
      proposition1218StageFiveFirstCut M S n {n}
  | pair {k : M.Atom} (alive : k ∈ S) (different : k ≠ n)
      (degree : M.degreeIn S k = 3)
      (adjacent : M.OvParentIn S k n ∨ M.OvParentIn S n k) :
      proposition1218StageFiveFirstCut M S n {n, k}

/-- A no-C-top degree-three parent/child pair has its original 33A shape.
The degree-two test erases the child and retains the parent. -/
theorem p1218_pieceIsThirtyThreeA_of_upper_ovParent_in
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {S L : Finset M.Atom} (noTop : M.NoCTopFixedEndIn S L)
    {m k : M.Atom} (member : m ∈ L) (parentDegree : M.degreeIn S m = 3)
    (childDegree : M.degreeIn S k = 3) (parent : M.OvParentIn S m k) :
    M.PieceIsThirtyThreeA S {m, k} := by
  classical
  have alive := (M.mem_of_ovParentIn parent).1
  obtain ⟨p, owner, side, intact, different, sees⟩ := parent
  obtain ⟨q, qOwner, qSide, same, qSees⟩ := M.exists_top_port_of_seesAtom_bottom side sees
  have qIntact : M.SegmentIntact S (M.portEdge q) := (M.segmentIntact_congr S same).mp intact
  have qSees' : M.SeesAtom q m := by rw [← owner]; exact qSees
  have mMember : m ∈ ({m, k} : Finset M.Atom) := by simp
  have kMember : k ∈ ({m, k} : Finset M.Atom) := by simp
  have bond : M.PieceBondBetween S {m, k} m k := by
    refine ⟨p, q, owner, qOwner, ?_, ?_, sees, qSees'⟩
    · exact M.piecePortForm_eq_bond_of_seesAtom path intact kMember
        (by rw [owner]; exact different) sees
    · exact M.piecePortForm_eq_bond_of_seesAtom path qIntact mMember
        (by rw [qOwner]; exact different.symm) qSees'
  have thirty : M.PieceIsThirtyThree S {m, k} := by
    refine ⟨m, k, different.symm, rfl, bond, ?_, ?_⟩
    · rw [M.pieceDegree_eq_degreeIn path regular mMember]; exact parentDegree
    · rw [M.pieceDegree_eq_degreeIn path regular kMember]; exact childDegree
  refine ⟨thirty, k, m, different, Finset.pair_comm _ _, ?_⟩
  have retained : m ∈ S.erase k := Finset.mem_erase.mpr ⟨different.symm, alive⟩
  obtain ⟨r, _, newly, _, isC⟩ := M.exists_mem_newlyFixedPortsAt_of_live path regular
    (T := S.erase k) owner intact (M.mem_segmentAtoms_of_seesAtom sees) different (by simp)
  have atMost : (M.newlyFixedPortsAt S (S.erase k) m).card ≤ 1 :=
    M.card_newlyFixedPortsAt_erase_le_one path acyclic noTwo different.symm
  have law := M.degreeIn_add_card_newlyFixedPortsAt path regular (Finset.erase_subset k S) retained
  have positive := Finset.card_pos.mpr ⟨r, newly⟩
  have two : M.degreeIn (S.erase k) m = 2 := by omega
  refine M.pieceIsTwoAt_of_degreeIn_two path acyclic regular retained two ?_
  intro kind
  refine ⟨M.portSide p, fun z zOwner fixed => ?_⟩
  by_cases old : M.portForm S z = .nonemptyEnd .fixed
  · rw [side]
    cases zSide : M.portSide z with
    | bottom => rfl
    | top => exact False.elim (noTop z (zOwner ▸ member) (zOwner ▸ kind) zSide old)
  · have member := (M.mem_newlyFixedPortsAt S (S.erase k) m z).mpr ⟨zOwner, old, fixed⟩
    have equal : z = r := Finset.card_le_one.mp atMost z member r newly
    rw [equal, isC kind]

/-- The whole-state special case retains the original first-cut interface. -/
theorem p1218_pieceIsThirtyThreeA_of_upper_ovParent
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {S : Finset M.Atom} (noTop : M.NoCTopFixedEndIn S S)
    {m k : M.Atom} (parentDegree : M.degreeIn S m = 3)
    (childDegree : M.degreeIn S k = 3) (parent : M.OvParentIn S m k) :
    M.PieceIsThirtyThreeA S {m, k} :=
  p1218_pieceIsThirtyThreeA_of_upper_ovParent_in path acyclic regular noTwo
    noTop (M.mem_of_ovParentIn parent).1 parentDegree childDegree parent

/-- Both branches of the actual first cut have their original elementary
shape, measured before any other atom is removed. -/
theorem p1218_stageFive_firstCut_shape
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {S B : Finset M.Atom} (noTop : M.NoCTopFixedEndIn S S)
    {n : M.Atom} (degree : M.degreeIn S n = 3)
    (cut : M.proposition1218StageFiveFirstCut S n B) :
    M.PieceIsThree S B ∨ M.PieceIsThirtyThreeA S B := by
  classical
  cases cut with
  | single _ => exact Or.inl (M.pieceIsThree_of_degreeIn_eq_three path regular degree)
  | @pair k _ _ partnerDegree adjacent =>
      apply Or.inr
      rcases adjacent with parent | child
      · rw [Finset.pair_comm]
        exact p1218_pieceIsThirtyThreeA_of_upper_ovParent path acyclic regular noTwo
          noTop partnerDegree degree parent
      · exact p1218_pieceIsThirtyThreeA_of_upper_ovParent path acyclic regular noTwo
          noTop degree partnerDegree child

/-- The source neighbour test constructs one original elementary Run.
Its literal list, complement, zero Four cost and exact 33A indicator all
refer to this same chosen cut. -/
theorem p1218_stageFive_firstCut_run
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    {S : Finset M.Atom} (noTop : M.NoCTopFixedEndIn S S)
    {n : M.Atom} (alive : n ∈ S) (degree : M.degreeIn S n = 3) :
    ∃ (B : Finset M.Atom) (Q : M.proposition1217Run),
      M.proposition1218StageFiveFirstCut S n B ∧ n ∈ B ∧ B ⊆ S ∧
      Q.start = S ∧ Q.steps = [(S, B)] ∧ Q.remaining = S \ B ∧
      (M.PieceIsThree S B ∨ M.PieceIsThirtyThreeA S B) ∧ Q.fourCount = 0 ∧
      Q.thirtyThreeACount = (if M.HasDegThreeOvNeighbour S n then 1 else 0) := by
  classical
  obtain ⟨B, cut⟩ : ∃ B, M.proposition1218StageFiveFirstCut S n B := by
    by_cases neighbour : M.HasDegThreeOvNeighbour S n
    · obtain ⟨k, member, different, partnerDegree, adjacent⟩ := neighbour
      exact ⟨{n, k}, .pair member different partnerDegree adjacent⟩
    · exact ⟨{n}, .single neighbour⟩
  have member : n ∈ B := by cases cut <;> simp
  have subset : B ⊆ S := by
    cases cut with
    | single _ => exact Finset.singleton_subset_iff.mpr alive
    | pair partner _ _ _ =>
        exact Finset.insert_subset_iff.mpr ⟨alive, Finset.singleton_subset_iff.mpr partner⟩
  have shape := p1218_stageFive_firstCut_shape path acyclic regular noTwo noTop degree cut
  have elementary : M.PieceIsElementary S B := shape.elim
    M.pieceIsElementary_of_pieceIsThree M.pieceIsElementary_of_pieceIsThirtyThreeA
  let Q : M.proposition1217Run := {
    start := S
    steps := [(S, B)]
    piece_subset := by simpa only [List.mem_singleton, forall_eq] using subset
    elementary := by simpa only [List.mem_singleton, forall_eq] using elementary
    chain := by simp
    head := by simp }
  have notFour : ¬ M.PieceIsFour S B := by
    rintro ⟨m, equal, full⟩
    have same : n = m := Finset.mem_singleton.mp (equal ▸ member)
    have current := M.pieceDegree_eq_degreeIn path regular (S := S) member
    rw [same] at current degree
    omega
  have pairIff : M.PieceIsThirtyThreeA S B ↔ M.HasDegThreeOvNeighbour S n := by
    cases cut with
    | single absent =>
        constructor
        · intro pair
          have size := M.card_eq_two_of_pieceIsThirtyThree pair.1
          simp only [Finset.card_singleton] at size
          omega
        · exact fun h => False.elim (absent h)
    | pair partner different partnerDegree adjacent =>
        have present : M.HasDegThreeOvNeighbour S n := ⟨_, partner, different, partnerDegree, adjacent⟩
        exact ⟨fun _ => present, fun _ => (p1218_stageFive_firstCut_shape path acyclic regular noTwo
          noTop degree (.pair partner different partnerDegree adjacent)).resolve_left (by
            rintro ⟨a, equal, _⟩
            have sizes := congrArg Finset.card equal
            rw [Finset.card_pair different.symm, Finset.card_singleton] at sizes
            omega)⟩
  refine ⟨B, Q, cut, member, subset, rfl, rfl, rfl, shape, ?_, ?_⟩
  · simp [proposition1217Run.fourCount, Q, notFour]
  · simp [proposition1217Run.thirtyThreeACount, Q, pairIff]

/-- A partner may leave the two-mark region, but its intact segment keeps
it inside the selected union of whole current components. -/
theorem p1218_stageFive_firstCut_subset_hull
    (path : M.LinePathWellFormed) {S X B : Finset M.Atom} {n : M.Atom}
    (member : n ∈ M.proposition1218StageTwoComponentHull S S X)
    (cut : M.proposition1218StageFiveFirstCut S n B) :
    B ⊆ M.proposition1218StageTwoComponentHull S S X := by
  classical
  cases cut with
  | single _ => exact Finset.singleton_subset_iff.mpr member
  | @pair k alive _ _ adjacent =>
      let V : M.proposition1217UD :=
        ⟨S, ∅, S, Finset.empty_union _, Finset.disjoint_empty_left _⟩
      have noReverse : ∀ x ∈ V.lower, ∀ y ∈ V.upper, ¬ M.Parent x y := by
        intro _ _ y empty
        exact False.elim (Finset.notMem_empty y empty)
      have same : k ∈ M.proposition1218StageTwoLowerComponent S S n :=
        p1218_component_ovNeighbour path (U := V) noReverse (Finset.Subset.refl S)
          (p1218_lowerComponent_self (p1218_componentHull_subset S S X member))
          alive (adjacent.elim Or.inr Or.inl)
      exact Finset.insert_subset_iff.mpr ⟨member, Finset.singleton_subset_iff.mpr
        (p1218_lowerComponent_subset_componentHull member same)⟩

end Boltzmann.Molecule.RawIncidence
