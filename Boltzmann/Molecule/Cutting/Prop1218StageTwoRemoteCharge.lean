module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoGoodComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoRemoteComponents
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFirstTouch

/-!
# Actual whole-segment first-contact charges in a region cycle

Every remote old marked component is assigned to the chronological first
cut touching its chosen entire maximal segment. The source forest and
full-boundary component geometry protect its old mark until that contact.
The cut is an actual 33A, or an actual singleton in A that had degree four
at cycle entry and degree two when cut. Both weights are computed on the
same recorded region prefix, with no replacement execution.

A single permitted pair can first touch three remote segments. Therefore
no per-pair capacity two is asserted here. The exact indexed weights are
the necessary input to the remaining global counting argument in (13.9).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The exceptional event is an actual degree-two singleton in the original
region, at an atom that had degree four in the cycle-entry whole state. -/
def proposition1218StageTwoRemoteException (M : RawIncidence)
    (S A T B : Finset M.Atom) : Prop :=
  ∃ a ∈ A, B = {a} ∧ M.degreeIn S a = 4 ∧ M.degreeIn T a = 2

/-- A remote exceptional singleton cannot also be an actual 33A piece. -/
theorem p1218_remoteException_not_pair {S A T B : Finset M.Atom}
    (exception : M.proposition1218StageTwoRemoteException S A T B) :
    ¬ M.PieceIsThirtyThreeA T B := by
  obtain ⟨a, _, rfl, _, _⟩ := exception
  intro pair
  have card := M.card_eq_two_of_pieceIsThirtyThree pair.1
  simp at card

/-- Before the attachment is touched, an actual source action cannot
remove an atom of its still-intact remaining component. -/
theorem p1218_remoteComponent_action_preserved
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hnoTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y)
    (ready : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    {q : M.Atom} (hq : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A)
    {e : M.Edge} (oldIntact : M.SegmentIntact U.state e)
    (qSegment : q ∈ M.segmentAtoms e) (meets : ∃ a ∈ A, a ∈ M.segmentAtoms e)
    {T B : Finset M.Atom} (subset : T ⊆ U.state) (upper : U.upper ⊆ T)
    (keep : M.proposition1218StageTwoBoundaryComponent U.state U.lower A q ⊆ T)
    (intact : M.SegmentIntact T e)
    (action : M.proposition1218StageTwoRegionAction U.lower A T B)
    (untouched : Disjoint B (M.segmentAtoms e)) :
    M.proposition1218StageTwoBoundaryComponent U.state U.lower A q ⊆ T \ B := by
  intro r member
  refine Finset.mem_sdiff.mpr ⟨keep member, ?_⟩
  have outside : r ∉ A :=
    (Finset.mem_sdiff.mp (p1218_boundaryComponent_subset U.state U.lower A q member)).2
  intro cut
  cases action with
  | @single m selected _ _ _ _ =>
      exact outside (Finset.mem_singleton.mp cut ▸ selected)
  | @pair m k selected _ _ _ _ _ adjacent _ =>
      rcases Finset.mem_insert.mp cut with equal | partner
      · exact outside (equal ▸ selected)
      · have equal : r = k := Finset.mem_singleton.mp partner
        subst r
        have anchor := p1218_remoteComponent_adjacent_eq_anchor hpath hnoTwo hbond
          forest hno hA nonempty connected hq subset member selected adjacent
        exact Finset.disjoint_left.mp untouched (by simp) (anchor ▸ qSegment)
  | @cleanup m _ degree _ =>
      have equal : r = m := Finset.mem_singleton.mp cut
      subst r
      have same := p1218_remoteComponent_degree_eq hpath hreg hnoTwo hbond forest hno
        hA nonempty connected hq oldIntact qSegment meets subset upper keep intact member
      have lower := (Finset.mem_sdiff.mp
        (p1218_boundaryComponent_subset U.state U.lower A q member)).1
      exact ready m lower (same.symm.trans degree)

/-- Induction over a literal chronological prefix supplies the component
survival condition internally. No later endpoint is used to infer it. -/
theorem p1218_remoteComponent_prefix_preserved
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hnoTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y)
    (ready : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    {q : M.Atom} (hq : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A)
    {e : M.Edge} (oldIntact : M.SegmentIntact U.state e)
    (qSegment : q ∈ M.segmentAtoms e) (meets : ∃ a ∈ A, a ∈ M.segmentAtoms e)
    (steps : List (Finset M.Atom × Finset M.Atom)) (T : Finset M.Atom)
    (chain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = T)
    (actions : ∀ sa ∈ steps, M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2)
    (untouched : ∀ sa ∈ steps, Disjoint sa.2 (M.segmentAtoms e))
    (subset : T ⊆ U.state) (upper : U.upper ⊆ T)
    (keep : M.proposition1218StageTwoBoundaryComponent U.state U.lower A q ⊆ T)
    (intact : M.SegmentIntact T e) :
    M.proposition1218StageTwoBoundaryComponent U.state U.lower A q ⊆
      M.proposition1217Remaining T steps := by
  induction steps generalizing T with
  | nil => exact keep
  | cons sa rest ih =>
      have state : sa.1 = T := head sa (by simp)
      have action : M.proposition1218StageTwoRegionAction U.lower A T sa.2 :=
        state ▸ actions sa List.mem_cons_self
      have avoid := untouched sa List.mem_cons_self
      have nextKeep := p1218_remoteComponent_action_preserved hpath hreg hnoTwo hbond
        forest hno hA nonempty connected ready hq oldIntact qSegment meets
        subset upper keep intact action avoid
      have nextUpper : U.upper ⊆ T \ sa.2 := by
        intro a member
        refine Finset.mem_sdiff.mpr ⟨upper member, ?_⟩
        intro cut
        exact Finset.disjoint_left.mp U.disjoint_parts member
          (Finset.mem_inter.mp (p1218_regionAction_subset action cut)).1
      have nextIntact : M.SegmentIntact (T \ sa.2) e := by
        intro a member
        exact Finset.mem_sdiff.mpr ⟨intact member,
          fun cut => Finset.disjoint_left.mp avoid cut member⟩
      obtain ⟨link, tailChain⟩ := List.isChain_cons.mp chain
      have tailHead : ∀ sb ∈ rest.head?, sb.1 = T \ sa.2 := by
        intro sb member
        exact (link sb member).trans (congrArg (fun X => X \ sa.2) state)
      exact ih (T \ sa.2) tailChain tailHead
        (fun sb member => actions sb (List.mem_cons_of_mem _ member))
        (fun sb member => untouched sb (List.mem_cons_of_mem _ member))
        (Finset.sdiff_subset.trans subset) nextUpper nextKeep nextIntact

/-- At any actual first contact with a whole attachment segment, every
atom of its anchored component still has its entry degree. -/
theorem p1218_remoteComponent_degree_at_firstTouch
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (hnoTwo : M.NoTwoOvSegments) (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A : Finset M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (hA : A ⊆ U.lower) (nonempty : A.Nonempty)
    (connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y)
    (ready : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    {q : M.Atom} (hq : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A)
    {e : M.Edge} (oldIntact : M.SegmentIntact U.state e)
    (qSegment : q ∈ M.segmentAtoms e) (meets : ∃ a ∈ A, a ∈ M.segmentAtoms e)
    (R : M.proposition1217Run) (start : R.start = U.state)
    (actions : ∀ sa ∈ R.steps, M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2)
    {before after : List (Finset M.Atom × Finset M.Atom)}
    {sa : Finset M.Atom × Finset M.Atom}
    (pieces : R.steps = before ++ sa :: after)
    (untouched : ∀ sb ∈ before, Disjoint sb.2 (M.segmentAtoms e))
    (state : sa.1 = M.proposition1217Remaining R.start before)
    (intact : M.SegmentIntact sa.1 e)
    {r : M.Atom}
    (member : r ∈ M.proposition1218StageTwoBoundaryComponent U.state U.lower A q) :
    M.degreeIn sa.1 r = M.degreeIn U.state r := by
  have beforeMem : ∀ sb ∈ before, sb ∈ R.steps := by
    intro sb entry
    rw [pieces]
    exact List.mem_append_left _ entry
  have beforeChain := (pieces ▸ R.chain).left_of_append
  have beforeHead : ∀ sb ∈ before.head?, sb.1 = U.state := by
    intro sb entry
    have inHead : sb ∈ R.steps.head? := by
      rw [pieces]
      cases before with
      | nil => simp at entry
      | cons x xs => simpa only [List.cons_append, List.head?_cons] using entry
    exact (R.head sb inHead).trans start
  have beforeActions := fun sb entry => actions sb (beforeMem sb entry)
  have initialKeep :
      M.proposition1218StageTwoBoundaryComponent U.state U.lower A q ⊆ U.state :=
    (p1218_boundaryComponent_subset U.state U.lower A q).trans
      (Finset.sdiff_subset.trans (proposition1217_lower_subset_state U))
  have keep := p1218_remoteComponent_prefix_preserved hpath hreg hnoTwo hbond forest hno
    hA nonempty connected ready hq oldIntact qSegment meets before U.state
    beforeChain beforeHead beforeActions untouched (Finset.Subset.refl U.state)
    (proposition1217_upper_subset_state U) initialKeep oldIntact
  have currentKeep : M.proposition1218StageTwoBoundaryComponent U.state U.lower A q ⊆ sa.1 := by
    simpa only [state, start] using keep
  have currentSubset : sa.1 ⊆ U.state := by
    rw [state, start]
    exact p1218_remaining_subset _ _
  have currentUpper : U.upper ⊆ sa.1 := by
    have lowerCuts : ∀ sb ∈ before, sb.2 ⊆ U.lower :=
      fun sb entry => (p1218_regionAction_subset (beforeActions sb entry)).trans
        Finset.inter_subset_left
    have outside := p1218_remaining_outside U.lower U.state before lowerCuts
    rw [p1218_state_sdiff_lower] at outside
    intro a entry
    rw [state, start]
    exact (Finset.mem_sdiff.mp (outside.symm ▸ entry)).1
  exact p1218_remoteComponent_degree_eq hpath hreg hnoTwo hbond forest hno hA nonempty
    connected hq oldIntact qSegment meets currentSubset currentUpper currentKeep intact member

/-- A real chronological first-contact record for one remote old
component. The prefix length is its index in the original run. -/
structure proposition1218StageTwoRemoteContact (M : RawIncidence)
    (S L A : Finset M.Atom) (R : M.proposition1217Run)
    (c : ↥(M.proposition1218StageTwoRemoteComponents S L A)) where
  before : List (Finset M.Atom × Finset M.Atom)
  cut : Finset M.Atom × Finset M.Atom
  after : List (Finset M.Atom × Finset M.Atom)
  pieces : R.steps = before ++ cut :: after
  touch : (cut.2 ∩ M.segmentAtoms
    (M.proposition1218StageTwoRemoteChoice S L A c).edge).Nonempty
  earlier : ∀ sa ∈ before, Disjoint sa.2 (M.segmentAtoms
    (M.proposition1218StageTwoRemoteChoice S L A c).edge)
  state : cut.1 = M.proposition1217Remaining R.start before
  intact : M.SegmentIntact cut.1
    (M.proposition1218StageTwoRemoteChoice S L A c).edge
  classified : M.PieceIsThirtyThreeA cut.1 cut.2 ∨
    M.proposition1218StageTwoRemoteException S A cut.1 cut.2

/-- The assigned cut is a member of the same actual step list. -/
theorem p1218_remoteContact_mem {S L A : Finset M.Atom} {R : M.proposition1217Run}
    {c : ↥(M.proposition1218StageTwoRemoteComponents S L A)}
    (contact : M.proposition1218StageTwoRemoteContact S L A R c) :
    contact.cut ∈ R.steps := by
  rw [contact.pieces]
  exact List.mem_append_right _ List.mem_cons_self

/-- The contact's displayed prefix determines a valid chronological index. -/
theorem p1218_remoteContact_index {S L A : Finset M.Atom} {R : M.proposition1217Run}
    {c : ↥(M.proposition1218StageTwoRemoteComponents S L A)}
    (contact : M.proposition1218StageTwoRemoteContact S L A R c) :
    contact.before.length < R.steps.length ∧
      R.steps[contact.before.length]? = some contact.cut := by
  rw [contact.pieces]
  simp

/-- Each remote old component has a first whole-segment contact in the
same region prefix. The actual source action at that contact is a pair,
or an old-four/current-two singleton inside the original A. -/
theorem p1218_remote_contact_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed)
    {U : M.proposition1217UD} {A : Finset M.Atom} {n : M.Atom}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (ready : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2)
    (R : M.proposition1217Run) (start : R.start = U.state)
    (finish : R.remaining = U.state \ M.proposition1218StageTwoGoodClosure U.state U.lower A)
    (confined : ∀ sa ∈ R.steps,
      sa.2 ⊆ M.proposition1218StageTwoGoodClosure U.state U.lower A)
    (actions : ∀ sa ∈ R.steps, M.proposition1218StageTwoRegionAction U.lower A sa.1 sa.2)
    (c : ↥(M.proposition1218StageTwoRemoteComponents U.state U.lower A)) :
    Nonempty (M.proposition1218StageTwoRemoteContact U.state U.lower A R c) := by
  classical
  let data := M.proposition1218StageTwoRemoteChoice U.state U.lower A c
  have hA : A ⊆ U.lower := selection.region.subsetLarge.trans
    (p1218_componentHull_subset U.state U.lower _)
  have nonempty : A.Nonempty := ⟨n, selection.anchor_mem⟩
  have connected : ∀ x y : M.AtomIn A,
      M.proposition1218SameOvComponentWithin U.state A x y :=
    fun x y => p1218_postCutSameComponent_ovConnected hpath (selection.region.connected x y)
  have noBottom := p1218_nextAnchor_noBottom htop hbottom
    (p1218_nextAnchor_of_initialSelection selection)
  have markLower := p1218_stageTwoDegreeThree_subset U.state U.lower data.mark.2
  have markBoundary : data.mark.1 ∈
      M.proposition1218StageTwoOvBoundary U.state U.lower A :=
    (p1218_mem_stageTwoOvBoundary U.state U.lower A data.mark.1).mpr
      ⟨Finset.mem_sdiff.mpr ⟨markLower, data.mark_outside⟩,
        data.regionAtom, data.region_mem, data.adjacent⟩
  have meets : ∃ a ∈ A, a ∈ M.segmentAtoms data.edge :=
    ⟨data.regionAtom, data.region_mem, data.region_mem_segment⟩
  have hit : (M.segmentAtoms data.edge ∩ (R.start \ R.remaining)).Nonempty := by
    refine ⟨data.regionAtom, Finset.mem_inter.mpr ⟨data.region_mem_segment, ?_⟩⟩
    rw [start, finish]
    exact Finset.mem_sdiff.mpr
      ⟨proposition1217_lower_subset_state U (hA data.region_mem), fun remains =>
        (Finset.mem_sdiff.mp remains).2
          (p1218_subset_goodClosure U.state U.lower A data.region_mem)⟩
  have originalIntact : M.SegmentIntact R.start data.edge := start.symm ▸ data.intact
  obtain ⟨before, sa, after, pieces, touch, earlier, state, intact⟩ :=
    p1218_run_segment_firstTouch R originalIntact hit
  have recorded : sa ∈ R.steps := by
    rw [pieces]
    exact List.mem_append_right _ List.mem_cons_self
  have degreeAt (q : M.Atom)
      (boundary : q ∈ M.proposition1218StageTwoOvBoundary U.state U.lower A)
      (segment : q ∈ M.segmentAtoms data.edge) :
      M.degreeIn sa.1 q = M.degreeIn U.state q := by
    exact p1218_remoteComponent_degree_at_firstTouch hpath hreg hnoTwo hbond forest hno
      hA nonempty connected ready boundary data.intact segment meets R start actions
      pieces earlier state intact (p1218_boundaryComponent_self
        (p1218_stageTwoOvBoundary_subset U.state U.lower A boundary))
  have markDegree : M.degreeIn sa.1 data.mark.1 = 3 :=
    (degreeAt data.mark.1 markBoundary data.mark_mem_segment).trans
      (Finset.mem_filter.mp data.mark.2).2
  have oldFour {a : M.Atom} (member : a ∈ A)
      (segment : a ∈ M.segmentAtoms data.edge) : M.degreeIn U.state a = 4 :=
    p1218_remoteAttachment_region_degree_four hpath hacyclic hreg htop hbottom
      (proposition1217_lower_subset_state U) hA noBottom ready c.2 data member segment
  have classification : M.PieceIsThirtyThreeA sa.1 sa.2 ∨
      M.proposition1218StageTwoRemoteException U.state A sa.1 sa.2 := by
    have source := actions sa recorded
    generalize cutEq : sa.2 = cutSet at source
    rw [cutEq] at touch
    cases source with
    | @single m selected member degree noPair _ =>
        have mSegment : m ∈ M.segmentAtoms data.edge := by
          obtain ⟨a, ha⟩ := touch
          obtain ⟨cut, segment⟩ := Finset.mem_inter.mp ha
          exact Finset.mem_singleton.mp cut ▸ segment
        have two : M.degreeIn sa.1 m = 2 := by
          rcases degree with two | three
          · exact two
          · have ne : data.mark.1 ≠ m := fun equal => data.mark_outside (equal ▸ selected)
            have adjacent := M.ovParentIn_or_of_common_segment hpath intact
              data.mark_mem_segment mSegment ne
            exact False.elim (noPair ⟨three, data.mark.1,
              Finset.mem_inter.mpr ⟨markLower, intact data.mark_mem_segment⟩,
              ne, markDegree, adjacent⟩)
        exact Or.inr ⟨m, selected, rfl, oldFour selected mSegment, two⟩
    | pair _ _ _ _ _ _ _ shape => exact Or.inl shape
    | @cleanup m member degree _ =>
        have mSegment : m ∈ M.segmentAtoms data.edge := by
          obtain ⟨a, ha⟩ := touch
          obtain ⟨cut, segment⟩ := Finset.mem_inter.mp ha
          exact Finset.mem_singleton.mp cut ▸ segment
        by_cases selected : m ∈ A
        · exact Or.inr ⟨m, selected, rfl, oldFour selected mSegment, degree⟩
        · have inClosure : m ∈ M.proposition1218StageTwoGoodClosure U.state U.lower A :=
            confined sa recorded (by simp [cutEq])
          have oldMark := p1218_goodHull_subset U.state U.lower A
            ((Finset.mem_union.mp inClosure).resolve_left selected)
          have ne : m ≠ data.regionAtom := fun equal => selected (equal ▸ data.region_mem)
          have adjacent := M.ovParentIn_or_of_common_segment hpath data.intact
            mSegment data.region_mem_segment ne
          have boundary := (p1218_mem_stageTwoOvBoundary U.state U.lower A m).mpr
            ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp member).1, selected⟩,
              data.regionAtom, data.region_mem, adjacent⟩
          have same := degreeAt m boundary mSegment
          have three := (Finset.mem_filter.mp oldMark).2
          omega
  exact ⟨⟨before, sa, after, pieces, touch, earlier, state, intact, classification⟩⟩

/-- The number of remote component contacts assigned to this actual cut.
The assignment will be derived from chronological first contacts. -/
noncomputable def proposition1218StageTwoContactWeight {ι : Type*} [Fintype ι]
    (events : ι → Finset M.Atom × Finset M.Atom)
    (sa : Finset M.Atom × Finset M.Atom) : ℕ := by
  classical
  exact (Finset.univ.filter fun c => events c = sa).card

/-- The weight carried by the actual 33A records in this very run. It is
not identified with the unweighted number of 33A cuts. -/
noncomputable def proposition1218StageTwoPairContactWeight {ι : Type*} [Fintype ι]
    (R : M.proposition1217Run) (events : ι → Finset M.Atom × Finset M.Atom) : ℕ := by
  classical
  exact ∑ sa ∈ R.steps.toFinset, if M.PieceIsThirtyThreeA sa.1 sa.2 then
    proposition1218StageTwoContactWeight events sa else 0

/-- The weight carried by actual old-four/current-two singleton records. -/
noncomputable def proposition1218StageTwoExceptionContactWeight {ι : Type*} [Fintype ι]
    (S A : Finset M.Atom) (R : M.proposition1217Run)
    (events : ι → Finset M.Atom × Finset M.Atom) : ℕ := by
  classical
  exact ∑ sa ∈ R.steps.toFinset,
    if M.proposition1218StageTwoRemoteException S A sa.1 sa.2 then
      proposition1218StageTwoContactWeight events sa else 0

/-- Partition the actual contact fibers by their proved source event.
No uniform bound on one fiber is required or asserted. -/
theorem p1218_remote_contact_weights_balance {ι : Type*} [Fintype ι]
    (S A : Finset M.Atom) (R : M.proposition1217Run)
    (events : ι → Finset M.Atom × Finset M.Atom)
    (recorded : ∀ c, events c ∈ R.steps)
    (classified : ∀ c, M.PieceIsThirtyThreeA (events c).1 (events c).2 ∨
      M.proposition1218StageTwoRemoteException S A (events c).1 (events c).2) :
    Fintype.card ι = M.proposition1218StageTwoPairContactWeight R events +
      M.proposition1218StageTwoExceptionContactWeight S A R events := by
  classical
  have counted : Fintype.card ι = ∑ sa ∈ R.steps.toFinset,
      proposition1218StageTwoContactWeight events sa := by
    simpa only [Finset.card_univ, proposition1218StageTwoContactWeight] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset ι))
        (t := R.steps.toFinset) (f := events)
        (fun c _ => List.mem_toFinset.mpr (recorded c)))
  rw [counted, proposition1218StageTwoPairContactWeight,
    proposition1218StageTwoExceptionContactWeight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro sa _
  by_cases pair : M.PieceIsThirtyThreeA sa.1 sa.2
  · have noException : ¬ M.proposition1218StageTwoRemoteException S A sa.1 sa.2 :=
      fun exception => p1218_remoteException_not_pair exception pair
    simp only [ite_eq_left pair, ite_eq_right noException, Nat.add_zero]
  · by_cases exception : M.proposition1218StageTwoRemoteException S A sa.1 sa.2
    · simp only [ite_eq_right pair, ite_eq_left exception, Nat.zero_add]
    · have empty : proposition1218StageTwoContactWeight events sa = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro c member
        have same := (Finset.mem_filter.mp member).2
        have source := classified c
        rw [same] at source
        exact source.elim pair exception
      simp only [ite_eq_right pair, ite_eq_right exception, empty, Nat.zero_add]

/-- The contacts and exact weights attached to the original I followed
by Q, keeping its original single-component suffix D. All fields are
produced by the theorem below from the existing cycle trace. -/
structure proposition1218StageTwoCycleRemoteCharge (M : RawIncidence)
    (U : M.proposition1217UD) (S : Finset M.Atom)
    (steps : List (Finset M.Atom × Finset M.Atom)) (T : Finset M.Atom) where
  subset : S ⊆ U.state
  region : Finset M.Atom
  anchor : M.Atom
  selection : M.proposition1218StageTwoInitialSelection (U.restrictTo S subset) region anchor
  preSingle : M.proposition1217Run
  singles : M.proposition1217Run
  prefixStart : preSingle.start = S
  prefixEnd : preSingle.remaining =
    S \ M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) region
  singlesStart : singles.start = preSingle.remaining
  singlesEnd : singles.remaining = T
  pieces : steps = preSingle.steps ++ singles.steps
  singlesTrace : M.proposition1218StageTwoSingleComponentsTrace U
    (M.proposition1218StageTwoLargeCarrier U.state U.lower)
    preSingle.remaining singles.steps T
  actions : ∀ sa ∈ preSingle.steps,
    M.proposition1218StageTwoRegionAction (U.lower ∩ S) region sa.1 sa.2
  contacts : ∀ c : ↥(M.proposition1218StageTwoRemoteComponents S (U.lower ∩ S) region),
    M.proposition1218StageTwoRemoteContact S (U.lower ∩ S) region preSingle c
  weightBalance : (M.proposition1218StageTwoRemoteComponents S (U.lower ∩ S) region).card =
    M.proposition1218StageTwoPairContactWeight preSingle (fun c => (contacts c).cut) +
    M.proposition1218StageTwoExceptionContactWeight S region preSingle (fun c => (contacts c).cut)
  goodBound : (M.proposition1218StageTwoGoodComponents S (U.lower ∩ S) region).card ≤
    2 + M.proposition1218StageTwoPairContactWeight preSingle (fun c => (contacts c).cut) +
      M.proposition1218StageTwoExceptionContactWeight S region preSingle (fun c => (contacts c).cut)

/-- Every existing actual cycle supplies its own real chronological
contact assignment and weights. Neither matching nor a charge bound is
requested from the source caller. -/
theorem p1218_regionCycle_remote_charge
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoRegionCycleTrace U S steps T) :
    Nonempty (M.proposition1218StageTwoCycleRemoteCharge U S steps T) := by
  classical
  cases trace with
  | @mk A cutSet n P I Q D cuts subset selection _ ready first _ head sweep _
      cleanup istart isteps _ qstart regions regionDone regionTerminal dstart singles =>
      let W := U.restrictTo S subset
      have currentForest : M.IsForestIn hbond W.lower :=
        M.opt1_isForestIn_of_subset hbond Finset.inter_subset_left forest
      have currentNoReverse := p1218_noReverse_restrictTo subset hno
      have currentTerminal : ∀ a ∈ W.lower ∩ Q.remaining,
          M.degreeIn Q.remaining a ≠ 2 := by
        intro a ha
        exact regionTerminal a (Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1,
            (Finset.mem_inter.mp ha).2⟩)
      obtain ⟨finished, confined, _⟩ := p1218_region_prefix_closure
        hpath hacyclic hreg htop hbottom hnoTwo hbond currentForest currentNoReverse
        selection ready first head sweep cleanup isteps regions regionDone currentTerminal
      have actions := p1218_region_prefix_steps_action hpath hacyclic hreg htop hbottom
        hnoTwo currentNoReverse (p1218_nextAnchor_of_initialSelection selection)
        first head sweep cleanup isteps regions
      let J := I.appendRun Q qstart
      have jremaining : J.remaining = Q.remaining := I.appendRun_remaining Q qstart
      have exactEnd : J.remaining =
          S \ M.proposition1218StageTwoGoodClosure S (U.lower ∩ S) A :=
        jremaining.trans finished
      let contacts (c : ↥(M.proposition1218StageTwoRemoteComponents S (U.lower ∩ S) A)) :=
        Classical.choice (p1218_remote_contact_exists hpath hacyclic hreg htop hbottom
          hnoTwo hbond currentForest currentNoReverse selection ready J istart exactEnd
          confined actions c)
      have balance : (M.proposition1218StageTwoRemoteComponents S (U.lower ∩ S) A).card =
          M.proposition1218StageTwoPairContactWeight J (fun c => (contacts c).cut) +
          M.proposition1218StageTwoExceptionContactWeight S A J (fun c => (contacts c).cut) := by
        simpa only [Fintype.card_coe] using p1218_remote_contact_weights_balance S A J
          (fun c => (contacts c).cut) (fun c => p1218_remoteContact_mem (contacts c))
          (fun c => (contacts c).classified)
      have bound := p1218_goodComponents_card_le_remote_add_two selection.region.twoMarks
      refine ⟨{
        subset := subset
        region := A
        anchor := n
        selection := selection
        preSingle := J
        singles := D
        prefixStart := istart
        prefixEnd := exactEnd
        singlesStart := dstart.trans jremaining.symm
        singlesEnd := rfl
        pieces := rfl
        singlesTrace := ?_
        actions := actions
        contacts := contacts
        weightBalance := balance
        goodBound := ?_ }⟩
      · rw [jremaining]
        exact singles
      · change (M.proposition1218StageTwoGoodComponents W.state W.lower A).card ≤ _
        change (M.proposition1218StageTwoRemoteComponents W.state W.lower A).card = _ at balance
        change (M.proposition1218StageTwoGoodComponents W.state W.lower A).card ≤
          (M.proposition1218StageTwoRemoteComponents W.state W.lower A).card + 2 at bound
        rw [balance] at bound
        omega

/-- The actual cycle's unweighted Four and 33A counts still decompose on
these same two literal sublists, independently of their contact weights. -/
theorem p1218_cycleRemoteCharge_counts {U : M.proposition1217UD} {S T : Finset M.Atom}
    (R : M.proposition1217Run)
    (data : M.proposition1218StageTwoCycleRemoteCharge U S R.steps T) :
    R.fourCount = data.preSingle.fourCount + data.singles.fourCount ∧
      R.thirtyThreeACount = data.preSingle.thirtyThreeACount + data.singles.thirtyThreeACount := by
  constructor
  · unfold proposition1217Run.fourCount
    simpa only [List.countP_append] using congrArg
      (List.countP fun sa : Finset M.Atom × Finset M.Atom => decide (M.PieceIsFour sa.1 sa.2))
      data.pieces
  · unfold proposition1217Run.thirtyThreeACount
    simpa only [List.countP_append] using congrArg
      (List.countP fun sa : Finset M.Atom × Finset M.Atom =>
        decide (M.PieceIsThirtyThreeA sa.1 sa.2)) data.pieces

/-- Contact weights decorate the cycles of the existing original-H
execution, preserving each recorded state, cut list and suffix. -/
inductive proposition1218StageTwoRemoteTrace (M : RawIncidence)
    (U : M.proposition1217UD) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom}
      (empty : M.proposition1218StageTwoLargeCarrier U.state U.lower ∩ S = ∅) :
      proposition1218StageTwoRemoteTrace M U S [] S
  | cons {S next T : Finset M.Atom}
      {steps rest : List (Finset M.Atom × Finset M.Atom)}
      (cycle : M.proposition1218StageTwoRegionCycleTrace U S steps next)
      (data : M.proposition1218StageTwoCycleRemoteCharge U S steps next)
      (tail : proposition1218StageTwoRemoteTrace M U next rest T) :
      proposition1218StageTwoRemoteTrace M U S (steps ++ rest) T

/-- The original LargeTrace supplies all first-contact weights internally.
This induction selects no new region and executes no new cut. -/
theorem p1218_largeTrace_remote_charge
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hbond : M.BondOrientationWellFormed) {U : M.proposition1217UD}
    (forest : M.IsForestIn hbond U.lower)
    (hno : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b)
    {S T : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
    (trace : M.proposition1218StageTwoLargeTrace U S steps T) :
    M.proposition1218StageTwoRemoteTrace U S steps T := by
  induction trace with
  | nil empty => exact .nil empty
  | cons cycle _ ih =>
      obtain ⟨data⟩ := p1218_regionCycle_remote_charge
        hpath hacyclic hreg htop hbottom hnoTwo hbond forest hno cycle
      exact .cons cycle data ih

/-- The same Stage 1 and original-H runs retain all earlier conclusions,
now with actual remote-contact weights at every original cycle. -/
theorem proposition1218_stageOne_exists_source_remote_charge
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD) (Q E : M.proposition1217Run),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      (∀ Y : Finset M.Atom, Y ⊆ V.lower → M.proposition1218StageTwoSeedStatistics V Y) ∧
      Q.start = V.state ∧
      Q.remaining = V.state \ M.proposition1218StageTwoLargeCarrier V.state V.lower ∧
      M.proposition1218StageTwoLargeTrace V V.state Q.steps Q.remaining ∧
      (∀ sa ∈ Q.steps, sa.2 ⊆ M.proposition1218StageTwoLargeCarrier V.state V.lower) ∧
      V.upper ⊆ Q.remaining ∧ M.NoCTopFixedEndIn Q.remaining V.upper ∧
      M.NoCBottomFixedEndIn Q.remaining (V.lower ∩ Q.remaining) ∧
      (∀ a ∈ V.lower ∩ Q.remaining, M.degreeIn Q.remaining a ≠ 2) ∧
      (∀ sa ∈ Q.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧ Q.fourCount = 0 ∧
      Q.thirtyThreeACount = Q.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
      E.start = U.state ∧ E.steps = R.steps ++ Q.steps ∧ E.remaining = Q.remaining ∧
      E.fourCount = R.fourCount ∧
      E.thirtyThreeACount = R.thirtyThreeACount + Q.thirtyThreeACount ∧
      List.Forall₂ (fun C sa => C = (CutComponent.remainderOf M sa.1).piece sa.2)
        (((CutComponent.remainderOf M Q.start).piece V.lower).replayPieces Q.steps) Q.steps ∧
      ((CutComponent.remainderOf M Q.start).piece V.lower).replayLegal Q.steps ∧
      (Q.steps.map (M.p1218_removedThreeAt
        (M.proposition1218StageTwoLargeCarrier V.state V.lower))).sum +
        (Q.steps.map (M.p1218_boundaryThreeAt
          (M.proposition1218StageTwoLargeCarrier V.state V.lower))).sum =
      (M.proposition1218StageTwoZ0 V.state V.lower).card +
        (Q.steps.map (M.p1218_boundaryFourAt
          (M.proposition1218StageTwoLargeCarrier V.state V.lower))).sum ∧
      M.proposition1218OvComponentNumber V.state (M.proposition1218StageTwoZ0 V.state V.lower) ≤
        (Q.steps.map (M.p1218_removedThreeAt
          (M.proposition1218StageTwoLargeCarrier V.state V.lower))).sum +
        (Q.steps.map (M.p1218_boundaryThreeAt
          (M.proposition1218StageTwoLargeCarrier V.state V.lower))).sum ∧
      M.proposition1218StageTwoClosureTrace V V.state Q.steps Q.remaining ∧
      M.proposition1218StageTwoRemoteTrace V V.state Q.steps Q.remaining := by
  obtain ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper, noTop,
    noBottom, terminal, shapes, qfour, qpair, estart, esteps, eend, efour, epair,
    samePieces, legal, balance, ovBound, closure⟩ :=
    proposition1218_stageOne_exists_source_cycle_closure hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  have remote := p1218_largeTrace_remote_charge hpath hacyclic hreg htop hbottom
    hnoTwo hbond canonical.1.2.1 canonical.1.2.2.2.2 trace
  exact ⟨R, V, Q, E, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, qstart, qend, trace, cuts, keepUpper, noTop,
    noBottom, terminal, shapes, qfour, qpair, estart, esteps, eend, efour, epair,
    samePieces, legal, balance, ovBound, closure, remote⟩

end Boltzmann.Molecule.RawIncidence
