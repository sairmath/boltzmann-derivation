module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFirstTouch

/-!
# No pair in an actual region prefix forces degree-three singletons

The lower layer is intersected with each recorded whole state. If a singleton
created a degree-two atom there, the single-cut degree law would make that atom
a degree-three ov-neighbour immediately before the cut. The actual negative
pair test excludes this event. A degree-two cleanup cannot be the first step
to violate the invariant either.

The argument follows the original Run's chain and head. It retains general
C/O segments and the search for partners throughout the current lower layer;
it assumes neither a detached region molecule nor a new execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- A genuine region action with no 33A output, started without degree two
in its current lower layer, is a degree-three singleton in the selected
region and preserves the same local absence of degree two. -/
theorem p1218_regionAction_noPair_three
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    {L A S B : Finset M.Atom}
    (action : M.proposition1218StageTwoRegionAction L A S B)
    (ready : ∀ a ∈ L ∩ S, M.degreeIn S a ≠ 2)
    (notPair : ¬ M.PieceIsThirtyThreeA S B) :
    (∃ m, m ∈ A ∧ m ∈ S ∧ B = {m} ∧ M.degreeIn S m = 3) ∧
      (∀ a ∈ L ∩ (S \ B), M.degreeIn (S \ B) a ≠ 2) := by
  cases action with
  | @single m selected member degree noPair _ =>
      have three : M.degreeIn S m = 3 := degree.resolve_left (ready m member)
      refine ⟨⟨m, selected, (Finset.mem_inter.mp member).2, rfl, three⟩, ?_⟩
      have next : ∀ a ∈ L ∩ S.erase m, M.degreeIn (S.erase m) a ≠ 2 := by
        intro a surviving two
        obtain ⟨inLower, current⟩ := Finset.mem_inter.mp surviving
        obtain ⟨ne, oldMember⟩ := Finset.mem_erase.mp current
        have bounds := M.degreeIn_erase_bounds hpath hacyclic hreg hnoTwo ne current
        have oldNotTwo := ready a (Finset.mem_inter.mpr ⟨inLower, oldMember⟩)
        have oldThree : M.degreeIn S a = 3 := by omega
        have law := M.degreeIn_add_card_newlyFixedPortsAt hpath hreg
          (Finset.erase_subset m S) current
        have positive : 0 < (M.newlyFixedPortsAt S (S.erase m) a).card := by omega
        obtain ⟨p, fixed⟩ := Finset.card_pos.mp positive
        obtain ⟨intact, _, cutOnSegment⟩ :=
          M.mem_segmentAtoms_of_mem_newlyFixedPortsAt_erase fixed
        have atom : M.portAtom p = a :=
          ((M.mem_newlyFixedPortsAt S (S.erase m) a p).mp fixed).1
        have onSegment : a ∈ M.segmentAtoms (M.portEdge p) :=
          atom ▸ M.portAtom_mem_segmentAtoms p
        have adjacent := M.ovParentIn_or_of_common_segment hpath intact
          onSegment cutOnSegment ne
        exact noPair ⟨three, a, Finset.mem_inter.mpr ⟨inLower, oldMember⟩,
          ne, oldThree, adjacent⟩
      simpa only [Finset.sdiff_singleton_eq_erase] using next
  | pair _ _ _ _ _ _ _ shape => exact False.elim (notPair shape)
  | cleanup member degree _ => exact False.elim (ready _ member degree)

/-- Chain induction preserves the original pre-states and the actual endpoint.
Only recorded region actions and their proved negative pair outputs enter. -/
theorem p1218_regionChain_noPair_data
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    {L A : Finset M.Atom}
    (steps : List (Finset M.Atom × Finset M.Atom)) (start : Finset M.Atom)
    (chain : steps.IsChain fun s t => t.1 = s.1 \ s.2)
    (head : ∀ sa ∈ steps.head?, sa.1 = start)
    (actions : ∀ sa ∈ steps, M.proposition1218StageTwoRegionAction L A sa.1 sa.2)
    (ready : ∀ a ∈ L ∩ start, M.degreeIn start a ≠ 2)
    (notPair : ∀ sa ∈ steps, ¬ M.PieceIsThirtyThreeA sa.1 sa.2) :
    (∀ sa ∈ steps,
      (∀ a ∈ L ∩ sa.1, M.degreeIn sa.1 a ≠ 2) ∧
        ∃ m, m ∈ A ∧ m ∈ sa.1 ∧ sa.2 = {m} ∧ M.degreeIn sa.1 m = 3) ∧
      (∀ a ∈ L ∩ M.proposition1217Remaining start steps,
        M.degreeIn (M.proposition1217Remaining start steps) a ≠ 2) := by
  induction steps generalizing start with
  | nil =>
      exact ⟨by simp, ready⟩
  | cons sa rest ih =>
      have state : sa.1 = start := head sa (by simp)
      have currentReady : ∀ a ∈ L ∩ sa.1, M.degreeIn sa.1 a ≠ 2 := by
        simpa only [state] using ready
      obtain ⟨first, next⟩ := p1218_regionAction_noPair_three hpath hacyclic hreg hnoTwo
        (actions sa (by simp)) currentReady (notPair sa (by simp))
      obtain ⟨link, tailChain⟩ := List.isChain_cons.mp chain
      have tailHead : ∀ sb ∈ rest.head?, sb.1 = start \ sa.2 := by
        intro sb member
        exact (link sb member).trans (congrArg (fun X => X \ sa.2) state)
      have tailReady : ∀ a ∈ L ∩ (start \ sa.2),
          M.degreeIn (start \ sa.2) a ≠ 2 := by
        simpa only [state] using next
      obtain ⟨restData, terminal⟩ := ih (start \ sa.2) tailChain tailHead
        (fun sb member => actions sb (List.mem_cons_of_mem sa member)) tailReady
        (fun sb member => notPair sb (List.mem_cons_of_mem sa member))
      refine ⟨?_, terminal⟩
      intro sb member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨currentReady, first⟩
      · exact restData sb member

/-- The zero value of the original 33A counter excludes pairs on that same
Run. Every recorded lower pre-state and its endpoint remain without degree
two, and each actual cut is a degree-three singleton in A. -/
theorem p1218_regionRun_noPair_data
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    {L A : Finset M.Atom} (R : M.proposition1217Run)
    (actions : ∀ sa ∈ R.steps, M.proposition1218StageTwoRegionAction L A sa.1 sa.2)
    (ready : ∀ a ∈ L ∩ R.start, M.degreeIn R.start a ≠ 2)
    (zero : R.thirtyThreeACount = 0) :
    (∀ sa ∈ R.steps,
      (∀ a ∈ L ∩ sa.1, M.degreeIn sa.1 a ≠ 2) ∧
        ∃ m, m ∈ A ∧ m ∈ sa.1 ∧ sa.2 = {m} ∧ M.degreeIn sa.1 m = 3) ∧
      (∀ a ∈ L ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) := by
  have absent : ∀ sa ∈ R.steps, ¬ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    have countZero : R.steps.countP (fun sa => decide (M.PieceIsThirtyThreeA sa.1 sa.2)) = 0 := zero
    rw [List.countP_eq_zero] at countZero
    intro sa member
    simpa only [decide_eq_true_eq] using countZero sa member
  exact p1218_regionChain_noPair_data hpath hacyclic hreg hnoTwo
    R.steps R.start R.chain R.head actions ready absent

/-- With zero actual 33A cuts, every cut of this original region Run is
the singleton of a selected atom whose degree in its whole pre-state is three. -/
theorem p1218_regionRun_noPair_three
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (hnoTwo : M.NoTwoOvSegments)
    {L A : Finset M.Atom} (R : M.proposition1217Run)
    (actions : ∀ sa ∈ R.steps, M.proposition1218StageTwoRegionAction L A sa.1 sa.2)
    (ready : ∀ a ∈ L ∩ R.start, M.degreeIn R.start a ≠ 2)
    (zero : R.thirtyThreeACount = 0) :
    ∀ sa ∈ R.steps, ∃ m, m ∈ A ∧ m ∈ sa.1 ∧ sa.2 = {m} ∧ M.degreeIn sa.1 m = 3 := by
  have result := p1218_regionRun_noPair_data hpath hacyclic hreg hnoTwo R actions ready zero
  exact fun sa member => (result.1 sa member).2

end Boltzmann.Molecule.RawIncidence
