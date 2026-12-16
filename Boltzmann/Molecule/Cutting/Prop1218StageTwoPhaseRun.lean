module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseDegree
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseShapes
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseMono
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoPhaseCleanup

/-!
# One complete fixed-focus lower sweep and its cleanup

This is the inner phase of the dual Definition 13.6(3)--(4). The original
focus is fixed throughout the sweep. At each step an ambient-lowest
remaining focus atom is a permitted live-lowest choice. Pairing tests
current degree three and current lower ov-neighbours in the whole state.
Only after the focus is empty is degree-two cleanup run throughout lower.

Finite cardinal descent constructs the actual trace and original Run.
The erased anchor and the original live paths internally rule out Four
outputs in the sweep. Cleanup consists of Two outputs. The counters are
computed on the same literal step list, without an assumed execution,
termination, elementary-output, or gain certificate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

/-- The source pair trigger, including the degree of the selected atom. -/
def proposition1218StageTwoPhasePairable (M : RawIncidence)
    (S L : Finset M.Atom) (m : M.Atom) : Prop :=
  M.degreeIn S m = 3 ∧ ∃ k ∈ L, k ≠ m ∧ M.degreeIn S k = 3 ∧
    (M.OvParentIn S k m ∨ M.OvParentIn S m k)

/-- A genuine cutting step of the fixed-focus sweep. Ambient-lowest is a
sufficient permitted choice in the current live order, not a focus identity. -/
inductive proposition1218StageTwoPhaseStep (M : RawIncidence)
    (S L F : Finset M.Atom) : Finset M.Atom → Prop
  | single {m : M.Atom} (lowest : M.IsLowestIn F m)
      (noPair : ¬ M.proposition1218StageTwoPhasePairable S L m) :
      proposition1218StageTwoPhaseStep M S L F {m}
  | pair {m k : M.Atom} (lowest : M.IsLowestIn F m)
      (degree : M.degreeIn S m = 3) (member : k ∈ L) (ne : k ≠ m)
      (partnerDegree : M.degreeIn S k = 3)
      (adjacent : M.OvParentIn S k m ∨ M.OvParentIn S m k) :
      proposition1218StageTwoPhaseStep M S L F {m, k}

/-- The complete sweep retains its initial lower and focus sets, intersected
with each current whole state; every recorded cut is an actual source step. -/
inductive proposition1218StageTwoPhaseTrace (M : RawIncidence)
    (L F : Finset M.Atom) :
    Finset M.Atom → List (Finset M.Atom × Finset M.Atom) → Finset M.Atom → Prop
  | nil {S : Finset M.Atom} (empty : F ∩ S = ∅) :
      proposition1218StageTwoPhaseTrace M L F S [] S
  | cons {S T B : Finset M.Atom} {steps : List (Finset M.Atom × Finset M.Atom)}
      (step : M.proposition1218StageTwoPhaseStep S (L ∩ S) (F ∩ S) B)
      (tail : proposition1218StageTwoPhaseTrace M L F (S \ B) steps T) :
      proposition1218StageTwoPhaseTrace M L F S ((S, B) :: steps) T

/-- Every step removes a nonempty subset of the current lower layer. -/
theorem p1218_phaseStep_subset_nonempty {S L F B : Finset M.Atom}
    (focus : F ⊆ L) (step : M.proposition1218StageTwoPhaseStep S L F B) :
    B ⊆ L ∧ B.Nonempty := by
  classical
  cases step with
  | @single m lowest _ =>
      exact ⟨Finset.singleton_subset_iff.mpr (focus lowest.1), by simp⟩
  | @pair m k lowest _ member _ _ _ =>
      exact ⟨Finset.insert_subset_iff.mpr
        ⟨focus lowest.1, Finset.singleton_subset_iff.mpr member⟩, by simp⟩

/-- No caller-provided next choice is required. -/
theorem p1218_phaseStep_exists (hacyclic : M.ParentAcyclic)
    (S L F : Finset M.Atom) (nonempty : F.Nonempty) :
    ∃ B, M.proposition1218StageTwoPhaseStep S L F B := by
  classical
  obtain ⟨m, lowest⟩ := M.exists_isLowestIn hacyclic nonempty
  by_cases pairable : M.proposition1218StageTwoPhasePairable S L m
  · obtain ⟨degree, k, member, ne, partnerDegree, adjacent⟩ := pairable
    exact ⟨{m, k}, .pair lowest degree member ne partnerDegree adjacent⟩
  · exact ⟨{m}, .single lowest pairable⟩

/-- Every actual step preserves the local phase invariant. -/
theorem p1218_phaseStep_invariant
    (hpath : M.LinePathWellFormed) (hreg : M.IsRegular)
    (htop : M.AtomsHaveTwoTopPorts) (hbottom : M.AtomsHaveTwoBottomPorts)
    {S L F B : Finset M.Atom}
    (inv : M.proposition1218StageTwoPhaseInvariant S L F)
    (step : M.proposition1218StageTwoPhaseStep S L F B) :
    M.proposition1218StageTwoPhaseInvariant (S \ B) (L \ B) (F \ B) := by
  apply inv.after_cut
  cases step with
  | single lowest _ => exact p1218_phase_singleton_mono hpath inv lowest
  | pair lowest _ member _ degree adjacent =>
      exact p1218_phase_pair_mono hpath hreg htop hbottom inv lowest member degree adjacent

/-- The erased phase anchor rules out Four at each subsequently selected
lowest atom through the original live path, not a numerical budget premise. -/
theorem p1218_phaseStep_shape
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {U : M.proposition1217UD} {n : M.Atom} {S B : Finset M.Atom}
    (anchorCut : n ∉ S)
    (inv : M.proposition1218StageTwoPhaseInvariant S (U.lower ∩ S)
      (M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ S))
    (step : M.proposition1218StageTwoPhaseStep S (U.lower ∩ S)
      (M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ S) B) :
    M.PieceIsTwo S B ∨ M.PieceIsThree S B ∨ M.PieceIsThirtyThreeA S B := by
  classical
  cases step with
  | @single m lowest _ =>
      have lowerBound := p1218_phase_two_le_degree hpath hacyclic hreg htop hbottom
        inv (inv.focus_subset lowest.1)
      have upperBound := p1218_phase_lowest_degree_le_three hpath htop hbottom anchorCut lowest
      by_cases two : M.degreeIn S m = 2
      · exact Or.inl (p1218_phase_singleton_two hpath hacyclic hreg inv
          (inv.focus_subset lowest.1) two)
      · exact Or.inr (Or.inl (M.pieceIsThree_of_degreeIn_eq_three hpath hreg (by omega)))
  | pair lowest degree member ne partnerDegree adjacent =>
      exact Or.inr (Or.inr (p1218_phase_pair_shape hpath hacyclic hreg hnoTwo
        inv lowest degree member ne partnerDegree adjacent))

/-- These three proved shapes are elementary. -/
theorem p1218_phase_shape_elementary {S B : Finset M.Atom}
    (shape : M.PieceIsTwo S B ∨ M.PieceIsThree S B ∨ M.PieceIsThirtyThreeA S B) :
    M.PieceIsElementary S B := by
  rcases shape with two | three | pair
  · exact M.pieceIsElementary_of_pieceIsTwo two
  · exact M.pieceIsElementary_of_pieceIsThree three
  · exact M.pieceIsElementary_of_pieceIsThirtyThreeA pair

/-- A recorded elementary first cut can be prepended to an actual tail. -/
def p1218_prependPiece (M : RawIncidence) (S B : Finset M.Atom)
    (R : M.proposition1217Run) (next : R.start = S \ B)
    (subset : B ⊆ S) (elementary : M.PieceIsElementary S B) : M.proposition1217Run where
  start := S
  steps := (S, B) :: R.steps
  piece_subset := by
    intro sa hsa
    rcases List.mem_cons.mp hsa with rfl | hsa
    · exact subset
    · exact R.piece_subset sa hsa
  elementary := by
    intro sa hsa
    rcases List.mem_cons.mp hsa with rfl | hsa
    · exact elementary
    · exact R.elementary sa hsa
  chain := List.isChain_cons.mpr ⟨fun sa hsa => (R.head sa hsa).trans next, R.chain⟩
  head := by
    intro sa hsa
    have equal : (S, B) = sa := Option.mem_some_iff.mp hsa
    exact congrArg Prod.fst equal.symm

theorem p1218_prependPiece_remaining (S B : Finset M.Atom)
    (R : M.proposition1217Run) (next : R.start = S \ B)
    (subset : B ⊆ S) (elementary : M.PieceIsElementary S B) :
    (M.p1218_prependPiece S B R next subset elementary).remaining = R.remaining := by
  change M.proposition1217Remaining (S \ B) R.steps = R.remaining
  rw [← next]
  rfl

/-- Intersecting a fixed carrier with a current state commutes with cutting. -/
theorem p1218_phase_inter_cut (X S B : Finset M.Atom) :
    (X ∩ S) \ B = X ∩ (S \ B) := by
  classical
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- Cardinal descent constructs the entire remaining sweep after its anchor
was cut, with no cleanup interleaved. -/
theorem proposition1218_stageTwo_phase_tail_exists
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (U : M.proposition1217UD) (n : M.Atom) (S : Finset M.Atom)
    (anchorCut : n ∉ S)
    (inv : M.proposition1218StageTwoPhaseInvariant S (U.lower ∩ S)
      (M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ S)) :
    ∃ R : M.proposition1217Run,
      R.start = S ∧
      M.proposition1218StageTwoPhaseTrace U.lower
        (M.proposition1218StageTwoLiveFocus U.state U.lower n) S R.steps R.remaining ∧
      R.remaining ⊆ S ∧
      M.proposition1218StageTwoPhaseInvariant R.remaining (U.lower ∩ R.remaining)
        (M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ R.remaining) ∧
      M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ R.remaining = ∅ ∧
      ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2 := by
  classical
  induction bound : S.card using Nat.strong_induction_on generalizing S with
  | h bound ih =>
      by_cases empty : M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ S = ∅
      · exact ⟨M.p1218_emptyRun S, rfl, .nil empty, Finset.Subset.refl S,
          inv, empty, by simp [p1218_emptyRun]⟩
      · obtain ⟨B, step⟩ := p1218_phaseStep_exists hacyclic S (U.lower ∩ S)
          (M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ S)
          (Finset.nonempty_iff_ne_empty.mpr empty)
        obtain ⟨inLower, nonempty⟩ := p1218_phaseStep_subset_nonempty inv.focus_subset step
        have inState : B ⊆ S := fun a ha => inv.lower_subset (inLower ha)
        have smaller : (S \ B).card < S.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
          obtain ⟨a, ha⟩ := nonempty
          exact ⟨a, inState ha, fun h => (Finset.mem_sdiff.mp h).2 ha⟩
        have nextInv := p1218_phaseStep_invariant hpath hreg htop hbottom inv step
        rw [p1218_phase_inter_cut, p1218_phase_inter_cut] at nextInv
        obtain ⟨Q, start, trace, remaining, finalInv, exhausted, shapes⟩ :=
          ih (S \ B).card (by omega) (S \ B)
            (fun hn => anchorCut (Finset.mem_sdiff.mp hn).1) nextInv rfl
        have shape := p1218_phaseStep_shape hpath hacyclic hreg htop hbottom
          hnoTwo anchorCut inv step
        have elementary := p1218_phase_shape_elementary shape
        let R := M.p1218_prependPiece S B Q start inState elementary
        have rest : R.remaining = Q.remaining :=
          p1218_prependPiece_remaining S B Q start inState elementary
        refine ⟨R, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · rw [rest]
          exact .cons step trace
        · rw [rest]
          exact fun a ha => (Finset.mem_sdiff.mp (remaining ha)).1
        · simpa only [rest] using finalInv
        · simpa only [rest] using exhausted
        · intro sa hsa
          change sa ∈ (S, B) :: Q.steps at hsa
          rcases List.mem_cons.mp hsa with rfl | hsa
          · exact shape
          · exact shapes sa hsa

/-- The permitted ambient choice is lowest also for current intact lower paths. -/
theorem p1218_phase_lowest_live {S L F : Finset M.Atom} {m : M.Atom}
    (lowest : M.IsLowestIn F m) :
    ∀ a ∈ F, ¬ Relation.TransGen (M.proposition1218StageTwoLiveUp S L) a m := by
  intro a member path
  exact lowest.2 a member (p1218_precedes_of_liveUp path)

/-- None of the three produced shapes is Four. -/
theorem p1218_phase_shape_not_four {S B : Finset M.Atom}
    (shape : M.PieceIsTwo S B ∨ M.PieceIsThree S B ∨ M.PieceIsThirtyThreeA S B) :
    ¬ M.PieceIsFour S B := by
  intro four
  rcases shape with two | three | pair
  · exact p1218_not_four_of_two two four
  · obtain ⟨a, ha, hdeg⟩ := three
    obtain ⟨b, hb, hdeg'⟩ := four
    have equal : a = b := Finset.singleton_inj.mp (ha.symm.trans hb)
    rw [← equal] at hdeg'
    omega
  · have one := M.card_eq_one_of_pieceIsFour four
    have two := M.card_eq_two_of_pieceIsThirtyThree pair.1
    omega

/-- On these actual shapes, cardinality two is precisely the 33A event. -/
theorem p1218_phase_shape_pair_iff {S B : Finset M.Atom}
    (shape : M.PieceIsTwo S B ∨ M.PieceIsThree S B ∨ M.PieceIsThirtyThreeA S B) :
    M.PieceIsThirtyThreeA S B ↔ B.card = 2 := by
  constructor
  · intro pair
    exact M.card_eq_two_of_pieceIsThirtyThree pair.1
  · intro card
    rcases shape with two | three | pair
    · have one := M.card_eq_one_of_pieceIsTwo two
      omega
    · have one := M.card_eq_one_of_pieceIsThree three
      omega
    · exact pair

/-- The original counters are read on the actual same step list. -/
theorem p1218_phase_run_counts (R : M.proposition1217Run)
    (shapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsThirtyThreeA sa.1 sa.2) :
    R.fourCount = 0 ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  constructor
  · show List.countP _ R.steps = 0
    rw [List.countP_eq_zero]
    intro sa member
    simp only [decide_eq_true_eq]
    exact p1218_phase_shape_not_four (shapes sa member)
  · show List.countP _ R.steps = _
    apply List.countP_congr
    intro sa member
    simpa only [decide_eq_true_eq] using p1218_phase_shape_pair_iff (shapes sa member)

/-- A fixed carrier already inside S is restricted simply by deleting B. -/
theorem p1218_phase_inter_cut_of_subset {X S : Finset M.Atom}
    (subset : X ⊆ S) (B : Finset M.Atom) : X ∩ (S \ B) = X \ B := by
  rw [← p1218_phase_inter_cut, Finset.inter_eq_left.mpr subset]

/-- Complete the exact first-cut run by exhausting its original live focus.
The initial choice is the frozen source choice, not a newly assumed phase. -/
theorem proposition1218_stageTwo_phase_of_firstCut
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {A B : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (cut : M.proposition1218StageTwoFirstCut U n B) :
    ∃ P : M.proposition1217Run,
      P.start = U.state ∧ P.steps.head? = some (U.state, B) ∧
      M.proposition1218StageTwoPhaseTrace U.lower
        (M.proposition1218StageTwoLiveFocus U.state U.lower n) U.state P.steps P.remaining ∧
      P.remaining ⊆ U.state ∧
      M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ P.remaining = ∅ ∧
      M.NoCBottomFixedEndIn P.remaining (U.lower ∩ P.remaining) ∧
      (∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      P.fourCount = 0 ∧
      P.thirtyThreeACount = P.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  let F := M.proposition1218StageTwoLiveFocus U.state U.lower n
  have focusSubset : F ⊆ U.state := fun a ha => proposition1217_lower_subset_state U
    (Finset.mem_filter.mp ha).1
  have li := p1218_phase_inter_cut_of_subset (proposition1217_lower_subset_state U) B
  have fi := p1218_phase_inter_cut_of_subset focusSubset B
  have inv : M.proposition1218StageTwoPhaseInvariant (U.state \ B)
      (U.lower ∩ (U.state \ B)) (F ∩ (U.state \ B)) := by
    rw [li, fi]
    exact proposition1218_stageTwo_phaseInvariant_after_firstCut hpath hacyclic hreg
      htop hbottom canonical selection cut
  have anchorCut : n ∉ U.state \ B := fun member =>
    (Finset.mem_sdiff.mp member).2 (p1218_firstCut_anchor_mem cut)
  obtain ⟨Q, start, trace, subset, finalInv, exhausted, shapes⟩ :=
    proposition1218_stageTwo_phase_tail_exists hpath hacyclic hreg htop hbottom hnoTwo
      U n (U.state \ B) anchorCut inv
  obtain ⟨I, initialStart, initialSteps, initialRest, _, _, _, _⟩ :=
    proposition1218_stageTwo_firstCut_run hpath hacyclic hreg htop hbottom hnoTwo
      canonical selection cut
  have compatible : Q.start = I.remaining := start.trans initialRest.symm
  let P := I.appendRun Q compatible
  have pstart : P.start = U.state := initialStart
  have psteps : P.steps = (U.state, B) :: Q.steps := by
    change I.steps ++ Q.steps = _
    rw [initialSteps, List.singleton_append]
  have prest : P.remaining = Q.remaining := I.appendRun_remaining Q compatible
  have step : M.proposition1218StageTwoPhaseStep U.state (U.lower ∩ U.state)
      (F ∩ U.state) B := by
    rw [Finset.inter_eq_left.mpr (proposition1217_lower_subset_state U),
      Finset.inter_eq_left.mpr focusSubset]
    have lowest := p1218_initial_anchor_lowest hacyclic selection
    cases cut with
    | singleton noNeighbour => exact .single lowest (fun h => noNeighbour h.2)
    | pair member ne degree adjacent =>
        exact .pair lowest selection.anchor_degree member ne degree adjacent
  have allShapes : ∀ sa ∈ P.steps, M.PieceIsTwo sa.1 sa.2 ∨
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rw [psteps] at member
    rcases List.mem_cons.mp member with rfl | member
    · right
      exact p1218_firstCut_pieceShape hpath hacyclic hreg hnoTwo canonical.2.2
        (Finset.mem_filter.mp selection.anchor_focus).1 selection.anchor_degree cut
    · exact shapes sa member
  refine ⟨P, pstart, ?_, ?_, ?_, ?_, ?_, allShapes, p1218_phase_run_counts P allShapes⟩
  · rw [psteps]
    rfl
  · rw [psteps, prest]
    exact .cons step trace
  · rw [prest]
    exact fun a ha => (Finset.mem_sdiff.mp (subset ha)).1
  · simpa only [prest] using exhausted
  · rw [prest]
    exact finalInv.noBottom_of_focus_empty exhausted

/-- Run global lower cleanup only after the actual fixed focus is exhausted.
The original final run is the literal sweep list followed by that cleanup. -/
theorem proposition1218_stageTwo_phase_cleanup_of_firstCut
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} {U : M.proposition1217UD}
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    {A B : Finset M.Atom} {n : M.Atom}
    (selection : M.proposition1218StageTwoInitialSelection U A n)
    (cut : M.proposition1218StageTwoFirstCut U n B) :
    ∃ (P R : M.proposition1217Run) (cuts : List M.Atom),
      P.start = U.state ∧ P.steps.head? = some (U.state, B) ∧
      M.proposition1218StageTwoPhaseTrace U.lower
        (M.proposition1218StageTwoLiveFocus U.state U.lower n) U.state P.steps P.remaining ∧
      M.proposition1218StageTwoLiveFocus U.state U.lower n ∩ P.remaining = ∅ ∧
      M.Section15MaintrDegreeTwoRun (U.lower ∩ P.remaining) P.remaining cuts R.remaining ∧
      R.start = U.state ∧
      R.steps = P.steps ++ M.proposition1218DegreeTwoSteps P.remaining cuts ∧
      R.remaining ⊆ U.state ∧
      (∀ a ∈ U.lower ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      M.NoCBottomFixedEndIn R.remaining (U.lower ∩ R.remaining) ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount = 0 ∧ R.thirtyThreeACount = P.thirtyThreeACount ∧
      R.thirtyThreeACount = R.steps.countP (fun sa => decide (sa.2.card = 2)) := by
  classical
  obtain ⟨P, start, head, trace, subset, exhausted, noBottom, shapes, four, _⟩ :=
    proposition1218_stageTwo_phase_of_firstCut hpath hacyclic hreg htop hbottom hnoTwo
      canonical selection cut
  obtain ⟨cuts, T, C, cleanup, terminal, finalNoBottom, cstart, crest, csteps,
    cfour, cpair, two⟩ := proposition1218_stageTwo_cleanup_exists hpath hacyclic hreg
      htop hbottom P.remaining (U.lower ∩ P.remaining) Finset.inter_subset_right noBottom
  let R := P.appendRun C cstart
  have rest : R.remaining = T := (P.appendRun_remaining C cstart).trans crest
  have lowerEq : (U.lower ∩ P.remaining) ∩ T = U.lower ∩ T := by
    ext a
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, cleanup.remaining_subset h.2⟩, h.2⟩⟩
  have allShapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨
      M.PieceIsThree sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    change sa ∈ P.steps ++ C.steps at member
    rcases List.mem_append.mp member with member | member
    · exact shapes sa member
    · exact Or.inl (two sa member)
  refine ⟨P, R, cuts, start, head, trace, exhausted, ?_, start, ?_, ?_, ?_, ?_,
    allShapes, ?_, ?_, (p1218_phase_run_counts R allShapes).2⟩
  · simpa only [rest] using cleanup
  · change P.steps ++ C.steps = _
    rw [csteps]
  · rw [rest]
    exact fun a ha => subset (cleanup.remaining_subset ha)
  · simpa only [rest, lowerEq] using terminal
  · simpa only [rest, lowerEq] using finalNoBottom
  · change (P.appendRun C cstart).fourCount = 0
    rw [proposition1217Run.appendRun_fourCount, four, cfour, Nat.zero_add]
  · change (P.appendRun C cstart).thirtyThreeACount = P.thirtyThreeACount
    rw [proposition1217Run.appendRun_thirtyThreeACount, cpair, Nat.add_zero]

/-- The same Stage 1 R,V now produces an actual complete fixed-focus phase
and lower cleanup. Its recorded extension preserves R's Four budget and
adds exactly the pairs actually recorded in this phase. -/
theorem proposition1218_stageOne_exists_source_phase
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    {rho3 cTwo cFive : ℝ} (red : M.proposition1217ReductionTwo hbond U rho3 cFive)
    (small : ((M.proposition1218SourceUpperTwoConnections U).card : ℝ) ≤ cTwo⁻¹ * rho3)
    (constants : 2 * cTwo⁻¹ * rho3 ≤ rho3 / 20) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = U.state ∧ R.remaining = V.state ∧ V.state ⊆ U.state ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      M.proposition1218SourceUpperTwoConnections V = ∅ ∧
      (R.fourCount : ℝ) ≤ cTwo⁻¹ * rho3 ∧
      (M.proposition1217FullComponentNumber V : ℝ) ≤ 10 * cFive⁻¹ * rho3 ∧
      rho3 / 5 ≤ ((M.proposition1218GoodUDConnections V).card : ℝ) ∧
      (∀ Y : Finset M.Atom, Y ⊆ V.lower → M.proposition1218StageTwoSeedStatistics V Y) ∧
      ((M.proposition1218StageTwoZ0 V.state V.lower).Nonempty →
        ∃ (A B : Finset M.Atom) (n : M.Atom) (P Q E : M.proposition1217Run)
          (cuts : List M.Atom),
          M.proposition1218StageTwoInitialSelection V A n ∧
          M.proposition1218StageTwoFirstCut V n B ∧
          P.start = V.state ∧ P.steps.head? = some (V.state, B) ∧
          M.proposition1218StageTwoPhaseTrace V.lower
            (M.proposition1218StageTwoLiveFocus V.state V.lower n) V.state P.steps P.remaining ∧
          M.proposition1218StageTwoLiveFocus V.state V.lower n ∩ P.remaining = ∅ ∧
          M.Section15MaintrDegreeTwoRun (V.lower ∩ P.remaining) P.remaining cuts Q.remaining ∧
          Q.start = V.state ∧ Q.steps = P.steps ++ M.proposition1218DegreeTwoSteps P.remaining cuts ∧
          Q.remaining ⊆ V.state ∧
          (∀ a ∈ V.lower ∩ Q.remaining, M.degreeIn Q.remaining a ≠ 2) ∧
          M.NoCBottomFixedEndIn Q.remaining (V.lower ∩ Q.remaining) ∧
          Q.fourCount = 0 ∧
          Q.thirtyThreeACount = Q.steps.countP (fun sa => decide (sa.2.card = 2)) ∧
          E.start = U.state ∧ E.steps = R.steps ++ Q.steps ∧ E.remaining = Q.remaining ∧
          E.fourCount = R.fourCount ∧
          E.thirtyThreeACount = R.thirtyThreeACount + P.thirtyThreeACount) := by
  obtain ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, select⟩ :=
    proposition1218_stageOne_exists_source_two_mark_selection hpath hacyclic hreg htop hbottom
      hnoTwo U red small constants
  refine ⟨R, V, start, remaining, subset, upper, lower, canonical, noSeeds,
    four, full, good, statistics, ?_⟩
  intro nonempty
  obtain ⟨A, n, selection⟩ := select nonempty
  obtain ⟨B, cut⟩ := p1218_firstCut_exists V n
  obtain ⟨P, Q, cuts, pstart, head, trace, exhausted, cleanup, qstart, qsteps,
    qsubset, terminal, noBottom, _, qfour, qpair, qcount⟩ :=
    proposition1218_stageTwo_phase_cleanup_of_firstCut hpath hacyclic hreg htop hbottom
      hnoTwo canonical selection cut
  have compatible : Q.start = R.remaining := qstart.trans remaining.symm
  let E := R.appendRun Q compatible
  refine ⟨A, B, n, P, Q, E, cuts, selection, cut, pstart, head, trace,
    exhausted, cleanup, qstart, qsteps, qsubset, terminal, noBottom, qfour, qcount,
    start, rfl, R.appendRun_remaining Q compatible, ?_, ?_⟩
  · change (R.appendRun Q compatible).fourCount = R.fourCount
    rw [proposition1217Run.appendRun_fourCount, qfour, Nat.add_zero]
  · change (R.appendRun Q compatible).thirtyThreeACount = _
    rw [proposition1217Run.appendRun_thirtyThreeACount, qpair]

end Boltzmann.Molecule.RawIncidence
