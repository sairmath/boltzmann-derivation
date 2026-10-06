module

public import Boltzmann.Molecule.Cutting.Prop1215InnerPrefixYInvariant
public import Boltzmann.Molecule.Cutting.Prop1215ActualOption1StrongCleanup

/-!
# The actual inner traces enter the strong UD cleanup

The same two recorded degree-two sweeps determine the terminal bookkeeping
invariant. Together with their proved Y/MONO laws, they produce the actual
zero-Four cleanup and its strong attachment alternative. All survivor and
piece laws refer to that one cleanup; no bulk reachability witness or
cleanup certificate is an input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical

variable {M : RawIncidence}

/-- The exact inner traces and their terminal condition derive the full
finished-state bookkeeping invariant of the actual closed band. -/
theorem q1215_option1_inner_traces_invariant
    (C : M.Opt1Setup)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T)
    (terminal : ∀ a ∈ T, M.degreeIn T a ≠ 2) :
    M.Opt1Invariant C ⟨T, .finished⟩ := by
  refine ⟨?_, fun _ => terminal⟩
  intro a alive
  obtain ⟨inS, notIsolated⟩ := Finset.mem_sdiff.mp (last.remaining_subset alive)
  have notOutside := (Finset.mem_sdiff.mp (first.remaining_subset inS)).2
  have interval : a ∈ C.refinement.atomsThinIcc C.zetaD C.zetaU :=
    whole.symm ▸ Finset.mem_univ a
  obtain ⟨survives, low, high⟩ := (C.refinement.mem_atomsThinIcc C.zetaD C.zetaU a).mp interval
  have notAbove : a ∉ C.above := by
    intro above
    have strict := (C.refinement.mem_atomsThinIoi C.zetaU a).mp above
    exact ThinLayer.lt_irrefl _ (ThinLayer.lt_of_lt_of_le strict.2 high)
  have notBelow : a ∉ C.below := by
    intro below
    have strict := (C.refinement.mem_atomsThinIio C.zetaD a).mp below
    exact ThinLayer.lt_irrefl _ (ThinLayer.lt_of_le_of_lt low strict.2)
  apply Finset.mem_sdiff.mpr
  refine ⟨(C.refinement.mem_survivors a).mpr survives, ?_⟩
  simpa only [Opt1Setup.cutSoFar, Finset.mem_union, not_or] using
    And.intro (And.intro (And.intro notAbove notBelow) notOutside) notIsolated

private theorem zero_cleanup
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    {st : Opt1State M} (hinv : M.Opt1Invariant C st) (hmono : M.Opt1MonoInvariant C st)
    (finished : st.stage = .finished) :
    ∃ R : M.proposition1217Run,
      R.start = st.remaining ∧ R.remaining ⊆ st.remaining ∧
      C.upSet st.remaining ⊆ R.remaining ∧
      M.NoCBottomFixedEndIn R.remaining (C.downSet st.remaining ∩ R.remaining) ∧
      (∀ a ∈ C.downSet st.remaining ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ K ∈ M.proposition1218StageTwoLowerComponents R.remaining
          (C.downSet st.remaining ∩ R.remaining),
        0 < (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet st.remaining)).card) ∧
      R.fourCount = 0 ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ p : M.Port, M.portAtom p ∈ R.remaining →
        M.portForm R.remaining p = M.portForm st.remaining p) ∧
      (∀ n ∈ R.remaining, M.degreeIn R.remaining n = M.degreeIn st.remaining n) ∧
      (∀ sa ∈ R.steps, ∃ K ∈ M.proposition1218StageTwoLowerComponents st.remaining
          (C.downSet st.remaining),
        (M.udIntactBondsBetween C.hbond st.remaining K (C.upSet st.remaining)).card = 0 ∧
          sa.2 ⊆ K) := by
  let U : M.proposition1217UD :=
    { state := st.remaining
      upper := C.upSet st.remaining
      lower := C.downSet st.remaining
      union_eq := opt1_upSet_union_downSet C st.remaining
      disjoint_parts := M.ud_disjoint_udUpSet_udDownSet C.hbond C.refinement
        C.zetaD C.zetaU C.Ycomp st.remaining }
  have noReverse : ∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ M.Parent a b :=
    M.opt1_downSet_not_parent_upSet hgeom
      (opt1_remaining_subset_band C hinv (Or.inr (Or.inr (Or.inr finished))))
  have noBottom : M.NoCBottomFixedEndIn U.state U.lower :=
    opt1_downSet_noCBottomFixedEnd C hgeom hinv hmono finished
  have terminal : ∀ a ∈ U.lower, M.degreeIn U.state a ≠ 2 := by
    intro a ha
    exact hinv.noDegTwo finished a (proposition1217_lower_subset_state U ha)
  have marks : ∀ a ∈ U.lower,
      (M.udIntactBondsBetween C.hbond U.state
        (M.proposition1218StageTwoLowerComponent U.state U.lower a) U.upper).card = 0 →
      ∃ n ∈ M.proposition1218StageTwoLowerComponent U.state U.lower a,
        M.degreeIn U.state n = 3 := by
    intro a ha zero
    exact q1215_currentZeroComponent_has_degreeThree hpath hacyclic hreg htop hbottom
      hgeom hinv hmono finished ha zero
  exact q1215_currentZeroCleanup_exists hpath hacyclic hreg htop hbottom hnoTwo
    C.hbond U noReverse noBottom terminal marks


/-- The actual trace terminal produces its own strong zero-Four UD cleanup,
retaining all of Y and its all-port freedom on the same remainder. -/
theorem q1215_option1_inner_traces_currentStrongCleanup
    (hpath : M.LinePathWellFormed) (hacyclic : M.ParentAcyclic)
    (hreg : M.IsRegular) (htop : M.AtomsHaveTwoTopPorts)
    (hbottom : M.AtomsHaveTwoBottomPorts) (hnoTwo : M.NoTwoOvSegments)
    (hfull : M.IsFull) {C : M.Opt1Setup} (hgeom : M.Opt1Geometry C)
    (whole : C.refinement.atomsThinIcc C.zetaD C.zetaU = Finset.univ)
    {S T : Finset M.Atom} {cuts closingCuts : List M.Atom}
    (first : M.Section15MaintrDegreeTwoRun (Finset.univ \ C.outside) (Finset.univ \ C.outside) cuts S)
    (last : M.Section15MaintrDegreeTwoRun (S \ C.isolated) (S \ C.isolated) closingCuts T)
    (terminal : ∀ a ∈ T, M.degreeIn T a ≠ 2) :
    ∃ R : M.proposition1217Run,
      R.start = T ∧ R.remaining ⊆ T ∧
      C.upSet T ⊆ R.remaining ∧
      M.NoCBottomFixedEndIn R.remaining (C.downSet T ∩ R.remaining) ∧
      (∀ a ∈ C.downSet T ∩ R.remaining, M.degreeIn R.remaining a ≠ 2) ∧
      (∀ K ∈ M.proposition1218StageTwoLowerComponents R.remaining
          (C.downSet T ∩ R.remaining),
        2 ≤ (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet T)).card ∨
          (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet T)).card = 1 ∧
            ∃ n ∈ K, M.degreeIn R.remaining n = 3) ∧
      R.fourCount = 0 ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ p : M.Port, M.portAtom p ∈ R.remaining →
        M.portForm R.remaining p = M.portForm T p) ∧
      (∀ n ∈ R.remaining, M.degreeIn R.remaining n = M.degreeIn T n) ∧
      (∀ sa ∈ R.steps, ∃ K ∈ M.proposition1218StageTwoLowerComponents T
          (C.downSet T),
        (M.udIntactBondsBetween C.hbond T K (C.upSet T)).card = 0 ∧
          sa.2 ⊆ K) ∧
      C.Ycomp ⊆ R.remaining ∧ M.yfeNoFixedEndIn R.remaining (R.remaining ∩ C.Ycomp) := by
  have hinv := q1215_option1_inner_traces_invariant C whole first last terminal
  obtain ⟨hmono, freeY, keepY⟩ := q1215_option1_inner_traces_Y_invariants
    M hpath hacyclic hreg htop hbottom hfull C hgeom first last
  obtain ⟨R, start, subset, keep, noBottom, lowerTerminal, positive, four,
    shapes, forms, degrees, origin⟩ := zero_cleanup
      hpath hacyclic hreg htop hbottom hnoTwo hgeom hinv hmono rfl
  refine ⟨R, start, subset, keep, noBottom, lowerTerminal, ?_, four,
    shapes, forms, degrees, origin, ?_, ?_⟩
  · intro K member
    by_cases two :
        2 ≤ (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet T)).card
    · exact Or.inl two
    · have pos := positive K member
      change 0 < (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet T)).card at pos
      have one :
          (M.udIntactBondsBetween C.hbond R.remaining K (C.upSet T)).card = 1 := by
        omega
      obtain ⟨a, ha, component⟩ := (p1218_mem_lowerComponents R.remaining
        (C.downSet T ∩ R.remaining) K).mp member
      subst K
      exact Or.inr ⟨one, q1215_currentOneAttachment_has_degreeThree
        hpath hacyclic hreg htop hbottom hgeom hinv hmono rfl subset degrees ha one⟩
  · intro a inY
    apply keep
    rw [opt1_upSet_eq]
    exact Finset.mem_union_left _ (Finset.mem_inter.mpr
      ⟨keepY inY, Finset.mem_union_right _ inY⟩)
  · intro p member
    obtain ⟨alive, inY⟩ := Finset.mem_inter.mp member
    rw [forms p alive]
    exact freeY p (Finset.mem_inter.mpr ⟨subset alive, inY⟩)

end Boltzmann.Molecule.RawIncidence
