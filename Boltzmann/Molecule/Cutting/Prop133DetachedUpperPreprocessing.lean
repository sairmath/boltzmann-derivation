module

public import Boltzmann.Molecule.Cutting.Prop133IsolatedContextRun
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoFullBudget
public import Boltzmann.Molecule.Cutting.Prop1218StageTwoUpShapes

/-!
# Actual original detached-upper UP preprocessing for Proposition 13.3

Construct UP on the literal union of detached full upper components and
replay the same pieces with the untouched complement present. Its Four
cost is bounded by the original upper full-component number. The same
actual complement is canonical, retains the original lower and upper M2
carriers, and satisfies the precise source condition for 2CONNDN.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The paper's detached-full-upper preprocessing, with its actual UP
trace, literal whole-state prefix and generated dual terminal geometry. -/
theorem p133_detached_upper_preprocessing
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U) :
    let A := M.proposition133DetachedUpper hbond U
    let W := U.afterFreeCut A
    ∃ (steps : List (UpState M × Finset M.Atom)) (fin : UpState M)
        (T : M.proposition1217Tally) (P : M.proposition1217Run),
      M.ToyUpRun (⟨A, ∅, ∅⟩ : UpState M) steps fin ∧ fin.remaining = ∅ ∧
      T.start = A ∧ T.steps = M.proposition1218UpCutSteps steps ∧
      P.start = U.state ∧ P.remaining = W.state ∧
      P.steps = T.steps.map (fun sa => (sa.1 ∪ W.state, sa.2)) ∧
      P.fourCount ≤ M.proposition1217FullComponentNumber U ∧
      (∀ sa ∈ P.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2) ∧
      M.proposition1217IsCanonicalUD hbond W ∧ W.lower = U.lower ∧
      M.proposition1218SourceUpperTwoConnections W = M.proposition1218SourceUpperTwoConnections U ∧
      (∀ c : M.BondComponent W.upper,
        M.r106IsFullIn W.state (M.componentOfClass W.upper c) →
        (M.udIntactBondsBetween hbond W.state (M.componentOfClass W.upper c) W.lower).Nonempty) := by
  classical
  intro A W
  obtain ⟨upper, _full, closed⟩ := p133_detached_upper_properties path top bottom hbond U
  have inside : A ⊆ U.state := upper.trans (proposition1217_upper_subset_state U)
  have noTop : M.NoCTopFixedEndIn A A := by
    intro p member kind side fixed
    have intactA : M.SegmentIntact A (M.portEdge p) :=
      closed _ _ (M.portAtom_mem_segmentAtoms p) member
    have intactSource := intactA.mono inside
    rw [M.portForm_of_intact intactA] at fixed
    exact canonical.2.1 p (upper member) kind side
      ((M.portForm_of_intact intactSource).trans fixed)
  let st : UpState M := ⟨A, ∅, ∅⟩
  have inv : M.UpInvariant st :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun n equal => False.elim ((Finset.singleton_ne_empty n) equal.symm)⟩
  have mono : M.MonoProperty st := by
    constructor
    · intro p member
      simp only [st, Finset.empty_sdiff, Finset.notMem_empty] at member
    · simpa only [st, Finset.empty_sdiff, Finset.sdiff_empty] using noTop
  obtain ⟨steps, fin, T, trace, terminal, start, recorded, four, _good⟩ :=
    proposition1218_up_exists_complete_tally path acyclic regular top bottom noTwo A noTop
  have cost : T.fourCount ≤ M.proposition1217FullComponentNumber U := by
    rw [four]
    exact proposition1218_upTrace_count_le_fullComponentNumber path acyclic regular top bottom
      trace.upTrace inv mono upper
  obtain ⟨noB, no44⟩ := proposition1218_upRun_tally_exceptionalCounts_eq_zero path acyclic
    regular top bottom noTwo trace inv mono recorded
  have separate : Disjoint A W.state := Finset.disjoint_left.mpr
    (fun _ removed retained => (Finset.mem_sdiff.mp retained).2 removed)
  obtain ⟨P, pStart, pSteps, pEnd, pFour, pBad, pLarge⟩ := p133_isolated_run_in_context
    path acyclic regular closed separate T.toproposition1217Run (by rw [start])
  have fullStart : T.start ∪ W.state = U.state := by
    rw [start]
    change A ∪ (U.state \ A) = U.state
    exact Finset.union_sdiff_of_subset inside
  have endEq : P.remaining = W.state := by
    rw [pEnd, show T.toproposition1217Run.remaining = ∅ from T.complete, Finset.empty_union]
  have shapes : ∀ sa ∈ P.steps,
      ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧ ¬ M.PieceIsFortyFour sa.1 sa.2 := by
    have badZero := pBad.trans noB
    have largeZero := pLarge.trans no44
    intro sa member
    exact ⟨fun bad => (List.countP_eq_zero.mp badZero) sa member (decide_eq_true bad),
      fun large => (List.countP_eq_zero.mp largeZero) sa member (decide_eq_true large)⟩
  exact ⟨steps, fin, T, P, trace, terminal, start, recorded, pStart.trans fullStart,
    endEq, pSteps, pFour ▸ cost, shapes, p133_isolated_canonical canonical closed,
    p133_upper_cut_lower_eq upper, p133_isolated_upper_twoConnections_eq upper closed,
    p133_detached_upper_remainder_connected path top bottom hbond U⟩

end Boltzmann.Molecule.RawIncidence
