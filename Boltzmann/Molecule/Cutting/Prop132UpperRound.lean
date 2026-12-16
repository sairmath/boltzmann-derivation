module

public import Boltzmann.Molecule.Cutting.Prop132UpperPhaseComplete
public import Boltzmann.Molecule.Cutting.Prop132FourBudget

/-!
# One original 2CONNUP phase followed by whole-state cleanup

The phase and cleanup are recorded on one chronological original Run.
The cleanup is replayed with its literal singleton list. The output is
canonical, strictly smaller, and the same Run's Four count is paid by the
actual decrease of the upper full-component count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}
attribute [local instance] Classical.propDecidable

private theorem cleanup_exact_run
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} {A S T : Finset M.Atom} {cuts : List M.Atom}
    (trace : M.Section15MaintrDegreeTwoRun A S cuts T) :
    ∀ U : M.proposition1217UD, U.state = S → M.proposition1218StageOneInvariant hbond U →
      ∃ R : M.proposition1217Run, R.start = U.state ∧ R.remaining = T ∧
        R.steps = M.proposition1218DegreeTwoSteps S cuts ∧ ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 := by
  classical
  induction trace with
  | nil S =>
      intro U state _
      exact ⟨M.p1218_emptyRun U.state, rfl, state, rfl, by simp [p1218_emptyRun]⟩
  | @cons S T n rest member degree tail ih =>
      intro U state inv
      have alive : n ∈ U.state := state.symm ▸ (Finset.mem_inter.mp member).2
      have nDegree : M.degreeIn U.state n = 2 := state.symm ▸ degree
      let next := U.afterFreeCut {n}
      have nextState : next.state = S \ {n} := by
        change U.state \ {n} = S \ {n}
        rw [state]
      obtain ⟨Q, start, remaining, steps, two⟩ :=
        ih next nextState (inv.erase_degreeTwo path acyclic regular top bottom alive nDegree)
      have shape := inv.singleton_two path acyclic regular alive nDegree
      have elementary := M.pieceIsElementary_of_pieceIsTwo shape
      let R := M.p1218_prependSingleton U.state n Q start alive elementary
      refine ⟨R, rfl, (p1218_prependSingleton_remaining U.state n Q start alive elementary).trans remaining, ?_, ?_⟩
      · change (U.state, {n}) :: Q.steps = (S, {n}) :: M.proposition1218DegreeTwoSteps (S \ {n}) rest
        rw [state, steps]
      · intro sa entry
        change sa ∈ (U.state, {n}) :: Q.steps at entry
        rcases List.mem_cons.mp entry with rfl | entry
        · exact shape
        · exact two sa entry

/-- One original preferred-lowest phase and the prescribed exhaustive
whole-state degree-two cleanup, with literal intermediate carriers. -/
inductive proposition132UpperRoundTrace (M : RawIncidence) (source U : M.proposition1217UD) :
    List (Finset M.Atom × Finset M.Atom) → M.proposition1217UD → Prop
  | intro {n : M.Atom} {B : Finset M.Atom} {W V : M.proposition1217UD}
      {phaseSteps : List (Finset M.Atom × Finset M.Atom)} {cuts : List M.Atom}
      (anchor : n ∈ U.upper)
      (choice : if (M.proposition132UpperCandidates U).Nonempty
        then M.IsLowestIn (M.proposition132UpperCandidates U) n else M.IsLowestIn U.upper n)
      (first : M.proposition132UpperCut source U.state n B)
      (head : phaseSteps.head? = some (U.state, B))
      (phase : M.proposition132UpperFocusTrace source (M.proposition132UpperFocus U n) U.state phaseSteps W.state)
      (wUpper : W.upper = U.upper ∩ W.state) (wLower : W.lower = U.lower ∩ W.state)
      (cleanup : M.Section15MaintrDegreeTwoRun W.state W.state cuts V.state)
      (vUpper : V.upper = W.upper ∩ V.state) (vLower : V.lower = W.lower ∩ V.state)
      (terminal : ∀ a ∈ V.state, M.degreeIn V.state a ≠ 2) :
      proposition132UpperRoundTrace M source U (phaseSteps ++ M.proposition1218DegreeTwoSteps W.state cuts) V

/-- The actual phase and exhaustive cleanup produce a canonical smaller
state and pay their own Four count from the upper full-component decrease. -/
theorem p132_upper_round_exists
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (regular : M.IsRegular) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    {hbond : M.BondOrientationWellFormed} (source U : M.proposition1217UD)
    (canonical : M.proposition1217IsCanonicalUD hbond U)
    (lower : U.lower = source.lower ∩ U.state) (nonempty : U.upper.Nonempty) :
    ∃ (R : M.proposition1217Run) (V : M.proposition1217UD),
      R.start = U.state ∧ R.remaining = V.state ∧ M.proposition132UpperRoundTrace source U R.steps V ∧
      V.state ⊆ U.state ∧ V.state.card < U.state.card ∧
      V.upper = U.upper ∩ V.state ∧ V.lower = U.lower ∩ V.state ∧
      M.proposition1217IsCanonicalUD hbond V ∧
      (∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2) ∧
      R.fourCount + M.proposition1217FullComponentNumber V ≤ M.proposition1217FullComponentNumber U := by
  classical
  obtain ⟨n, B, P, W, anchor, choice, first, pStart, head, pEnd, phase, wSubset, nGone, smaller,
      wUpper, wLower, _, wInv, pShapes, pFour, _⟩ :=
    p132_upper_phase_exists path acyclic regular noTwo top bottom source U canonical lower nonempty
  obtain ⟨cuts, V, cleanup, _, vUpper, vLower, vCanonical, _, _⟩ :=
    proposition1218_stageOneCleanup_exists_canonical path acyclic regular top bottom W wInv
  obtain ⟨Q, qStart, qEnd, qSteps, qTwo⟩ := cleanup_exact_run path acyclic regular top bottom cleanup W rfl wInv
  have qFour := p1218_run_fourCount_eq_zero_of_two Q qTwo
  have middle : Q.start = P.remaining := qStart.trans pEnd.symm
  let R := P.appendRun Q middle
  have remaining : R.remaining = V.state := (P.appendRun_remaining Q middle).trans qEnd
  have vSubset : V.state ⊆ W.state := cleanup.remaining_subset
  have upperIdentity : V.upper = U.upper ∩ V.state := by
    rw [vUpper, wUpper, Finset.inter_assoc, Finset.inter_eq_right.mpr vSubset]
  have lowerIdentity : V.lower = U.lower ∩ V.state := by
    rw [vLower, wLower, Finset.inter_assoc, Finset.inter_eq_right.mpr vSubset]
  have sameFour : R.fourCount = P.fourCount := by
    rw [proposition1217Run.appendRun_fourCount, qFour, Nat.add_zero]
  have phaseBudget : P.fourCount + M.proposition1217FullComponentNumber W ≤ M.proposition1217FullComponentNumber U := by
    rw [pFour]
    by_cases degree : M.degreeIn U.state n = 4
    · rw [ite_eq_left degree]
      have drop := p132_four_anchor_full_component_drop path acyclic regular top bottom
        canonical anchor choice degree wSubset wUpper nGone
      omega
    · rw [ite_eq_right degree, Nat.zero_add]
      exact proposition1217FullComponentNumber_mono_cut path regular top bottom U W wSubset wUpper
  have cleanupBudget := proposition1217FullComponentNumber_mono_cut path regular top bottom W V vSubset vUpper
  refine ⟨R, V, pStart, remaining, ?_, vSubset.trans wSubset,
    (Finset.card_le_card vSubset).trans_lt smaller, upperIdentity, lowerIdentity, vCanonical, ?_, ?_⟩
  · change M.proposition132UpperRoundTrace source U (P.steps ++ Q.steps) V
    rw [qSteps]
    apply proposition132UpperRoundTrace.intro anchor choice first head phase wUpper wLower cleanup vUpper vLower
    intro a member
    have parts : a ∈ V.upper ∪ V.lower := V.union_eq.symm ▸ member
    exact (Finset.mem_union.mp parts).elim
      (vCanonical.1.2.2.1 a) (vCanonical.1.2.2.2.1 a)
  · intro sa member
    change sa ∈ P.steps ++ Q.steps at member
    exact (List.mem_append.mp member).elim (pShapes sa) (fun h => Or.inl (qTwo sa h))
  · rw [sameFour]
    omega

end Boltzmann.Molecule.RawIncidence
