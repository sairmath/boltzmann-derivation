module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeUpRun

/-!
# Actual free DOWN pieces give original chronological runs and source costs

Run DOWN once on the actual standalone free output, serialize that counted
trace, and decode its exact tally to the original molecule. The unchanged
Four count is paid by original carrier components. All original pieces are
Two/Three/Four/33A, including the original intermediate erase for each pair.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The actual free DOWN block constructs an original chronological run
with unchanged Four count and its derived original component budget. -/
theorem q1215_actual_free_down_original_run
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (sourceNoBottom : data.incidence.NoCBottomFixedEndIn Finset.univ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let st0 : DownState free.incidence := ⟨Finset.univ, ∅, ∅⟩
    ∃ (fin : DownState free.incidence) (t f p : ℕ)
        (nativeT : free.incidence.proposition1217Tally) (R : data.incidence.proposition1217Run),
      free.incidence.DownCountedRun st0 fin t f p ∧ fin.remaining = ∅ ∧
      nativeT.start = Finset.univ ∧ nativeT.fourCount = f ∧
      nativeT.thirtyThreeBCount = 0 ∧ nativeT.fortyFourCount = 0 ∧
      R.start = Finset.univ ∧ R.remaining = Finset.univ \ A ∧
      R.steps = nativeT.steps.map (fun sa => (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
      R.fourCount = nativeT.fourCount ∧ R.fourCount ≤ data.incidence.bondComponentNumber A ∧
      (∀ sa ∈ R.steps, data.incidence.PieceIsTwo sa.1 sa.2 ∨ data.incidence.PieceIsThree sa.1 sa.2 ∨
        data.incidence.PieceIsFour sa.1 sa.2 ∨ data.incidence.PieceIsThirtyThreeA sa.1 sa.2) ∧
      (∀ sa ∈ R.steps, sa.2 ⊆ A) := by
  intro free atoms decode st0
  let M := data.incidence
  let wfFree := generalCutOutputData_wellFormed data wf A true
  let ports := generalCutOutputPortEquiv data wf A true
  obtain ⟨kinds, owner, _, sides, _⟩ := p1218_actual_output_literal_decoders data wf A true
  have noBottom : free.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ := by
    intro p _ kind side fixed
    have originalKind : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [owner, ← kinds]
      exact kind
    have originalSide : M.portSide (ports p).val = .bottom := (sides p).symm.trans side
    have law := p1218_actual_free_output_fixed_sdiff_iff data wf A ∅ (Finset.empty_subset _) p
    simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] at law
    exact sourceNoBottom (ports p).val (of_decide_eq_true (ports p).property)
      originalKind originalSide (law.mp fixed)
  have regFree := generalCutOutputData_isRegular data wf A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments data wf noTwo A true
  have invariant : free.incidence.DownInvariant st0 := by
    refine ⟨by simp [st0], Or.inl ⟨rfl, rfl⟩, ?_⟩
    intro a anchor
    simp [st0] at anchor
  have mono : free.incidence.MonoDownProperty st0 := by
    constructor
    · intro p member
      simp [st0] at member
    · intro p _ kind side fixed
      exact noBottom p (Finset.mem_univ _) kind side fixed
  obtain ⟨fin, t, f, p, run, empty⟩ :=
    free.incidence.downExists_countedRun wfFree.linePathWellFormed wfFree.parentAcyclic
      regFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts st0 invariant mono
  have allStates : ∀ st : DownState free.incidence, free.incidence.DownReaches st0 st →
      free.incidence.DownInvariant st ∧ free.incidence.MonoDownProperty st := by
    intro st reach
    exact free.incidence.monoDownProperty_downReaches wfFree.linePathWellFormed
      wfFree.parentAcyclic regFree wfFree.atomsHaveTwoTopPorts
      wfFree.atomsHaveTwoBottomPorts reach invariant mono
  have stepShapes : ∀ (st next : DownState free.incidence) (B : Finset free.incidence.Atom),
      free.incidence.DownReaches st0 st → free.incidence.DownStep st B next → B.Nonempty →
        free.incidence.PieceIsElementary st.remaining B ∧
        ¬ free.incidence.PieceIsFortyFour st.remaining B ∧
        ¬ free.incidence.PieceIsThirtyThreeB st.remaining B := by
    intro st next B reach step nonempty
    obtain ⟨inv, mon⟩ := allStates st reach
    exact ⟨free.incidence.d122a_downStep_pieceIsElementary wfFree.linePathWellFormed
        wfFree.parentAcyclic regFree wfFree.atomsHaveTwoTopPorts
        wfFree.atomsHaveTwoBottomPorts noTwoFree step inv mon nonempty,
      free.incidence.d122a_downStep_not_pieceIsFortyFour wfFree.linePathWellFormed
        wfFree.parentAcyclic regFree wfFree.atomsHaveTwoTopPorts
        wfFree.atomsHaveTwoBottomPorts noTwoFree step inv mon nonempty,
      free.incidence.d122a_downStep_not_pieceIsThirtyThreeB wfFree.linePathWellFormed
        wfFree.parentAcyclic regFree wfFree.atomsHaveTwoTopPorts
        wfFree.atomsHaveTwoBottomPorts noTwoFree step inv mon nonempty⟩
  have trace := free.incidence.downTrace_of_countedRun wfFree.linePathWellFormed regFree run
  obtain ⟨downR, start, finish, count, excluded⟩ := p1218_downTrace_elementary_run st0
    (fun st reach => (allStates st reach).1) stepShapes trace Relation.ReflTransGen.refl
  let nativeT : free.incidence.proposition1217Tally :=
    { toproposition1217Run := downR
      complete := finish.trans empty }
  have nativeBound := free.incidence.p1218_downTrace_count_le_full_components
    wfFree.linePathWellFormed wfFree.parentAcyclic regFree wfFree.atomsHaveTwoTopPorts
    wfFree.atomsHaveTwoBottomPorts trace invariant mono
  have componentBound : nativeT.fourCount ≤ free.incidence.bondComponentNumber Finset.univ := by
    change downR.fourCount ≤ _
    rw [count]
    apply nativeBound.trans
    apply le_trans (Finset.card_le_card (Finset.filter_subset _ _))
    rw [Finset.card_univ, free.incidence.def128_card_bondComponent]
  have noB : nativeT.thirtyThreeBCount = 0 := by
    change downR.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThreeB sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).2
  have no44 : nativeT.fortyFourCount = 0 := by
    change downR.steps.countP (fun sa => decide (free.incidence.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using (excluded sa member).1
  have nativeShapes : ∀ sa ∈ nativeT.steps,
      free.incidence.PieceIsTwo sa.1 sa.2 ∨ free.incidence.PieceIsThree sa.1 sa.2 ∨
        free.incidence.PieceIsFour sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    rcases nativeT.elementary sa member with two | three | four | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr pair))
    · exact False.elim ((excluded sa member).1 bad)
  obtain ⟨R, rStart, rEnd, rSteps, rFour, rawShapes, rInside⟩ :=
    p1218_actual_free_tally_original_run data wf regular A nativeT start nativeShapes
  have shapes : ∀ sa ∈ R.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
      M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThreeA sa.1 sa.2 := by
    intro sa member
    rcases rawShapes sa member with two | three | four | pair
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · apply Or.inr ∘ Or.inr ∘ Or.inr
      by_contra notA
      rw [rSteps] at member
      obtain ⟨nativePiece, nativeMember, equal⟩ := List.mem_map.mp member
      subst sa
      have state : (Finset.univ.filter (fun a : free.incidence.Atom => decode a ∉ A \ nativePiece.1.image decode)) = nativePiece.1 := by
        ext a
        have selected : decode a ∈ A := of_decide_eq_true (atoms a).property
        have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, selected,
          true_and, not_not, Finset.mem_image, injective.eq_iff, exists_eq_right]
      have reflected := p1218_actual_free_thirtyThreeB_reflect data wf regular A
        (A \ nativePiece.1.image decode) Finset.sdiff_subset nativePiece.2
      rw [state] at reflected
      exact (excluded nativePiece nativeMember).2
        (reflected (nativeT.piece_subset nativePiece nativeMember) (nativeT.elementary nativePiece nativeMember)
          (excluded nativePiece nativeMember).1 ⟨pair, notA⟩)
  exact ⟨fin, t, f, p, nativeT, R, run, empty, start, count, noB, no44,
    rStart, rEnd, rSteps, rFour, rFour ▸ componentBound.trans
      (q1215_actual_free_component_count_le data wf hbond A), shapes, rInside⟩

end Boltzmann.Molecule.RawIncidence
