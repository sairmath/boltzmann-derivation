module

public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeComponentCount
public import Boltzmann.Molecule.Cutting.Prop1218StageFourActualFixedUp
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreeTallyReplay
public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification

/-!
# Actual free UP pieces give original chronological runs and source costs

Generate one terminating UP run on the actual standalone free output.
Decode its exact tally back to the original molecule with the complement
still present. The Four count is unchanged and is paid by the original
selected carrier's component count. Every pair remains 33A. This is a
source producer for the UP blocks of Option 1, not a grouped count record.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The actual free UP block constructs its original chronological run,
with unchanged Four count and a derived original component budget. -/
theorem q1215_actual_free_up_original_run
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments)
    (hbond : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom)
    (sourceNoTop : data.incidence.NoCTopFixedEndIn Finset.univ A) :
    let free := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : free.incidence.Atom => (atoms a).val
    let st0 : UpState free.incidence := ⟨Finset.univ, ∅, ∅⟩
    ∃ (steps : List (UpState free.incidence × Finset free.incidence.Atom))
        (fin : UpState free.incidence) (nativeT : free.incidence.proposition1217Tally)
        (R : data.incidence.proposition1217Run),
      free.incidence.ToyUpRun st0 steps fin ∧ fin.remaining = ∅ ∧
      nativeT.start = Finset.univ ∧ nativeT.steps = free.incidence.proposition1218UpCutSteps steps ∧
      nativeT.fourCount = free.incidence.toyUpCount free.incidence.PieceIsFour steps ∧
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
  have noTop : free.incidence.NoCTopFixedEndIn Finset.univ Finset.univ := by
    intro p _ kind side fixed
    have originalKind : M.atomKind (M.portAtom (ports p).val) = .C := by
      rw [owner, ← kinds]
      exact kind
    have originalSide : M.portSide (ports p).val = .top := (sides p).symm.trans side
    have law := p1218_actual_free_output_fixed_sdiff_iff data wf A ∅ (Finset.empty_subset _) p
    simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true, Finset.sdiff_empty] at law
    exact sourceNoTop (ports p).val (of_decide_eq_true (ports p).property)
      originalKind originalSide (law.mp fixed)
  have regFree := generalCutOutputData_isRegular data wf A regular true
  have noTwoFree := p1218_actual_output_noTwoOvSegments data wf noTwo A true
  have invariant : free.incidence.UpInvariant st0 :=
    ⟨Finset.empty_subset _, Or.inl ⟨rfl, rfl⟩,
      fun a equal => False.elim ((Finset.singleton_ne_empty a) equal.symm)⟩
  have mono : free.incidence.MonoProperty st0 := by
    constructor
    · intro p member
      simp only [st0, Finset.empty_sdiff, Finset.notMem_empty] at member
    · simpa only [st0, Finset.empty_sdiff, Finset.sdiff_empty] using noTop
  obtain ⟨steps, fin, nativeT, trace, empty, start, recorded, four, _good⟩ :=
    proposition1218_up_exists_complete_tally wfFree.linePathWellFormed wfFree.parentAcyclic regFree
      wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts noTwoFree Finset.univ noTop
  have excluded := proposition1218_upRun_tally_noExceptional wfFree.linePathWellFormed
    wfFree.parentAcyclic regFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts
      noTwoFree trace invariant mono recorded
  obtain ⟨noB, no44⟩ := proposition1218_upRun_tally_exceptionalCounts_eq_zero wfFree.linePathWellFormed
    wfFree.parentAcyclic regFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts
      noTwoFree trace invariant mono recorded
  have nativeBound := free.incidence.toyUpTrace_count_le_full_components wfFree.linePathWellFormed
    wfFree.parentAcyclic regFree wfFree.atomsHaveTwoTopPorts wfFree.atomsHaveTwoBottomPorts
      trace.upTrace invariant mono
  have componentBound : nativeT.fourCount ≤ free.incidence.bondComponentNumber Finset.univ := by
    rw [four]
    apply nativeBound.trans
    apply le_trans (Finset.card_le_card (Finset.filter_subset _ _))
    rw [Finset.card_univ, free.incidence.def128_card_bondComponent]
  have nativeShapes : ∀ sa ∈ nativeT.steps,
      free.incidence.PieceIsTwo sa.1 sa.2 ∨ free.incidence.PieceIsThree sa.1 sa.2 ∨
        free.incidence.PieceIsFour sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    rcases nativeT.elementary sa member with two | three | four | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr pair))
    · exact False.elim ((excluded sa member).2 bad)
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
      exact (excluded nativePiece nativeMember).1
        (reflected (nativeT.piece_subset nativePiece nativeMember) (nativeT.elementary nativePiece nativeMember)
          (excluded nativePiece nativeMember).2 ⟨pair, notA⟩)
  exact ⟨steps, fin, nativeT, R, trace, empty, start, recorded, four, noB, no44,
    rStart, rEnd, rSteps, rFour, rFour ▸ componentBound.trans
      (q1215_actual_free_component_count_le data wf hbond A), shapes, rInside⟩

end Boltzmann.Molecule.RawIncidence
