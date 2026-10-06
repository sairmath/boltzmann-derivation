module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFixedTallyReplay

/-!
# Concatenate the two actual physical cut branches on their original input

Replay the given free-output tally first, then the given fixed-output
tally. Their literal decoded lists form one original complete tally, with
exact additive Four cost, no 44, and at least all the free branch's actual
33 pieces. This is composition of the same outputs, not another producer.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

private theorem thirty_iff_card_two {M : RawIncidence} {S A : Finset M.Atom}
    (shapes : M.PieceIsTwo S A ∨ M.PieceIsThree S A ∨ M.PieceIsFour S A ∨
      M.PieceIsThirtyThree S A) : M.PieceIsThirtyThree S A ↔ A.card = 2 := by
  constructor
  · rintro ⟨m, n, different, equal, _⟩
    rw [equal, Finset.card_pair different]
  · intro count
    rcases shapes with ⟨a, equal, _⟩ | ⟨a, equal, _⟩ | ⟨a, equal, _⟩ | pair
    · rw [equal, Finset.card_singleton] at count
      omega
    · rw [equal, Finset.card_singleton] at count
      omega
    · rw [equal, Finset.card_singleton] at count
      omega
    · exact pair

/-- The actual free and fixed output tallies of one physical cut compose
on the original input, preserving their decoded chronological steps and
exact Four cost. Every actual free-branch 33 piece contributes a 33 piece
in this same original tally. -/
theorem p1218_actual_cut_tallies_compose
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (S : Finset data.incidence.Atom) :
    let M := data.incidence
    let free := generalCutOutputData data wf Sᶜ true
    let fixed := generalCutOutputData data wf Sᶜ false
    let freeAtoms := generalCutOutputAtomEquiv data wf Sᶜ true
    let fixedAtoms := generalCutOutputAtomEquiv data wf Sᶜ false
    let freeDecode := fun a : free.incidence.Atom => (freeAtoms a).val
    let fixedDecode := fun a : fixed.incidence.Atom => (fixedAtoms a).val
    ∀ (freeT : free.incidence.proposition1217Tally) (fixedT : fixed.incidence.proposition1217Tally),
      freeT.start = Finset.univ → freeT.fortyFourCount = 0 →
      fixedT.start = Finset.univ → fixedT.thirtyThreeBCount = 0 → fixedT.fortyFourCount = 0 →
      ∃ (P : M.proposition1217Run) (Q T : M.proposition1217Tally),
        P.start = Finset.univ ∧ P.remaining = S ∧
        P.steps = freeT.steps.map (fun sa => (Finset.univ \ (Sᶜ \ sa.1.image freeDecode), sa.2.image freeDecode)) ∧
        Q.start = S ∧ Q.steps = fixedT.steps.map (fun sa => (sa.1.image fixedDecode, sa.2.image fixedDecode)) ∧
        Q.thirtyThreeBCount = 0 ∧ Q.fortyFourCount = 0 ∧
        T.start = Finset.univ ∧ T.steps = P.steps ++ Q.steps ∧
        T.steps.take P.steps.length = P.steps ∧ T.fortyFourCount = 0 ∧
        T.fourCount = freeT.fourCount + fixedT.fourCount ∧
        freeT.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThree sa.1 sa.2)) ≤
          T.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) ∧
        (∀ sa ∈ T.steps, M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
          M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2) ∧
        (∀ sa ∈ T.steps, M.PieceIsThirtyThreeB sa.1 sa.2 → sa ∈ P.steps ∧ sa.2 ⊆ Sᶜ) := by
  intro M free fixed freeAtoms fixedAtoms freeDecode fixedDecode
    freeT fixedT freeStart freeNo44 fixedStart fixedNoB fixedNo44
  have freeShapes : ∀ sa ∈ freeT.steps,
      free.incidence.PieceIsTwo sa.1 sa.2 ∨ free.incidence.PieceIsThree sa.1 sa.2 ∨
        free.incidence.PieceIsFour sa.1 sa.2 ∨ free.incidence.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    rcases freeT.elementary sa member with two | three | four | pair | bad
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr pair))
    · have excluded := List.countP_eq_zero.mp freeNo44 sa member
      exact False.elim (excluded (decide_eq_true bad))
  obtain ⟨P, pStart, pEnd, pSteps, pFour, pShapes, pInside⟩ :=
    p1218_actual_free_tally_original_run data wf regular Sᶜ freeT freeStart freeShapes
  have pRemaining : P.remaining = S := by simpa using pEnd
  obtain ⟨Q, qStart, qSteps, qFour, qNoB, qNo44, qShapes⟩ :=
    p1218_actual_fixed_tally_original_tally data wf regular S fixedT fixedStart fixedNoB fixedNo44
  have compatible : Q.start = P.remaining := qStart.trans pRemaining.symm
  let T := P.appendTally Q compatible
  have shapes : ∀ sa ∈ T.steps,
      M.PieceIsTwo sa.1 sa.2 ∨ M.PieceIsThree sa.1 sa.2 ∨
        M.PieceIsFour sa.1 sa.2 ∨ M.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    rcases List.mem_append.mp member with first | last
    · exact pShapes sa first
    · rcases qShapes sa last with two | three | four | pair
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
      · exact Or.inr (Or.inr (Or.inl four))
      · exact Or.inr (Or.inr (Or.inr pair.1))
  have pNo44 : ∀ sa ∈ P.steps, ¬ M.PieceIsFortyFour sa.1 sa.2 := by
    intro sa member bad
    rcases pShapes sa member with two | three | four | pair
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad)
    · exact M.false_of_pieceIsPairOfDegree (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour bad) (by decide)
  have no44 : T.fortyFourCount = 0 := by
    change (P.steps ++ Q.steps).countP (fun sa => decide (M.PieceIsFortyFour sa.1 sa.2)) = 0
    rw [List.countP_append]
    apply Nat.add_eq_zero_iff.mpr
    refine ⟨?_, qNo44⟩
    rw [List.countP_eq_zero]
    intro sa member
    simpa only [decide_eq_true_eq] using pNo44 sa member
  have pairCount : P.steps.countP (fun sa => decide (M.PieceIsThirtyThree sa.1 sa.2)) =
      freeT.steps.countP (fun sa => decide (free.incidence.PieceIsThirtyThree sa.1 sa.2)) := by
    rw [pSteps, List.countP_map]
    apply List.countP_congr
    intro sa member
    have mapped : (Finset.univ \ (Sᶜ \ sa.1.image freeDecode), sa.2.image freeDecode) ∈ P.steps := by
      rw [pSteps]
      exact List.mem_map.mpr ⟨sa, member, rfl⟩
    have sameCard : (sa.2.image freeDecode).card = sa.2.card :=
      Finset.card_image_of_injective _ (fun _ _ h => freeAtoms.injective (Subtype.ext h))
    have iffShape := (thirty_iff_card_two (pShapes _ mapped)).trans
      ((Iff.of_eq (congrArg (fun n : ℕ => n = 2) sameCard)).trans
        (thirty_iff_card_two (freeShapes sa member)).symm)
    simpa only [Function.comp_apply, decide_eq_true_eq] using iffShape
  refine ⟨P, Q, T, pStart, pRemaining, pSteps, qStart, qSteps, qNoB, qNo44,
    pStart, rfl, List.take_left, no44,
    ?_, ?_, shapes, ?_⟩
  · change (P.appendTally Q compatible).fourCount = _
    rw [proposition1217_appendTally_fourCount, pFour, qFour]
  · change _ ≤ (P.steps ++ Q.steps).countP _
    rw [List.countP_append, pairCount]
    exact Nat.le_add_right _ _
  · intro sa member isB
    rcases List.mem_append.mp member with first | last
    · exact ⟨first, pInside sa first⟩
    · have excluded := List.countP_eq_zero.mp qNoB sa last
      exact False.elim (excluded (decide_eq_true isB))

end Boltzmann.Molecule.RawIncidence
