module

public import Boltzmann.Molecule.Cutting.Prop1218ActualFreePairClassification

/-!
# No exceptional shapes in the literal replay of an actual free tally

Replay the supplied actual free-output tally once. Reflect every potential
original 33B to its native source piece; native 33A remains 33A through
the same intermediate deletion. Two/Three/Four/33 shape transport excludes
44. The actual chronological list, endpoint and Four count are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

open Classical MoleculeData.GeneralCutComponents

/-- A free-output tally without 33B or 44 replays to an original prefix
with neither exceptional shape and the exact same Four count. -/
theorem p133_actual_free_tally_noExceptional_replay
    (data : MoleculeData) (wf : data.WellFormed) (regular : data.incidence.IsRegular)
    (A : Finset data.incidence.Atom) :
    let M := data.incidence
    let F := generalCutOutputData data wf A true
    let atoms := generalCutOutputAtomEquiv data wf A true
    let decode := fun a : F.incidence.Atom => (atoms a).val
    ∀ T : F.incidence.proposition1217Tally,
      T.start = Finset.univ → T.thirtyThreeBCount = 0 → T.fortyFourCount = 0 →
      ∃ R : M.proposition1217Run,
        R.start = Finset.univ ∧ R.remaining = Finset.univ \ A ∧
        R.steps = T.steps.map (fun sa =>
          (Finset.univ \ (A \ sa.1.image decode), sa.2.image decode)) ∧
        R.fourCount = T.fourCount ∧
        ∀ sa ∈ R.steps, ¬ M.PieceIsThirtyThreeB sa.1 sa.2 ∧
          ¬ M.PieceIsFortyFour sa.1 sa.2 := by
  intro M F atoms decode T start noB no44
  have nativeNo44 : ∀ sa ∈ T.steps, ¬ F.incidence.PieceIsFortyFour sa.1 sa.2 := by
    intro sa member
    simpa only [decide_eq_true_eq] using List.countP_eq_zero.mp no44 sa member
  have shapes : ∀ sa ∈ T.steps,
      F.incidence.PieceIsTwo sa.1 sa.2 ∨ F.incidence.PieceIsThree sa.1 sa.2 ∨
      F.incidence.PieceIsFour sa.1 sa.2 ∨ F.incidence.PieceIsThirtyThree sa.1 sa.2 := by
    intro sa member
    rcases T.elementary sa member with two | three | four | pair | large
    · exact Or.inl two
    · exact Or.inr (Or.inl three)
    · exact Or.inr (Or.inr (Or.inl four))
    · exact Or.inr (Or.inr (Or.inr pair))
    · exact False.elim (nativeNo44 sa member large)
  obtain ⟨R, rStart, rEnd, rSteps, rFour, rShapes, _inside⟩ :=
    p1218_actual_free_tally_original_run data wf regular A T start shapes
  refine ⟨R, rStart, rEnd, rSteps, rFour, ?_⟩
  intro sa member
  constructor
  · intro bad
    rw [rSteps] at member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    have injective : Function.Injective decode := fun _ _ h => atoms.injective (Subtype.ext h)
    have imageMember (b : F.incidence.Atom) : decode b ∈ old.1.image decode ↔ b ∈ old.1 := by
      constructor
      · intro present
        obtain ⟨c, inOld, equal⟩ := Finset.mem_image.mp present
        exact injective equal ▸ inOld
      · intro present
        exact Finset.mem_image.mpr ⟨b, present, rfl⟩
    have nativeState : (Finset.univ.filter (fun b : F.incidence.Atom =>
        decode b ∉ A \ old.1.image decode)) = old.1 := by
      ext b
      have selected : decode b ∈ A := of_decide_eq_true (atoms b).property
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        selected, true_and, imageMember, not_not]
    have contains : old.2 ⊆ Finset.univ.filter (fun b => decode b ∉ A \ old.1.image decode) := by
      rw [nativeState]
      exact T.piece_subset old oldMember
    have reflected := p1218_actual_free_thirtyThreeB_reflect data wf regular A
      (A \ old.1.image decode) Finset.sdiff_subset old.2 contains
    rw [nativeState] at reflected
    have nativeBad := reflected (T.elementary old oldMember) (nativeNo44 old oldMember) bad
    exact (List.countP_eq_zero.mp noB) old oldMember (decide_eq_true nativeBad)
  · intro large
    rcases rShapes sa member with two | three | four | pair
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsTwo two)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour large)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsThree three)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour large)
    · exact M.false_of_pieceIsSinglePair (M.pieceIsSingleOfDegree_of_pieceIsFour four)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour large)
    · exact M.false_of_pieceIsPairOfDegree (M.pieceIsPairOfDegree_of_pieceIsThirtyThree pair)
        (M.pieceIsPairOfDegree_of_pieceIsFortyFour large) (by decide)

end Boltzmann.Molecule.RawIncidence
