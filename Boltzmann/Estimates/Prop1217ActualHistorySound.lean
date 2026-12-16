module

public import Boltzmann.Estimates.Prop1217ActualTallyComponents
public import Boltzmann.Estimates.Prop1217ActualBrokenPartnerGood
public import Boltzmann.Molecule.Cutting.CutSequenceInvariants

/-!
# Soundness of the actual tally and its subsequent legal history

The recorded complete tally supplies the original dead-segment witnesses,
disjoint components and nonempty pieces. The existing actual prior-atom
consumer locates the dead witness in the literal preceding list. This
public producer is needed when Lemma 12.6 is applied again after a real
refinement branch; no Sound certificate is a new input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The same physical tally generates Sound and every legal continuation
inherits it. In particular a refined list is never recast as a new tally. -/
theorem q1217_actual_history_sound {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (whole : T.start = Finset.univ) :
    (q1217TallyComponents T).Sound ∧
    ∀ (tree : OperationTree M (Definition94Variables d M)) (branch : tree.Branch)
      (support : Set (Definition94Variables d M)),
      branch.Legal ⟨q1217TallyComponents T, support⟩ →
      (branch.run ⟨q1217TallyComponents T, support⟩).molecule.Sound := by
  have getStep (i : ℕ) (X : M.CutComponent)
      (atIndex : (q1217TallyComponents T)[i]? = some X) :
      ∃ sa, T.steps[i]? = some sa ∧ X = (CutComponent.remainderOf M sa.1).piece sa.2 := by
    change (T.steps.map fun sa => (CutComponent.remainderOf M sa.1).piece sa.2)[i]? = some X at atIndex
    rw [List.getElem?_map] at atIndex
    obtain ⟨sa, member, same⟩ := Option.map_eq_some_iff.mp atIndex
    exact ⟨sa, member, same.symm⟩
  have sound : (q1217TallyComponents T).Sound := by
    constructor
    · intro i X atIndex e broken
      obtain ⟨sa, atStep, rfl⟩ := getStep i X atIndex
      have current := List.mem_of_getElem? atStep
      change ¬ M.SegmentIntact sa.1 e at broken
      obtain ⟨r, onSegment, removed⟩ := Finset.not_subset.mp broken
      obtain ⟨sb, member, inPiece⟩ := q1217_exists_step_of_mem T (a := r) (whole ▸ Finset.mem_univ r)
      have different : sa ≠ sb := by
        intro same
        subst sb
        exact removed (T.piece_subset sa current inPiece)
      have before : M.CutPrecedes (q1217StepsCutTree M T.steps) sb.2 sa.2 := by
        rcases q1217_tally_steps_compare_states T current member different with
          ⟨_order, _apart, subset⟩ | ⟨order, _apart, _subset⟩
        · exact (removed (subset (T.piece_subset sb member inPiece))).elim
        · exact order
      have prior : M.PriorAtom (q1217_actual_tally_splittingData D T) sa.2 r :=
        ⟨sb.2, before, inPiece⟩
      obtain ⟨Y, inTake, inEarlier⟩ := q1217_actual_prior_atom_component D T atStep prior
      obtain ⟨k, atTake⟩ := List.mem_iff_getElem?.mp inTake
      have earlier : k < i :=
        (List.getElem?_eq_some_iff.mp atTake).1.trans_le (List.length_take_le i _)
      refine ⟨k, earlier, Y, ?_, r, onSegment, inEarlier⟩
      rwa [List.getElem?_take_of_lt earlier] at atTake
    · intro i j different X Y first second
      obtain ⟨sa, atFirst, rfl⟩ := getStep i X first
      obtain ⟨sb, atSecond, rfl⟩ := getStep j Y second
      have distinct : sa ≠ sb := by
        intro same
        apply different
        exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp atFirst).1 T.steps_nodup).mp
          (by rw [atFirst, atSecond, same])
      rcases q1217_tally_steps_compare T (List.mem_of_getElem? atFirst)
          (List.mem_of_getElem? atSecond) distinct with ⟨_order, apart⟩ | ⟨_order, apart⟩
      · exact apart.mono_right (T.piece_subset sb (List.mem_of_getElem? atSecond))
      · exact (apart.mono_right (T.piece_subset sa (List.mem_of_getElem? atFirst))).symm
    · intro X member
      obtain ⟨sa, inSteps, rfl⟩ := List.mem_map.mp member
      exact proposition1217_pieceIsElementary_nonempty (T.elementary sa inSteps)
  exact ⟨sound, fun _ branch _ legal => branch.sound_run _ legal sound⟩

end Boltzmann.HardSphere
