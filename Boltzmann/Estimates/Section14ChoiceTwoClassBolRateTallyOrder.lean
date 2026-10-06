module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeafKinds
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateClockMask
public import Boltzmann.Molecule.Section14FixedTopSpineOrderProof

/-!
# The word of the tally sided spine (node B5)

Locked arXiv:2408.07818v3, Definition 8.16 ((8.7), the cutting order) and
Section 14.3 Point 5 (printed pp. 176--177).

* `executionOrder_eq_map`: for a sided spine without empty edges whose
  innermost free molecule has at most one atom (F2, `sidedSpineOrder`), the
  terminal execution order is the peel order of its atoms, each atom read as
  its terminal;
* `tallyBlocks`: the word blocks of a recorded cutting: a step whose peel order
  is a pair `[a, b]` and which is selected as a far pair is ONE block
  `pair a b`; every other atom is a single block;
* `wordSteps_tallyBlocks`: the steps of the word are the peel order;
* `mem_tallyBlocks_single`, `mem_tallyBlocks_pair`: where the blocks come from.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open Section14FixedTopCutStepLaw

noncomputable section

/-- **The execution order of a sided spine is its peel order.** -/
theorem executionOrder_eq_map {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}
    (spine : SidedSpine tree) (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (baseSmall : spine.BaseSmall) :
    ActualTerminalExecutionOrder.terminalExecutionOrder tree =
      (sidedSpineAtoms spine).map (terminalOfOriginalAtom tree) := by
  obtain ⟨one, nodup, complete, index⟩ :=
    Section14FixedTopSpineOrderProof.sidedSpineOrder spine noEmpty baseSmall
  have lengthAtoms : (sidedSpineAtoms spine).length = Fintype.card data.incidence.Atom :=
    Section14FixedTopSpineOrderProof.length_eq_card_of_nodup_complete nodup complete
  have countEq : terminalCount tree = Fintype.card data.incidence.Atom := by
    rw [← Fintype.card_fin (terminalCount tree), ← Fintype.card_congr (terminalEquivFin tree)]
    exact Fintype.card_congr (originalAtomEquiv tree one)
  apply List.ext_getElem
  · rw [ActualTerminalExecutionOrder.length_terminalExecutionOrder, List.length_map, lengthAtoms, countEq]
  · intro k first second
    rw [List.getElem_map]
    unfold ActualTerminalExecutionOrder.terminalExecutionOrder
    rw [List.getElem_ofFn]
    apply (terminalEquivFin tree).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rw [index]
    have get := List.get_idxOf nodup ⟨k, by simpa only [List.length_map] using second⟩
    simpa only [List.get_eq_getElem] using get.symm

section Blocks

variable (M : RawIncidence) {T : Type*} (t : M.Atom → T)
  (farStep : Finset M.Atom × Finset M.Atom → Prop)

/-- The word blocks of one recorded step. -/
def stepBlocks (entry : Finset M.Atom × Finset M.Atom) : List (WordBlock T) :=
  match stepAtoms M entry.1 entry.2 with
  | [a, b] => if farStep entry then [WordBlock.pair (t a) (t b)]
      else [WordBlock.single (t a), WordBlock.single (t b)]
  | atoms => atoms.map fun a => WordBlock.single (t a)

/-- The word blocks of a recorded cutting. -/
def tallyBlocks (steps : List (Finset M.Atom × Finset M.Atom)) : List (WordBlock T) :=
  steps.flatMap (stepBlocks M t farStep)

theorem wordSteps_map_single (atoms : List M.Atom) :
    wordSteps (atoms.map fun a => WordBlock.single (t a)) = atoms.map t := by
  induction atoms with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, wordSteps, List.flatMap_cons, WordBlock.steps, List.singleton_append] at ih ⊢
      rw [ih]

theorem wordSteps_stepBlocks (entry : Finset M.Atom × Finset M.Atom) :
    wordSteps (stepBlocks M t farStep entry) = (stepAtoms M entry.1 entry.2).map t := by
  unfold stepBlocks
  split
  · rename_i a b listed
    rw [listed]
    split_ifs
    · rfl
    · rfl
  · exact wordSteps_map_single M t _

theorem wordSteps_tallyBlocks (steps : List (Finset M.Atom × Finset M.Atom)) :
    wordSteps (tallyBlocks M t farStep steps) = (tallyAtoms M steps).map t := by
  induction steps with
  | nil => rfl
  | cons entry rest ih =>
      have split : wordSteps (tallyBlocks M t farStep (entry :: rest)) =
          wordSteps (stepBlocks M t farStep entry) ++ wordSteps (tallyBlocks M t farStep rest) := by
        simp only [tallyBlocks, wordSteps, List.flatMap_cons, List.flatMap_append]
      rw [split, ih, wordSteps_stepBlocks]
      simp only [tallyAtoms, List.flatMap_cons, List.map_append]

/-- A single block comes from an atom of a step that is not a selected pair. -/
theorem mem_stepBlocks_single (entry : Finset M.Atom × Finset M.Atom) (x : T)
    (member : WordBlock.single x ∈ stepBlocks M t farStep entry) :
    ∃ a ∈ stepAtoms M entry.1 entry.2, x = t a ∧
      ∀ b c, stepAtoms M entry.1 entry.2 = [b, c] → ¬ farStep entry := by
  unfold stepBlocks at member
  split at member
  · rename_i b c listed
    split_ifs at member with far
    · simp only [List.mem_singleton, reduceCtorEq] at member
    · simp only [List.mem_cons, WordBlock.single.injEq, List.not_mem_nil, or_false] at member
      rcases member with same | same
      · exact ⟨b, by rw [listed]; simp, same, fun _ _ _ => far⟩
      · exact ⟨c, by rw [listed]; simp, same, fun _ _ _ => far⟩
  · rename_i atoms notPair
    obtain ⟨a, inAtoms, same⟩ := List.mem_map.mp member
    refine ⟨a, inAtoms, (WordBlock.single.inj same).symm, ?_⟩
    intro b c listed
    exact absurd listed (notPair b c)

/-- A pair block comes from a selected step whose peel order is that pair. -/
theorem mem_stepBlocks_pair (entry : Finset M.Atom × Finset M.Atom) (x y : T)
    (member : WordBlock.pair x y ∈ stepBlocks M t farStep entry) :
    farStep entry ∧ ∃ a b, stepAtoms M entry.1 entry.2 = [a, b] ∧ x = t a ∧ y = t b := by
  unfold stepBlocks at member
  split at member
  · rename_i a b listed
    split_ifs at member with far
    · simp only [List.mem_singleton, WordBlock.pair.injEq] at member
      exact ⟨far, a, b, listed, member.1, member.2⟩
    · simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self] at member
  · simp only [List.mem_map, reduceCtorEq, and_false, exists_false] at member

theorem mem_tallyBlocks_single (steps : List (Finset M.Atom × Finset M.Atom)) (x : T)
    (member : WordBlock.single x ∈ tallyBlocks M t farStep steps) :
    ∃ entry ∈ steps, ∃ a ∈ stepAtoms M entry.1 entry.2, x = t a ∧
      ∀ b c, stepAtoms M entry.1 entry.2 = [b, c] → ¬ farStep entry := by
  obtain ⟨entry, inSteps, inBlocks⟩ := List.mem_flatMap.mp member
  exact ⟨entry, inSteps, mem_stepBlocks_single M t farStep entry x inBlocks⟩

theorem mem_tallyBlocks_pair (steps : List (Finset M.Atom × Finset M.Atom)) (x y : T)
    (member : WordBlock.pair x y ∈ tallyBlocks M t farStep steps) :
    ∃ entry ∈ steps, farStep entry ∧ ∃ a b, stepAtoms M entry.1 entry.2 = [a, b] ∧ x = t a ∧ y = t b := by
  obtain ⟨entry, inSteps, inBlocks⟩ := List.mem_flatMap.mp member
  exact ⟨entry, inSteps, mem_stepBlocks_pair M t farStep entry x y inBlocks⟩

end Blocks

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
