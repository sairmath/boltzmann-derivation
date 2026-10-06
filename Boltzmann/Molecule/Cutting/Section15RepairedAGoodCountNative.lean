module

public import Boltzmann.Molecule.Cutting.Section15RepairedAGoodCountPositions
public import Boltzmann.Molecule.Cutting.Section15ARepairNativeCounts

/-!
# Native component identity at one repaired original A-record

Source: Definition 9.4 and Proposition 15.1. An exact block occurrence in
a qualified full native inventory supplies a genuine Good component at
its original boundary. The raw reader equality preserves the complete
prior time witnesses. No particular choice of legitimate native origins
is required, because the proved GoodA/weak-three criteria do not depend
on choosing new links or changing original readers.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- A block's first Good is counted at the length of its exact raw prior
list in any qualified inventory of those same actual reader outputs. -/
theorem section15QualifiedNativeGoodEntry_of_reader_block {source : MoleculeData} {d : ℕ}
    {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    (inventory : Section15QualifiedNativeInventory source d)
    (prior block later : List (ToyCutReadOutput source.incidence d))
    (sequence : inventory.outputs.map Sigma.fst = prior ++ block ++ later)
    (good : source.incidence.Section15ARepairBlockGood d epsilon support prior block) :
    ∃ entry : {entry : Section15QualifiedNativeComponentPosition inventory //
      Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
        (inventory.outputs.get entry.1)}, entry.val.1.val = prior.length := by
  have firstGood : ∃ first tail, block = first :: tail ∧
      (first.1.incidence.ToyGoodThirtyThreeA first.1.layers d epsilon
        (first.2 '' support) Finset.univ Finset.univ ∨
       source.incidence.Section15NativeWeakGoodThree d epsilon support prior first) := by
    rcases good with ⟨first, equal, good⟩ | ⟨first, second, equal, weak, _⟩
    · exact ⟨first, [], equal, Or.inl good⟩
    · exact ⟨first, [second], equal, Or.inr weak⟩
  obtain ⟨rawFirst, rawTail, blockEq, goodFirst⟩ := firstGood
  have sequence' : inventory.outputs.map Sigma.fst = prior ++ rawFirst :: (rawTail ++ later) := by
    simpa only [blockEq, List.append_assoc, List.cons_append] using sequence
  obtain ⟨nativePrior, nativeRest, nativeSequence, priorEq, restEq⟩ :=
    List.map_eq_append_iff.mp sequence'
  obtain ⟨first, nativeTail, restEq', firstEq, _⟩ := List.map_eq_cons_iff.mp restEq
  have fullSequence : inventory.outputs = nativePrior ++ first :: nativeTail := by
    rw [nativeSequence, restEq']
  have firstGoodActual :
      first.1.1.incidence.ToyGoodThirtyThreeA first.1.1.layers d epsilon
        (first.1.2 '' support) Finset.univ Finset.univ ∨
      source.incidence.Section15NativeWeakGoodThree d epsilon support
        (nativePrior.map Sigma.fst) first.1 := by
    rw [priorEq, firstEq]
    exact goodFirst
  have hasPort : Nonempty first.1.1.incidence.Port := by
    rcases firstGoodActual with goodA | weak
    · obtain ⟨_, _, _, _, ⟨p, _, _⟩, _⟩ := goodA.1.1
      exact ⟨p⟩
    · obtain ⟨_, _, _, _, ⟨p, _, _⟩, _⟩ := weak
      exact ⟨p⟩
  have native : Section15NativeCComponent first.1.1 := by
    rcases inventory.qualified first (by rw [fullSequence]; simp) with native | empty
    · exact native
    · obtain ⟨p⟩ := hasPort
      exact (empty.false (first.1.1.incidence.moleculeComponentOfEdge
        (first.1.1.incidence.portEdge p))).elim
  have actualGood : Section15NativeOutput.Good epsilon support nativePrior first := by
    rcases firstGoodActual with goodA | weak
    · exact ⟨native, Or.inr (Or.inl goodA)⟩
    · exact Section15NativeOutput.good_of_weak epsilon support nativePrior first native weak
  obtain ⟨entry, atBoundary⟩ := section15QualifiedNativeGoodEntry_of_prefix inventory
    nativePrior first nativeTail fullSequence actualGood
  refine ⟨entry, atBoundary.trans ?_⟩
  simpa only [List.length_map] using congrArg List.length priorEq

end
end Boltzmann.Molecule
