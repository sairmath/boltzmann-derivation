module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveNativeCountCore
public import Boltzmann.Molecule.Cutting.Section15ARepairNativeCounts

/-!
# A local selective candidate at its exact native component position

Source: Definition 9.4 and the multiplicity bookkeeping for selective
MAINTR repair. An exact raw-reader prefix decomposition identifies the
same native leaf, without choosing a reader by equal molecule data.
The candidate's genuine port rules out a component-empty output. The
qualified inventory is an explicit structural input; its construction
and the concrete algorithm's candidate witnesses are separate theorems.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
noncomputable section
open Classical

/-- A raw A/B/weak-three candidate gives a genuine native Good component
at exactly the supplied earlier-prefix length. -/
theorem section15SelectiveRawGood_native_entry {source : MoleculeData} {d : ℕ}
    {epsilon : ℝ} {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    (inventory : Section15QualifiedNativeInventory source d)
    (prior : List (ToyCutReadOutput source.incidence d))
    (output : ToyCutReadOutput source.incidence d)
    (later : List (ToyCutReadOutput source.incidence d))
    (sequence : inventory.outputs.map Sigma.fst = prior ++ [output] ++ later)
    (good : source.incidence.Section15SelectiveRawGood d epsilon support prior output) :
    ∃ entry : {entry : Section15QualifiedNativeComponentPosition inventory //
      Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
        (inventory.outputs.get entry.1)}, entry.val.1.val = prior.length := by
  have sequence' : inventory.outputs.map Sigma.fst = prior ++ output :: later := by
    simpa only [List.append_assoc, List.singleton_append] using sequence
  obtain ⟨nativePrior, nativeRest, nativeSequence, priorEq, restEq⟩ :=
    List.map_eq_append_iff.mp sequence'
  obtain ⟨first, nativeTail, restEq', firstEq, _⟩ := List.map_eq_cons_iff.mp restEq
  have fullSequence : inventory.outputs = nativePrior ++ first :: nativeTail := by
    rw [nativeSequence, restEq']
  have rawGood : source.incidence.Section15SelectiveRawGood d epsilon support
      (nativePrior.map Sigma.fst) first.1 := by
    rw [priorEq, firstEq]
    exact good
  have native : Section15NativeCComponent first.1.1 := by
    rcases inventory.qualified first (by rw [fullSequence]; simp) with native | empty
    · exact native
    · obtain ⟨p⟩ := rawGood.hasPort
      exact (empty.false (first.1.1.incidence.moleculeComponentOfEdge
        (first.1.1.incidence.portEdge p))).elim
  have actualGood : Section15NativeOutput.Good epsilon support nativePrior first := by
    rcases rawGood with (goodA | goodB) | weak
    · exact ⟨native, Or.inr (Or.inl goodA)⟩
    · exact ⟨native, Or.inr (Or.inr (Or.inl goodB))⟩
    · exact Section15NativeOutput.good_of_weak epsilon support nativePrior first native weak
  obtain ⟨entry, atBoundary⟩ := section15QualifiedNativeGoodEntry_of_prefix inventory
    nativePrior first nativeTail fullSequence actualGood
  refine ⟨entry, atBoundary.trans ?_⟩
  simpa only [List.length_map] using congrArg List.length priorEq

end
end Boltzmann.Molecule
