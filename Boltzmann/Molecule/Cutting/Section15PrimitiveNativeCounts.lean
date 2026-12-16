module

public import Boltzmann.Molecule.Cutting.Section15PrimitiveNativeInventory
public import Boltzmann.Molecule.Cutting.Section15NativeCounts

/-!
# Native good/bad accounting for the qualified primitive branch

Source: Proposition 15.1 primitive-pair branch and equation (15.1).
This is explicitly the FULL, native-connected, NoTwo C-only context.
The theorem constructs actual cuts, proves one/zero native-component
qualification of every retained leaf, proves the literal cut-tree order,
and counts independent native Good/Bad identities. It is not the full
unqualified Proposition 15.1, nor a partition into strong-degeneracy cells.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical

/-- A single actual primitive cutting sequence satisfies the original
weighted good/bad inequality. All leaves, including the native-empty final
residual, remain present in the type-qualified inventory and cut tree.
No component of a disconnected output is silently omitted or reclassified. -/
theorem section15Primitive_exists_qualified_native_gain (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule) (full : data.incidence.IsFull)
    (noTwo : data.incidence.NoTwoOvSegments)
    (connected : Subsingleton data.incidence.MoleculeComponent)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    {a b : data.incidence.Atom}
    (primitive : data.incidence.Section15PrimitivePair data.layers a b)
    (strong : data.Section15StrongDegeneratePair wf d epsilon support a b) :
    ∃ ops : List (RawIncidence.ToyMainAction data.incidence),
    ∃ inventory : Section15QualifiedNativeInventory data d,
      inventory.outputs = data.section15PrimitiveNativeCompleteOutputs wf allC a b ops d ∧
      ops.foldl (fun S op => S \ op.atoms) (Finset.univ \ {a, b}) = ∅ ∧
      (data.section15PrimitiveNativeTree wf allC a b ops d).leaves =
        inventory.outputs.map Sigma.fst ∧
      (∀ entry : Section15QualifiedNativeComponentPosition inventory,
        Section15NativeOutput.Good epsilon support
            (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1) ∨
          Section15NativeOutput.Normal epsilon support
            (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1)) ∧
      IsEmpty (data.section15PrimitiveRemainderReplay wf allC a b ops).remainder.incidence.MoleculeComponent ∧
      1 ≤ section15QualifiedNativeGoodCount epsilon support inventory ∧
      section15QualifiedNativeBadCount inventory = 0 ∧
      initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) -
          (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) ≥ initialLinkUpsilon d / 2 := by
  obtain ⟨ops, exhausted, firstGood, qualified, later, residual⟩ :=
    data.section15Primitive_exists_native_outputs wf allC full noTwo connected d epsilon
      support primitive strong
  have empty : IsEmpty
      (data.section15PrimitiveNativeResidual wf allC a b ops d).1.1.incidence.MoleculeComponent := by
    rw [data.section15PrimitiveNativeResidual_forget wf allC a b ops d]
    exact residual
  let inventory : Section15QualifiedNativeInventory data d :=
    ⟨data.section15PrimitiveNativeCompleteOutputs wf allC a b ops d, by
      intro output member
      rcases List.mem_append.mp member with member | member
      · exact Or.inl (qualified output member).1
      · have eq := List.mem_singleton.mp member
        exact Or.inr (eq ▸ empty)⟩
  have noBad : ∀ output ∈ inventory.outputs, ¬ Section15NativeOutput.Bad output := by
    intro output member
    rcases List.mem_append.mp member with member | member
    · exact (qualified output member).2
    · have eq := List.mem_singleton.mp member
      have emptyOutput : IsEmpty output.1.1.incidence.MoleculeComponent := eq ▸ empty
      intro bad
      letI := emptyOutput
      have zero : Nat.card output.1.1.incidence.MoleculeComponent = 0 := Nat.card_of_isEmpty
      have one := bad.1.2.2.2
      omega
  have good44 := data.section15Strong_actual_first_pair_goodFortyFour wf allC full
    d epsilon support strong
  have firstAny (prior : List (Section15NativeOutput data d)) :
      Section15NativeOutput.Good epsilon support prior
        (data.section15PrimitiveFirstNativeOutput wf a b d) :=
    ⟨firstGood.1, Or.inr (Or.inr (Or.inr (Or.inl good44)))⟩
  have classified (entry : Section15QualifiedNativeComponentPosition inventory) :
      Section15NativeOutput.Good epsilon support
          (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Normal epsilon support
          (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1) := by
    have member := List.get_mem inventory.outputs entry.1
    rcases List.mem_append.mp member with member | member
    · have inOutput := member
      rcases List.mem_cons.mp member with first | laterMember
      · rw [first]
        exact Or.inl (firstAny _)
      · have inTail : inventory.outputs.get entry.1 ∈
            (data.section15PrimitiveNativeOutputs wf allC a b ops d).tail := by
          simpa only [section15PrimitiveNativeOutputs, List.tail_cons] using laterMember
        obtain ⟨elementary, noFour, noB, noFortyFour⟩ := later _ inTail
        exact Section15NativeOutput.good_or_normal_of_elementary_without_exceptional
          epsilon support (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1)
          (qualified _ inOutput).1 elementary noFour noB noFortyFour
    · have eq := List.mem_singleton.mp member
      have emptyOutput : IsEmpty (inventory.outputs.get entry.1).1.1.incidence.MoleculeComponent :=
        eq ▸ empty
      exact (emptyOutput.false entry.2).elim
  let firstIndex : Fin inventory.outputs.length := ⟨0, by
    simp only [inventory, section15PrimitiveNativeCompleteOutputs,
      section15PrimitiveNativeOutputs, List.length_append, List.length_cons,
      List.length_nil]
    omega⟩
  have goodIndexed : Section15NativeOutput.Good epsilon support
      (inventory.outputs.take firstIndex.val) (inventory.outputs.get firstIndex) := by
    change Section15NativeOutput.Good epsilon support []
      (data.section15PrimitiveFirstNativeOutput wf a b d)
    exact firstGood
  have goodCount := section15QualifiedNativeGoodCount_pos inventory firstIndex goodIndexed
  have badCount := section15QualifiedNativeBadCount_zero inventory noBad
  exact ⟨ops, inventory, rfl, exhausted,
    data.section15PrimitiveNativeTree_leaves wf allC a b ops d,
    classified, residual, goodCount, badCount,
    section15QualifiedNative_weighted_gain_of_one_good_no_bad epsilon support inventory
      goodCount badCount⟩

end
end Boltzmann.Molecule.MoleculeData
