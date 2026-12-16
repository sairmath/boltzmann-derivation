module

public import Boltzmann.Molecule.Cutting.Section15ExportDownNoBBasic
public import Boltzmann.Molecule.Cutting.Section15CombinedPrimitiveSupportGain
public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventoryCore

/-!
# Section 15 DOWN exports: the primitive branch has no `{33B}` leaf

Locked arXiv:2408.07818v3: Proposition 15.1's primitive strong-degeneracy
branch and equation (15.1) (printed p. 177), Definition 9.4 and
Proposition 12.5 Choice 1, as in the original modules.

The primitive native cut tree `section15PrimitiveNativeTree` has three kinds
of leaves: the first free pair `{a, b}`, a `{44}` molecule
(`section15Strong_actual_first_pair_fortyFour`); the later outputs of the
chosen actual sequence, which are elementary with no `{33B}` shape (the
conjunct `later` of `section15Primitive_exists_native_outputs`, dropped by
`section15Primitive_exists_qualified_native_gain`); and the final residual,
which has no molecule component.

* `section15Primitive_exists_qualified_native_gain_noB`: the twin of
  `section15Primitive_exists_qualified_native_gain`, with the same binders,
  the same chosen sequence, inventory and proof and the same conclusion,
  plus the last conjunct `∀ leaf ∈ (section15PrimitiveNativeTree ...).leaves,
  ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ`.
* `section15CombinedCell_primitive_cell_gain_noB`: the binders of
  `section15CombinedCell_primitive_cell_gain`, concluding the body of
  `Section15NativeCellGain` together with the same conjunct on the same tree.
  The strong primitive pair of the profile (`section15StrongProfile_primitive`)
  is restricted to the physical support (the combined cell lies in the
  strong cell), and the twin above runs on that support directly.

Nonclaims: the `{33B}` separation, the other Section 15 branches and their
dispatch are not treated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- **Twin of `section15Primitive_exists_qualified_native_gain` with no `{33B}`
leaf**: the same binders, chosen sequence, inventory and conclusion, and no
leaf of the native cut tree of that sequence is a `{33B}` molecule. -/
theorem section15Primitive_exists_qualified_native_gain_noB (data : MoleculeData)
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
          (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) ≥ initialLinkUpsilon d / 2 ∧
      ∀ leaf ∈ (data.section15PrimitiveNativeTree wf allC a b ops d).leaves,
        ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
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
  have noB : ∀ leaf ∈ (data.section15PrimitiveNativeTree wf allC a b ops d).leaves,
      ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
    intro leaf member
    rw [data.section15PrimitiveNativeTree_leaves wf allC a b ops d] at member
    obtain ⟨output, outputMember, rfl⟩ := List.mem_map.mp member
    rcases List.mem_append.mp outputMember with member | member
    · rcases List.mem_cons.mp member with first | laterMember
      · subst first
        exact section15ExportNoB_of_fortyFour
          (data.section15Strong_actual_first_pair_fortyFour wf allC full strong.2.1)
      · have inTail : output ∈ (data.section15PrimitiveNativeOutputs wf allC a b ops d).tail := by
          simpa only [section15PrimitiveNativeOutputs, List.tail_cons] using laterMember
        exact (later _ inTail).2.2.1
    · have eq := List.mem_singleton.mp member
      have emptyOutput : IsEmpty output.1.1.incidence.MoleculeComponent := eq ▸ empty
      exact section15ExportNoB_of_isEmpty emptyOutput
  exact ⟨ops, inventory, rfl, exhausted,
    data.section15PrimitiveNativeTree_leaves wf allC a b ops d,
    classified, residual, goodCount, badCount,
    section15QualifiedNative_weighted_gain_of_one_good_no_bad epsilon support inventory
      goodCount badCount, noB⟩

/-- **The primitive branch with no `{33B}` leaf**: the binders of
`section15CombinedCell_primitive_cell_gain`, and the body of
`Section15NativeCellGain` together with the conjunct that no leaf of the same
native cut tree is a `{33B}` molecule. -/
theorem section15CombinedCell_primitive_cell_gain_noB (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule) (full : source.incidence.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (native : Subsingleton source.incidence.MoleculeComponent)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (primitive : source.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile) :
    ∃ (inventory : Section15QualifiedNativeInventory source d)
      (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩),
      inventory.outputs.map Sigma.fst = tree.leaves ∧
      (∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅) ∧
      (∀ entry : Section15QualifiedNativeComponentPosition inventory,
        Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
            (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Normal epsilon support (inventory.outputs.take entry.1.val)
            (inventory.outputs.get entry.1) ∨
        Section15NativeOutput.Bad (inventory.outputs.get entry.1)) ∧
      initialLinkUpsilon d / 2 ≤
        initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) -
          (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) ∧
      ∀ leaf ∈ tree.leaves, ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
  obtain ⟨a, b, pair, strong⟩ :=
    source.section15StrongProfile_primitive wf orientation profile.1 primitive d epsilon
  have physical : source.Section15StrongDegeneratePair wf d epsilon support a b := by
    obtain ⟨layer, adjacent, ends, restricted⟩ := strong
    exact ⟨layer, adjacent, ends, fun _ member => restricted (contained member).1⟩
  obtain ⟨ops, inventory, _, _, leaves, classification, _, _, _, gain, noB⟩ :=
    source.section15Primitive_exists_qualified_native_gain_noB wf allC full noTwo native d epsilon
      support pair physical
  let tree := source.section15PrimitiveNativeTree wf allC a b ops d
  have noEmpty := source.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native a
  have invariants := tree.leaves_invariants wf allC noTwo noEmpty
  refine ⟨inventory, tree, leaves.symm, ?_, ?_, gain, noB⟩
  · intro output member
    have actual : output.1 ∈ tree.leaves := by
      rw [leaves]
      exact List.mem_map.mpr ⟨output, member, rfl⟩
    exact (invariants output.1 actual).2.2.2
  · intro entry
    rcases classification entry with good | normal
    · exact Or.inl good
    · exact Or.inr (Or.inl normal)

end
end Boltzmann.Molecule.MoleculeData
