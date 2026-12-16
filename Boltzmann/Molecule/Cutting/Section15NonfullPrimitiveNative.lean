module

public import Boltzmann.Molecule.Cutting.Section15NonfullPrimitiveRemainder
public import Boltzmann.Molecule.Cutting.Section15PrimitiveNativeCounts

/-!
# Actual primitive native accounting under original endpoint compatibility

Source: Definition 9.4, Proposition 12.5 Choice 1, and Proposition 15.1.
True original native connectedness and the actual primitive atom exclude
initial empty spectators. Local strong-pair eligibility, not ambient
fullness, proves the first actual output is a good native forty-four.
The endpoint-local continuation supplies all later actual qualifications.
The existing original readers, free-before-fixed tree, residual and native
component-index counts are reused unchanged. The two original one-sided
endpoint conditions remain explicit INTERNAL qualifications; this is not
the unrestricted nonfull proposition or a finite support partition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical

/-- Original native connectedness excludes empty spectators, and the
literal strong-pair end test derives the first free output's native shape. -/
theorem section15NonfullPrimitiveFirst_native (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (noTwo : data.incidence.NoTwoOvSegments)
    (connected : Subsingleton data.incidence.MoleculeComponent)
    {a b : data.incidence.Atom} (parent : data.incidence.Parent a b)
    (ends : data.Section15StrongPairEnds wf a b) :
    Section15NativeCComponent (data.toyCutOutput wf {a, b} true) := by
  have noEmpty := data.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts connected a
  have shape := data.section15NonfullStrongPair_first_fortyFour wf allC (Or.inl parent) ends
  refine ⟨data.toyCutOutput_wellFormed wf {a, b} true,
    data.toyCutOutput_isCMolecule wf {a, b} true allC,
    data.toyCutOutput_noTwoOvSegments wf allC noTwo {a, b} true, ?_⟩
  exact (data.toyCutOutput wf {a, b} true).toy_wholeElementary_moleculeComponent_card
    (data.toyCutOutput_wellFormed wf {a, b} true)
    (data.toyCutOutput_isCMolecule wf {a, b} true allC)
    (data.toyCutOutput_emptyEndEdges wf {a, b} true noEmpty)
    (Or.inr (Or.inr (Or.inr (Or.inr shape))))

/-- Every literal decorated output is its unique native component, with
independent Bad excluded. No original full or output qualification premise
is supplied; original endpoint compatibility derives the continuation. -/
theorem section15NonfullPrimitive_exists_native_outputs (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (noTwo : data.incidence.NoTwoOvSegments)
    (connected : Subsingleton data.incidence.MoleculeComponent)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    {a b : data.incidence.Atom}
    (primitive : data.incidence.Section15PrimitivePair data.layers a b)
    (strong : data.Section15StrongDegeneratePair wf d epsilon support a b)
    (originalBottom : data.incidence.NoCBottomFixedEndIn Finset.univ
      (data.incidence.descendantsIn (Finset.univ \ {a, b}) a))
    (originalTop : data.incidence.NoCTopFixedEndIn Finset.univ
      ((Finset.univ \ {a, b}) \ data.incidence.descendantsIn (Finset.univ \ {a, b}) a)) :
    ∃ ops : List (RawIncidence.ToyMainAction data.incidence),
      ops.foldl (fun S op => S \ op.atoms) (Finset.univ \ {a, b}) = ∅ ∧
      Section15NativeOutput.Good epsilon support []
        (data.section15PrimitiveFirstNativeOutput wf a b d) ∧
      (∀ output ∈ data.section15PrimitiveNativeOutputs wf allC a b ops d,
        Section15NativeCComponent output.1.1 ∧ ¬ Section15NativeOutput.Bad output) ∧
      (∀ output ∈ (data.section15PrimitiveNativeOutputs wf allC a b ops d).tail,
        output.1.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ output.1.1.incidence.PieceIsFour Finset.univ Finset.univ ∧
        ¬ output.1.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
        ¬ output.1.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∧
      IsEmpty (data.section15PrimitiveRemainderReplay wf allC a b ops).remainder.incidence.MoleculeComponent := by
  have ovConnected := data.incidence.section15_native_connected_isOvConnected
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts connected
  obtain ⟨ops, exhausted, firstGood, later, noFour, residual⟩ :=
    data.section15NonfullPrimitive_exists_actual_sequence wf allC noTwo ovConnected d epsilon
      support primitive strong originalBottom originalTop
  obtain ⟨ends, _⟩ := strong.2.2
  have firstNative := data.section15NonfullPrimitiveFirst_native wf allC noTwo connected
    primitive.2.1 ends
  have noEmpty := data.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts connected a
  have kinds := data.incidence.toyCutMainActions_isCMolecule allC (Finset.univ \ {a, b})
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b) ops
  have pairs := data.incidence.section15CutMainActions_noTwo allC (Finset.univ \ {a, b})
    (data.toyCutOutput wf {a, b} false) (data.toyCutOutput_wellFormed wf {a, b} false)
    (data.section15PrimitiveRemainderMap wf allC a b) ops
    (data.toyCutOutput_noTwoOvSegments wf allC noTwo {a, b} false)
  have originalMember (output : Section15NativeOutput data d)
      (member : output ∈ data.section15PrimitiveNativeOutputs wf allC a b ops d) :
      output.1.1 ∈ data.toyCutOutput wf {a, b} true ::
        (data.section15PrimitiveRemainderReplay wf allC a b ops).outputs := by
    rw [← data.section15PrimitiveNativeOutputs_forget wf allC a b ops d]
    exact List.mem_map.mpr ⟨output, member, rfl⟩
  refine ⟨ops, exhausted, ⟨firstNative, Or.inr (Or.inr (Or.inr (Or.inl firstGood)))⟩,
    ?_, ?_, residual⟩
  · intro output member
    have recorded := originalMember output member
    have native : Section15NativeCComponent output.1.1 := by
      rcases List.mem_cons.mp recorded with first | member
      · exact first ▸ firstNative
      · exact ⟨(later output.1.1 member).1, kinds.1 output.1.1 member,
          pairs.1 output.1.1 member, (later output.1.1 member).2.2.2.2.2.2⟩
    have empty : output.1.1.incidence.emptyEndEdges = ∅ := by
      rcases List.mem_cons.mp recorded with first | member
      · exact first ▸ data.toyCutOutput_emptyEndEdges wf {a, b} true noEmpty
      · exact (later output.1.1 member).2.2.2.2.2.1
    refine ⟨native, ?_⟩
    rintro ⟨_, four | ⟨edge, _, form⟩⟩
    · exact noFour output.1.1 recorded four
    · have impossible := (output.1.1.incidence.mem_emptyEndEdges edge).mpr form
      rw [empty] at impossible
      exact Finset.notMem_empty edge impossible
  · intro output member
    have mapped : output.1.1 ∈ (data.section15PrimitiveRemainderReplay wf allC a b ops).outputs := by
      have forget := congrArg List.tail (data.section15PrimitiveNativeOutputs_forget wf allC a b ops d)
      simp only [List.tail_cons, ← List.map_tail] at forget
      rw [← forget]
      exact List.mem_map.mpr ⟨output, member, rfl⟩
    exact ⟨(later _ mapped).2.1, (later _ mapped).2.2.1,
      (later _ mapped).2.2.2.1, (later _ mapped).2.2.2.2.1⟩

/-- The unchanged actual primitive cut tree and qualified native inventory
satisfy the literal weighted gain with Good at least one and Bad zero.
Only the two original endpoint conditions replace ambient fullness. -/
theorem section15NonfullPrimitive_exists_qualified_native_gain (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (noTwo : data.incidence.NoTwoOvSegments)
    (connected : Subsingleton data.incidence.MoleculeComponent)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    {a b : data.incidence.Atom}
    (primitive : data.incidence.Section15PrimitivePair data.layers a b)
    (strong : data.Section15StrongDegeneratePair wf d epsilon support a b)
    (originalBottom : data.incidence.NoCBottomFixedEndIn Finset.univ
      (data.incidence.descendantsIn (Finset.univ \ {a, b}) a))
    (originalTop : data.incidence.NoCTopFixedEndIn Finset.univ
      ((Finset.univ \ {a, b}) \ data.incidence.descendantsIn (Finset.univ \ {a, b}) a)) :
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
    data.section15NonfullPrimitive_exists_native_outputs wf allC noTwo connected d epsilon
      support primitive strong originalBottom originalTop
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
  have good44 := data.section15NonfullStrongPair_first_goodFortyFour wf allC d epsilon support strong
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
