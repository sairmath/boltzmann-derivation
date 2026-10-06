module

public import Boltzmann.Molecule.Cutting.Section15TransUpNativeTree
public import Boltzmann.Molecule.Cutting.Section15RepairedANativeInventory
public import Boltzmann.Molecule.Cutting.Section15RepairedAGoodCount

/-!
# Qualified native inventory of the repaired actual TRANSUP tree

Source: Definitions 8.16 and 9.4, Proposition 15.6, and Lemma 12.6.
The central original trace and terminal continuation are both constructed.
Native qualification follows from inherited structural invariants and
actual elementary shapes; component-empty retained leaves are not erased.
Independent native Bad is precisely the original central Four multiplicity.
This module does not assume native qualification or a final count.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15TransUp_exists_repaired_native_inventory (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule) (full : source.incidence.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments) (noEmpty : source.incidence.emptyEndEdges = ∅)
    (orientation : source.incidence.BondOrientationWellFormed)
    (wholeConnected : (source.incidence.bondSimpleGraph Finset.univ).Preconnected)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {A : Finset source.incidence.Atom} (w : source.incidence.Section15TransversalWitness A)
    (attached : ∀ a : source.incidence.AtomIn w.minus, ∃ b : source.incidence.AtomIn w.minus,
      ∃ c ∈ A, source.incidence.SameBondComponentWithin w.minus a b ∧ source.incidence.Parent c b.1)
    (nonempty : A.Nonempty)
    {fin : source.incidence.toyReverse.Section15TransState}
    {steps : List (source.incidence.toyReverse.Section15TransState × Finset source.incidence.Atom)}
    (run : source.incidence.Section15TransUpPrefixRun orientation A
      source.incidence.toyReverse.section15InitialTransState steps fin)
    (exhausted : A ∩ fin.remaining = ∅) :
    ∃ (blocks : List (List (ToyCutReadOutput source.incidence d)))
      (inventory : Section15QualifiedNativeInventory source d)
      (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩),
      source.incidence.Section15RepairedABlocks d epsilon support []
        (source.incidence.toyReverse.section15TransOriginalRecords steps) blocks ∧
      tree.leaves = blocks.flatten ++
        (source.section15TransUp_native_terminalTree wf allC d w run).leaves ∧
      inventory.outputs.map Sigma.fst = tree.leaves ∧
      section15QualifiedNativeBadCount inventory =
        ((source.incidence.toyReverse.section15TransOriginalRecords steps).filter fun entry =>
          decide (source.incidence.PieceIsFour entry.1 entry.2)).length ∧
      (∀ leaf ∈ tree.leaves,
        (leaf.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
          ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
          ¬ leaf.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∨
        IsEmpty leaf.1.incidence.MoleculeComponent) := by
  obtain ⟨blocks, tree, repaired, leaves, laterShapes⟩ :=
    source.section15TransUp_exists_repaired_native_tree wf allC full noTwo orientation
      wholeConnected profile notPrimitive d epsilon support contained ordered w attached nonempty run exhausted
  have original := source.section15TransUp_native_originalExtraction_spec wf allC full noTwo orientation w run
  have elementary := repaired.elementary (fun entry member => (original.1 entry member).1)
  have excluded := repaired.no_exceptional (fun entry member => (original.1 entry member).2)
  have invariant := tree.leaves_invariants wf allC noTwo noEmpty
  have shapes : ∀ leaf ∈ tree.leaves,
      (leaf.1.incidence.PieceIsElementary Finset.univ Finset.univ ∧
        ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
        ¬ leaf.1.incidence.PieceIsFortyFour Finset.univ Finset.univ) ∨
      IsEmpty leaf.1.incidence.MoleculeComponent := by
    intro leaf member
    rw [leaves] at member
    rcases List.mem_append.mp member with early | later
    · exact Or.inl ⟨elementary leaf early, excluded leaf early⟩
    · rcases laterShapes leaf later with shaped | empty
      · exact Or.inl ⟨shaped.1, shaped.2.2⟩
      · exact Or.inr empty
  let outputs := section15NativeDecorate tree.leaves
    (tree.leaves_origins (Section15NativeReadOrigin.initial source d))
  have forget : outputs.map Sigma.fst = tree.leaves := section15NativeDecorate_forget _ _
  have actual (output : Section15NativeOutput source d) (member : output ∈ outputs) :
      output.1 ∈ tree.leaves := forget ▸ List.mem_map.mpr ⟨output, member, rfl⟩
  have qualification : ∀ output ∈ outputs,
      Section15NativeCComponent output.1.1 ∨ IsEmpty output.1.1.incidence.MoleculeComponent := by
    intro output member
    have facts := invariant output.1 (actual output member)
    rcases shapes output.1 (actual output member) with shaped | empty
    · exact Or.inl ⟨facts.1, facts.2.1, facts.2.2.1,
        output.1.1.toy_wholeElementary_moleculeComponent_card facts.1 facts.2.1 facts.2.2.2 shaped.1⟩
    · exact Or.inr empty
  let inventory : Section15QualifiedNativeInventory source d := ⟨outputs, qualification⟩
  have inventoryNoEmpty : ∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅ :=
    fun output member => (invariant output.1 (actual output member)).2.2.2
  have laterNoFour : ∀ leaf ∈ (source.section15TransUp_native_terminalTree wf allC d w run).leaves,
      ¬ leaf.1.incidence.PieceIsFour Finset.univ Finset.univ := by
    intro leaf member
    rcases laterShapes leaf member with shaped | empty
    · exact shaped.2.1
    · have leafMember : leaf ∈ tree.leaves := by
        rw [leaves]
        exact List.mem_append_right _ member
      rintro ⟨atom, _, _⟩
      exact empty.false (leaf.1.incidence.moleculeComponentOfAtom
        (invariant leaf leafMember).1.atomsHaveTwoBottomPorts atom)
  have laterZero : section15RepairedFourCount
      (source.section15TransUp_native_terminalTree wf allC d w run).leaves = 0 := by
    unfold section15RepairedFourCount
    have empty : ((source.section15TransUp_native_terminalTree wf allC d w run).leaves.filter
        fun leaf => decide (leaf.1.incidence.PieceIsFour Finset.univ Finset.univ)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro leaf member
      obtain ⟨member, shape⟩ := List.mem_filter.mp member
      exact laterNoFour leaf member (of_decide_eq_true shape)
    rw [empty]
    rfl
  refine ⟨blocks, inventory, tree, repaired, leaves, forget, ?_, shapes⟩
  rw [section15GrowthNativeBadCount_eq_four inventory inventoryNoEmpty,
    section15GrowthNativeShapeCount_eq_filter inventory _ ?_]
  · have dataIdentity := congrArg (List.map Sigma.fst) forget
    simp only [List.map_map, Function.comp_def] at dataIdentity
    change ((outputs.map (fun output => output.1.1)).filter _).length = _
    rw [dataIdentity, List.filter_map, List.length_map]
    change section15RepairedFourCount tree.leaves = _
    rw [leaves, section15RepairedFourCount_append, laterZero, Nat.add_zero]
    exact repaired.four_count
  · intro output member four
    rcases qualification output member with native | empty
    · exact native
    · obtain ⟨atom, _, _⟩ := four
      exact (empty.false (output.1.1.incidence.moleculeComponentOfAtom
        (invariant output.1 (actual output member)).1.atomsHaveTwoBottomPorts atom)).elim

end
end Boltzmann.Molecule.MoleculeData
