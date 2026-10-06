module

public import Boltzmann.Molecule.Cutting.Section15RepairedATraceShapes
public import Boltzmann.Molecule.Cutting.Section15GrowthNativePositions

/-!
# Complete native inventory of the recursively constructed A-repair tree

Source: Proposition 15.1 and Definition 9.4. The construction begins at
the original molecule and identity reader, with no earlier-time hypothesis.
Original elementary cut records imply positive degrees. The recursive
tree repairs every A-entry and retains its final fixed leaf. Native
qualification is proved from actual elementary leaves and inherited
no-empty edges; the final component carrier is truly empty. Independent
native Bad equals the ORIGINAL Four-record multiplicity, unchanged by
all A repairs. The algorithm producing the original records and their
source numerical bounds is deliberately not postulated here as closed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15CombinedCell_exists_repaired_native_inventory (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule) (full : source.incidence.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (noEmpty : source.incidence.emptyEndEdges = ∅)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {records : List (Finset source.incidence.Atom × Finset source.incidence.Atom)}
    (trace : source.incidence.Section15OptionOneOriginalTrace Finset.univ records ∅)
    (shapes : ∀ entry ∈ records, source.incidence.PieceIsElementary entry.1 entry.2) :
    ∃ (blocks : List (List (ToyCutReadOutput source.incidence d)))
      (terminal : ToyCutReadOutput source.incidence d)
      (inventory : Section15QualifiedNativeInventory source d)
      (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩),
      source.incidence.Section15RepairedABlocks d epsilon support [] records blocks ∧
      tree.leaves = blocks.flatten ++ [terminal] ∧
      inventory.outputs.map Sigma.fst = tree.leaves ∧
      IsEmpty terminal.1.incidence.MoleculeComponent ∧
      (∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅) ∧
      section15QualifiedNativeBadCount inventory =
        (records.filter fun entry => decide (source.incidence.PieceIsFour entry.1 entry.2)).length := by
  have positive := fun entry member q contains =>
    section15_elementary_degree_positive (shapes entry member) contains (q := q)
  obtain ⟨final, finalWF, finalMap, finalReader, blocks, repaired, _, tree, leaves, _⟩ :=
    source.section15CombinedCell_repair_original_trace wf allC full orientation profile notPrimitive
      d epsilon support contained ordered trace positive
      (source.incidence.section15_native_prior_time_cover_initial d) wf
      source.incidence.toyCutInitialStateMap (source.section15MaintrWeakInitialReader d)
  let terminal : ToyCutReadOutput source.incidence d := ⟨final, finalReader.read⟩
  have terminalMember : terminal ∈ tree.leaves := by
    rw [leaves]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have invariant := tree.leaves_invariants wf allC noTwo noEmpty
  have terminalFacts := invariant terminal terminalMember
  have zero : final.incidence.atomCount = 0 := by
    have count := source.incidence.toyCutMainResult_atomCount ∅
      ⟨[], final, by simp, finalWF, finalMap⟩
    simpa only [Finset.card_empty] using count
  have terminalEmpty : IsEmpty terminal.1.incidence.MoleculeComponent :=
    final.toy_emptyRemainder_moleculeComponent_isEmpty finalWF zero terminalFacts.2.2.2
  have emittedShapes := repaired.elementary shapes
  let nativeOutputs := section15NativeDecorate tree.leaves
    (tree.leaves_origins (Section15NativeReadOrigin.initial source d))
  have forget : nativeOutputs.map Sigma.fst = tree.leaves := section15NativeDecorate_forget _ _
  have nativeInvariants : ∀ output ∈ nativeOutputs, output.1.1.WellFormed ∧ output.1.1.IsCMolecule ∧
      output.1.1.incidence.NoTwoOvSegments ∧ output.1.1.incidence.emptyEndEdges = ∅ := by
    intro output member
    have actual : output.1 ∈ tree.leaves := forget ▸ List.mem_map.mpr ⟨output, member, rfl⟩
    exact invariant output.1 actual
  have qualification : ∀ output ∈ nativeOutputs,
      Section15NativeCComponent output.1.1 ∨ IsEmpty output.1.1.incidence.MoleculeComponent := by
    intro output member
    have actual : output.1 ∈ tree.leaves := forget ▸ List.mem_map.mpr ⟨output, member, rfl⟩
    rw [leaves] at actual
    rcases List.mem_append.mp actual with emitted | last
    · have facts := nativeInvariants output member
      exact Or.inl ⟨facts.1, facts.2.1, facts.2.2.1,
        output.1.1.toy_wholeElementary_moleculeComponent_card facts.1 facts.2.1 facts.2.2.2
          (emittedShapes output.1 emitted)⟩
    · have same := List.mem_singleton.mp last
      exact Or.inr (same ▸ terminalEmpty)
  let inventory : Section15QualifiedNativeInventory source d := ⟨nativeOutputs, qualification⟩
  have inventoryNoEmpty : ∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅ :=
    fun output member => (nativeInvariants output member).2.2.2
  refine ⟨blocks, terminal, inventory, tree, repaired, leaves, forget,
    terminalEmpty, inventoryNoEmpty, ?_⟩
  rw [section15GrowthNativeBadCount_eq_four inventory inventoryNoEmpty,
    section15GrowthNativeShapeCount_eq_filter inventory _ ?_]
  · have dataIdentity := congrArg (List.map Sigma.fst) forget
    rw [List.map_map, leaves, List.map_append, List.map_singleton] at dataIdentity
    simp only [Function.comp_def] at dataIdentity
    change ((nativeOutputs.map (fun output => output.1.1)).filter _).length = _
    rw [dataIdentity, List.filter_append, List.length_append]
    have terminalNoFour : ¬ terminal.1.incidence.PieceIsFour Finset.univ Finset.univ := by
      rintro ⟨atom, _, _⟩
      exact terminalEmpty.false
        (terminal.1.incidence.moleculeComponentOfAtom terminalFacts.1.atomsHaveTwoBottomPorts atom)
    change ¬ final.incidence.PieceIsFour Finset.univ Finset.univ at terminalNoFour
    simp only [List.filter_cons, terminalNoFour, decide_false, Bool.false_eq_true, ite_false,
      List.filter_nil, List.length_nil, Nat.add_zero, List.filter_map, List.length_map]
    exact repaired.four_count
  · intro output member four
    rcases qualification output member with native | empty
    · exact native
    · obtain ⟨atom, _, _⟩ := four
      exact (empty.false
        (output.1.1.incidence.moleculeComponentOfAtom (nativeInvariants output member).1.atomsHaveTwoBottomPorts atom)).elim

end
end Boltzmann.Molecule.MoleculeData
