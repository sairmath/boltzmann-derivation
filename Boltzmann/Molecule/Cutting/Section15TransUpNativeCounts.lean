module

public import Boltzmann.Molecule.Cutting.Section15TransUpNativeInventory
public import Boltzmann.Molecule.Cutting.Section15GrowthOriginalTraceCounts

/-!
# Proposition 15.6's central lower bound becomes actual native Good

Source: Proposition 15.6 and Lemma 12.6. Each original central A-record
contributes a distinct native Good component in the complete repaired
tree, with its actual chronological reader prefix. The unmodified
terminal sweeps need only be Good or Normal. The printed rational lower
bound and exact Bad count use the SAME complete qualified inventory.
No atom-shape predicate is renamed Good.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15TransUp_repaired_native_counts (source : MoleculeData)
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
    (nonempty : A.Nonempty) (connected : (source.incidence.bondSimpleGraph A).Preconnected)
    {fin : source.incidence.toyReverse.Section15TransState}
    {steps : List (source.incidence.toyReverse.Section15TransState × Finset source.incidence.Atom)}
    (run : source.incidence.Section15TransUpPrefixRun orientation A
      source.incidence.toyReverse.section15InitialTransState steps fin)
    (exhausted : A ∩ fin.remaining = ∅) :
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
      ((source.incidence.section15XMinusZero orientation A).card : ℚ) / 2 -
        source.incidence.recollisionNumber orientation A - 1 ≤
          (section15QualifiedNativeGoodCount epsilon support inventory : ℚ) ∧
      section15QualifiedNativeBadCount inventory = 1 := by
  obtain ⟨blocks, inventory, tree, repaired, leaves, readers, bad, shapes⟩ :=
    source.section15TransUp_exists_repaired_native_inventory wf allC full noTwo noEmpty orientation
      wholeConnected profile notPrimitive d epsilon support contained ordered w attached nonempty run exhausted
  let extraction := source.section15TransUp_native_originalExtraction wf allC run
  have summary := source.section15TransUp_initial_actual_summary wf allC orientation full noTwo
    w nonempty connected run exhausted
  have originalGood := repaired.native_good_count_lower inventory
    (source.section15TransUp_native_terminalTree wf allC d w run).leaves
    (by simpa only [List.nil_append] using readers.trans leaves)
  have actualGood : section15ActualOutputCount
      (fun M => M.PieceIsThirtyThreeA Finset.univ Finset.univ)
        (source.incidence.section15TransUp_actual_replay allC run source wf source.incidence.toyCutInitialStateMap).outputs ≤
      section15QualifiedNativeGoodCount epsilon support inventory := by
    rw [← extraction.a_count]
    exact originalGood
  have goodRational : (section15ActualOutputCount
      (fun M => M.PieceIsThirtyThreeA Finset.univ Finset.univ)
        (source.incidence.section15TransUp_actual_replay allC run source wf source.incidence.toyCutInitialStateMap).outputs : ℚ) ≤
      (section15QualifiedNativeGoodCount epsilon support inventory : ℚ) := by
    exact_mod_cast actualGood
  have invariant := tree.leaves_invariants wf allC noTwo noEmpty
  refine ⟨inventory, tree, readers, ?_, ?_, summary.2.2.trans goodRational,
    bad.trans (extraction.four_count.trans summary.2.1)⟩
  · intro output member
    have actual : output.1 ∈ tree.leaves := readers ▸ List.mem_map.mpr ⟨output, member, rfl⟩
    exact (invariant output.1 actual).2.2.2
  · intro entry
    have member : (inventory.outputs.get entry.1).1 ∈ tree.leaves := by
      rw [← readers]
      exact List.mem_map.mpr ⟨inventory.outputs.get entry.1, List.get_mem _ _, rfl⟩
    rcases shapes _ member with shaped | empty
    · have native := inventory.component_native entry
      by_cases four : (inventory.outputs.get entry.1).1.1.incidence.PieceIsFour Finset.univ Finset.univ
      · exact Or.inr (Or.inr ⟨native, Or.inl four⟩)
      · rcases Section15NativeOutput.good_or_normal_of_elementary_without_exceptional
          epsilon support (inventory.outputs.take entry.1.val) (inventory.outputs.get entry.1)
          native shaped.1 four shaped.2.1 shaped.2.2 with good | normal
        · exact Or.inl good
        · exact Or.inr (Or.inl normal)
    · exact (empty.false entry.2).elim

end
end Boltzmann.Molecule.MoleculeData
