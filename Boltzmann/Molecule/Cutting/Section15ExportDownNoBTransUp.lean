module

public import Boltzmann.Molecule.Cutting.Section15ExportDownNoBBasic
public import Boltzmann.Molecule.Cutting.Section15TransUpNativeSource

/-!
# Section 15 DOWN exports: the TRANSUP branch has no `{33B}` leaf

Locked arXiv:2408.07818v3: Proposition 15.1's TRANS branch, Proposition 15.6
and Lemma 12.6, as in the original modules; the gain (15.1) (printed p. 177).

The TRANSUP native gain `section15TransUp_native_gain` returns one native
inventory and one native cut tree. Its proof reads, through
`section15TransUp_exists_repaired_native_inventory`, that every leaf of that
tree is elementary with no `{33B}` and no `{44}` shape, or has no molecule
component; the conclusion drops this. The twins below keep it:

* `section15TransUp_repaired_native_counts_noB`,
  `section15TransUp_exists_repaired_native_counts_noB` and
  `section15TransUp_native_gain_noB`: the three layers of the original chain,
  with the same binders, the same proofs and the same conclusions, plus the
  last conjunct `∀ leaf ∈ tree.leaves, ¬ leaf.1.incidence.PieceIsThirtyThreeB
  Finset.univ Finset.univ` on the same tree. A leaf without molecule
  components is not `{33B}` by `section15ExportNoB_of_isEmpty`.

Nonclaims: the `{33B}` separation, the other Section 15 branches and their
dispatch are not treated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- Twin of `section15TransUp_repaired_native_counts` with no `{33B}` leaf. -/
theorem section15TransUp_repaired_native_counts_noB (source : MoleculeData)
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
      section15QualifiedNativeBadCount inventory = 1 ∧
      ∀ leaf ∈ tree.leaves, ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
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
  have noB : ∀ leaf ∈ tree.leaves,
      ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := fun leaf member =>
    (shapes leaf member).elim (fun shaped => shaped.2.1)
      (fun empty => section15ExportNoB_of_isEmpty empty)
  refine ⟨inventory, tree, readers, ?_, ?_, summary.2.2.trans goodRational,
    bad.trans (extraction.four_count.trans summary.2.1), noB⟩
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

/-- Twin of `section15TransUp_exists_repaired_native_counts` with no `{33B}`
leaf. -/
theorem section15TransUp_exists_repaired_native_counts_noB (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule) (full : source.incidence.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (native : Subsingleton source.incidence.MoleculeComponent)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {A : Finset source.incidence.Atom} (w : source.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (source.incidence.bondSimpleGraph A).Preconnected) :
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
      section15QualifiedNativeBadCount inventory = 1 ∧
      ∀ leaf ∈ tree.leaves, ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
  let normalized := source.incidence.section15NormalizeTransversalBelow w
  obtain ⟨steps, fin, run, exhausted, _⟩ := source.incidence.section15TransUp_exists_complete_prefix
    wf.linePathWellFormed wf.parentAcyclic allC wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts orientation normalized full
  have noEmpty := source.incidence.section15_native_connected_no_empty wf.linePathWellFormed
    wf.atomsHaveTwoBottomPorts native nonempty.choose
  have wholeConnected := source.section15OptionOne_native_bond_preconnected wf allC native
  exact source.section15TransUp_repaired_native_counts_noB wf allC full noTwo noEmpty orientation
    wholeConnected profile notPrimitive d epsilon support contained ordered normalized
    (source.incidence.section15AttachedMinus_has_bond w) nonempty connected run exhausted

/-- **Twin of `section15TransUp_native_gain` with no `{33B}` leaf**: the same
binders and conclusion, and no leaf of the same native cut tree is a `{33B}`
molecule. -/
theorem section15TransUp_native_gain_noB (source : MoleculeData)
    (wf : source.WellFormed) (allC : source.IsCMolecule) (full : source.incidence.IsFull)
    (noTwo : source.incidence.NoTwoOvSegments)
    (native : Subsingleton source.incidence.MoleculeComponent)
    (orientation : source.incidence.BondOrientationWellFormed)
    (profile : source.incidence.Section15CombinedProfile orientation)
    (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive wf orientation profile.1)
    (d : ℕ) (dimension : 2 ≤ d) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
    (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
    (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
    {A : Finset source.incidence.Atom} (w : source.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (connected : (source.incidence.bondSimpleGraph A).Preconnected)
    (K : ℝ) (Klarge : 1 ≤ K)
    (large : (section15FinalT d : ℝ) * K ≤ (source.incidence.section15XMinusZero orientation A).card)
    (rank : (source.incidence.recollisionNumber orientation A : ℝ) ≤ K) :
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
      section15QualifiedNativeBadCount inventory = 1 ∧
      initialLinkUpsilon d / 2 ≤
        initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) -
          (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) ∧
      ∀ leaf ∈ tree.leaves, ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ := by
  obtain ⟨inventory, tree, readers, noEmpty, classification, good, bad, noB⟩ :=
    source.section15TransUp_exists_repaired_native_counts_noB wf allC full noTwo native orientation
      profile notPrimitive d epsilon support contained ordered w nonempty connected
  have goodReal : ((source.incidence.section15XMinusZero orientation A).card : ℝ) / 2 -
      source.incidence.recollisionNumber orientation A - 1 ≤
        (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) := by
    have casted := (Rat.cast_le (K := ℝ)).mpr good
    push_cast at casted
    exact casted
  refine ⟨inventory, tree, readers, noEmpty, classification, bad, ?_, noB⟩
  rw [bad, Nat.cast_one, mul_one]
  exact (section15Final_trans d dimension K _ _ Klarge large rank).trans
    (sub_le_sub_right (mul_le_mul_of_nonneg_left goodReal
      (by positivity [initialLinkUpsilon_pos d])) _)

end
end Boltzmann.Molecule.MoleculeData
