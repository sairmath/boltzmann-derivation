module

public import Boltzmann.Molecule.Cutting.Section15TransUpNativeCounts
public import Boltzmann.Molecule.Cutting.Section15FinalCaseArithmetic
public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventory

/-!
# Constructed TRANSUP native counts and original weighted gain

Source: Proposition 15.1's TRANS branch, Proposition 15.6 and Lemma 12.6.
The actual central run is constructed by the proved progress theorem;
normalizing the transversal supplies lower-component attachment. Native
connectedness and a real base atom derive no-empty edges and whole bond
connectedness. No output, cut trace, final classification or final count
is an input. The weighted bound uses the original T and upsilon constants.

Scope remains the full original working molecule with explicit NoTwo and
one ordered nonprimitive combined cell. This is a qualified TRANS branch,
not unrestricted Proposition 15.1, a finite-cell budget, or a claim that
every source molecule admits the required physical history realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

theorem section15TransUp_exists_repaired_native_counts (source : MoleculeData)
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
      section15QualifiedNativeBadCount inventory = 1 := by
  let normalized := source.incidence.section15NormalizeTransversalBelow w
  obtain ⟨steps, fin, run, exhausted, _⟩ := source.incidence.section15TransUp_exists_complete_prefix
    wf.linePathWellFormed wf.parentAcyclic allC wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts orientation normalized full
  have noEmpty := source.incidence.section15_native_connected_no_empty wf.linePathWellFormed
    wf.atomsHaveTwoBottomPorts native nonempty.choose
  have wholeConnected := source.section15OptionOne_native_bond_preconnected wf allC native
  exact source.section15TransUp_repaired_native_counts wf allC full noTwo noEmpty orientation
    wholeConnected profile notPrimitive d epsilon support contained ordered normalized
    (source.incidence.section15AttachedMinus_has_bond w) nonempty connected run exhausted

/-- Equation (15.1)'s original weighted margin on the same genuine native
inventory, under the actual TRANS threshold and original integer rank. -/
theorem section15TransUp_native_gain (source : MoleculeData)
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
          (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) := by
  obtain ⟨inventory, tree, readers, noEmpty, classification, good, bad⟩ :=
    source.section15TransUp_exists_repaired_native_counts wf allC full noTwo native orientation
      profile notPrimitive d epsilon support contained ordered w nonempty connected
  have goodReal : ((source.incidence.section15XMinusZero orientation A).card : ℝ) / 2 -
      source.incidence.recollisionNumber orientation A - 1 ≤
        (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) := by
    have casted := (Rat.cast_le (K := ℝ)).mpr good
    push_cast at casted
    exact casted
  refine ⟨inventory, tree, readers, noEmpty, classification, bad, ?_⟩
  rw [bad, Nat.cast_one, mul_one]
  exact (section15Final_trans d dimension K _ _ Klarge large rank).trans
    (sub_le_sub_right (mul_le_mul_of_nonneg_left goodReal
      (by positivity [initialLinkUpsilon_pos d])) _)

end
end Boltzmann.Molecule.MoleculeData
