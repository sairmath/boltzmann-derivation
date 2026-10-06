module

public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveUpInventory
public import Boltzmann.Molecule.Cutting.Section15MaintrSelectiveConnections
public import Boltzmann.Molecule.Cutting.Section15FinalCaseArithmetic

/-!
# Genuine selective MAINTRUP Good/Bad bounds and original weighted gain

Source: Proposition 15.10(2), equations (15.8)--(15.9), and the final
Option 2 comparison on page 186. The original connection estimate is
transported through distinct actual good-component positions, not through
an A-shape count or two separately overlapping A/B inequalities. The SAME
constructed inventory obeys the original Bad budget and classification.
Normalization derives terminal attachment from the supplied transversal.
The exact constants ten, ten-to-the-fifth, T, D and u are unchanged.
These are full-qualified physical-support results, not unrestricted
Proposition 15.1 or an exact-root equation (3.20) application.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

variable (source : MoleculeData) (wf : source.WellFormed) (allC : source.IsCMolecule)
  (full : source.incidence.IsFull) (noTwo : source.incidence.NoTwoOvSegments)
  (orientation : source.incidence.BondOrientationWellFormed)
  (native : Subsingleton source.incidence.MoleculeComponent)
  (profile : source.incidence.Section15CombinedProfile orientation)
  (notPrimitive : ¬ source.Section15StrongProfileHasPrimitive wf orientation profile.1)
  (d : ℕ) (epsilon : ℝ)
  (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence))
  (contained : support ⊆ source.incidence.section15CombinedCell orientation d epsilon profile)
  (ordered : ∀ z ∈ support, ∀ a b, source.incidence.Parent a b → z.2 b ≤ z.2 a)
  {A : Finset source.incidence.Atom} (w : source.incidence.Section15TransversalWitness A)
  (nonempty : A.Nonempty) (connected : (source.incidence.bondSimpleGraph A).Preconnected)
  (upper : (source.incidence.section15XPlus orientation A).Nonempty)

include wf allC full noTwo native notPrimitive contained ordered w nonempty connected upper

/-- Printed connection lower bound for genuine Good and rank/marks/seeds
upper bound for independent Bad, on one actual repaired native inventory. -/
theorem section15CombinedCell_selective_up_counts
    (attached : ∀ a : source.incidence.AtomIn w.plus, ∃ b : source.incidence.AtomIn w.plus,
      ∃ c ∈ A, source.incidence.SameBondComponentWithin w.plus a b ∧ source.incidence.Parent b.1 c) :
    let marks := source.incidence.section15WeakMarks orientation
      (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A))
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
      (((source.incidence.section15UpperConnections orientation A).card : ℚ) -
        10 ^ 5 * (source.incidence.recollisionNumber orientation A + (marks.card : ℚ) +
          (source.incidence.section15XPlusZero orientation A).card)) / 10 ≤
        (section15QualifiedNativeGoodCount epsilon support inventory : ℚ) ∧
      (section15QualifiedNativeBadCount inventory : ℤ) ≤
        (source.incidence.section15XPlusZero orientation A).card + marks.card +
          source.incidence.recollisionNumber orientation A := by
  dsimp only
  let marks := source.incidence.section15WeakMarks orientation
    (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A))
  obtain ⟨inventory, tree, forget, goodCount, badCount, noEmpty, classified⟩ :=
    source.section15CombinedCell_selective_up_inventory wf allC full noTwo orientation native profile
      notPrimitive d epsilon support contained ordered w nonempty connected upper attached
  have original := source.section15MaintrSelectiveUp_pair_event_lower_bound wf allC orientation
    w full noTwo connected upper marks nonempty
  refine ⟨inventory, tree, forget, noEmpty, classified, original.trans ?_, badCount⟩
  exact_mod_cast goodCount

/-- The normalized original transversal gives the actual Option 2 score
on this same support, using the source's exact small-branch thresholds. -/
theorem section15CombinedCell_selective_up_native_gain
    (dimension : 2 ≤ d) (K : ℝ) (Klarge : 1 ≤ K)
    (connections : (section15FinalD d : ℝ) * K ≤
      (source.incidence.section15UpperConnections orientation A).card)
    (seedsSmall : ((source.incidence.section15XPlusZero orientation A).card : ℝ) ≤
      (section15FinalT d : ℝ) * K)
    (marksSmall : ((source.incidence.section15WeakMarks orientation
      (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation
        (Finset.subset_univ A))).card : ℝ) ≤ (section15FinalT d : ℝ) * K)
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
      initialLinkUpsilon d / 2 ≤
        initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) -
          (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) := by
  let marks := source.incidence.section15WeakMarks orientation
    (profile.2 ∘ source.incidence.section15WeakTestInclusion orientation (Finset.subset_univ A))
  obtain ⟨inventory, tree, forget, noEmpty, classified, goodCount, badCount⟩ :=
    source.section15CombinedCell_selective_up_counts wf allC full noTwo orientation native profile
      notPrimitive d epsilon support contained ordered (source.incidence.section15NormalizeTransversal w)
      nonempty connected upper (source.incidence.section15AttachedPlus_has_bond w)
  have goodReal : (((source.incidence.section15UpperConnections orientation A).card : ℝ) -
      10 ^ 5 * ((source.incidence.recollisionNumber orientation A : ℝ) + (marks.card : ℝ) +
        (source.incidence.section15XPlusZero orientation A).card)) / 10 ≤
      (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) := by
    have casted := (Rat.cast_le (K := ℝ)).mpr goodCount
    push_cast at casted
    exact casted
  have badReal : (section15QualifiedNativeBadCount inventory : ℝ) ≤
      (source.incidence.section15XPlusZero orientation A).card + (marks.card : ℝ) +
        source.incidence.recollisionNumber orientation A := by
    exact_mod_cast badCount
  have margin := section15Final_optionTwo_components d dimension K
    (source.incidence.section15UpperConnections orientation A).card
    (source.incidence.section15XPlusZero orientation A).card marks.card
    (source.incidence.recollisionNumber orientation A) Klarge connections seedsSmall marksSmall rank
  have goodScaled := mul_le_mul_of_nonneg_left goodReal
    (show 0 ≤ initialLinkUpsilon d / 2 by positivity [initialLinkUpsilon_pos d])
  have badScaled := mul_le_mul_of_nonneg_left badReal (Nat.cast_nonneg (α := ℝ) d)
  refine ⟨inventory, tree, forget, noEmpty, classified, ?_⟩
  nlinarith

end
end Boltzmann.Molecule.MoleculeData
