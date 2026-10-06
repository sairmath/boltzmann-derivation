module

public import Boltzmann.Molecule.Cutting.Section15OptionOneNativeInventory
public import Boltzmann.Molecule.Cutting.Section15OptionOneDownWeakActual
public import Boltzmann.Molecule.Cutting.Section15WeakCountMonotonicity
public import Boltzmann.Molecule.Cutting.Section15NativeCountTransport
public import Boltzmann.Molecule.Cutting.Section15FinalCaseArithmetic
public import Mathlib.Data.Fintype.Fin

/-!
# Actual native good/bad counts for both Option 1 directions

Source: Proposition 15.10(1), (15.7), and the corresponding final case of
Proposition 15.1. The counts use the complete interleaved actual cut-tree
inventory. Weak witnesses retain their exact output position, reader and
strict earlier witnesses under ordered insertion; the weak criterion is
only sufficient for complete Good. All residuals remain present. Native
qualification, no-empty ends and the bad bound are derived from source
native connectedness, full/NoTwo, and the actual normalized execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- Every complete leaf inherits genuine empty-end exclusion; this is
stronger than saying that a leaf or a residual has no atoms. -/
theorem section15OptionOneNativeOutputs_noEmpty (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    (noTwo : data.incidence.NoTwoOvSegments)
    (native : Subsingleton data.incidence.MoleculeComponent)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (nonempty : A.Nonempty) (direction : Section15SweepDirection) (d : ℕ) :
    ∀ output ∈ data.section15OptionOneNativeOutputs wf allC w direction d,
      output.1.1.incidence.emptyEndEdges = ∅ := by
  obtain ⟨a, _⟩ := nonempty
  have noEmpty := data.incidence.section15_native_connected_no_empty
    wf.linePathWellFormed wf.atomsHaveTwoBottomPorts native a
  have invariants := (data.section15OptionOneNativeTree wf allC w direction d).leaves_invariants
    wf allC noTwo noEmpty
  intro output member
  have readMember : output.1 ∈ (data.section15OptionOneNativeOutputs wf allC w direction d).map Sigma.fst :=
    List.mem_map.mpr ⟨output, member, rfl⟩
  rw [section15OptionOneNativeOutputs_forget] at readMember
  exact (invariants output.1 readMember).2.2.2

/-- Exact original molecule data, including all retained inner/final
residuals and all multiplicities, underlies the actual interleaved readers. -/
theorem section15OptionOneNativeOutputs_data_perm (data : MoleculeData)
    (wf : data.WellFormed) (allC : data.IsCMolecule)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (direction : Section15SweepDirection) (d : ℕ) :
    let result := data.section15MaintrOptionOneExecution wf allC w direction
    ((data.section15OptionOneNativeOutputs wf allC w direction d).map (fun output => output.1.1)).Perm
      (result.outputs ++ result.sweepRemainders ++ [result.remainder]) := by
  have perm := (data.section15OptionOneNativeOutputs_retained_perm wf allC w direction d).map Sigma.fst
  have fields := data.section15MaintrOptionOneReadResult_forget wf allC w direction d
  have emitted := congrArg Prod.fst fields
  have inner := congrArg (fun fields => fields.2.1) fields
  have final := congrArg (fun fields => fields.2.2) fields
  dsimp only [Section15MacroReadResult.forget, Section15MacroSweepResult.dataFields]
    at emitted inner final
  simp only [List.map_map, Function.comp_def, List.map_append, List.map_singleton] at perm
  rw [emitted, inner, final] at perm
  exact perm

private theorem native_indices_card {α : Type*} (outputs : List α) (P : α → Prop) :
    (Finset.univ.filter fun i : Fin outputs.length => P (outputs.get i)).card =
      (outputs.filter fun output => decide (P output)).length := by
  induction outputs with
  | nil => simp
  | cons output rest ih =>
    erw [Fin.card_filter_univ_succ (fun i : Fin (rest.length + 1) => P ((output :: rest).get i))]
    simp only [List.get_cons_zero, List.get_cons_succ', ih]
    by_cases holds : P output <;> simp [holds]

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (native : Subsingleton data.incidence.MoleculeComponent)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
  (nonempty : A.Nonempty) (connected : (data.incidence.bondSimpleGraph A).Preconnected)
  (direction : Section15SweepDirection) (d : ℕ)

/-- The original weak Y₁ bound is a lower bound for COMPLETE native Good
on the actual full cut tree, also on any restriction of the same cell. -/
theorem section15OptionOneQualifiedNative_good_lower
    (epsilon : ℝ) (profile : data.incidence.Section15WeakTest orientation A → Bool)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (restriction : support ⊆ data.incidence.section15WeakCell orientation d epsilon profile) :
    let inventory := data.section15OptionOneQualifiedNativeInventory wf allC full noTwo native orientation
      w nonempty connected direction d
    (((data.incidence.section15WeakMarks orientation profile).card : ℝ) / 10 -
      data.incidence.recollisionNumber orientation A - 1) ≤
      (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) := by
  let normalized := match direction with
      | .up => data.incidence.section15NormalizeTransversal w
      | .down => data.incidence.section15NormalizeTransversalBelow w
  let inventory := data.section15OptionOneQualifiedNativeInventory wf allC full noTwo native orientation
    w nonempty connected direction d
  have gain : (((data.incidence.section15WeakMarks orientation profile).card : ℝ) / 10 -
      data.incidence.recollisionNumber orientation A - 1) ≤
      ((data.incidence.section15NativeWeakGoodIndices d epsilon
        (data.incidence.section15WeakCell orientation d epsilon profile)
        (data.section15MaintrOptionOneReadOutputs wf allC normalized direction d)).card : ℝ) := by
    cases direction with
    | up =>
      exact data.section15MaintrOptionOne_native_weak_up_gain wf allC _ full noTwo orientation
        connected nonempty d epsilon profile
    | down =>
      exact data.section15MaintrOptionOne_native_weak_down_gain wf allC full noTwo orientation A _
        connected nonempty d epsilon profile
  have ordered := data.section15OptionOneNativeOutputs_emitted_sublist wf allC normalized direction d
  have inserted := section15_native_weak_good_card_mono epsilon restriction ordered
  have complete := section15QualifiedNativeGoodCount_ge_weak epsilon support inventory
  exact gain.trans (Nat.cast_le.mpr (inserted.trans complete))

/-- No hidden native empty-end component is omitted: source connectedness
excludes them, and the original exactly-one-Four count bounds native Bad. -/
theorem section15OptionOneQualifiedNative_bad_le_one :
    section15QualifiedNativeBadCount
      (data.section15OptionOneQualifiedNativeInventory wf allC full noTwo native orientation
        w nonempty connected direction d) ≤ 1 := by
  let normalized := match direction with
      | .up => data.incidence.section15NormalizeTransversal w
      | .down => data.incidence.section15NormalizeTransversalBelow w
  let inventory := data.section15OptionOneQualifiedNativeInventory wf allC full noTwo native orientation
    w nonempty connected direction d
  have noEmpty := data.section15OptionOneNativeOutputs_noEmpty wf allC noTwo native normalized nonempty direction d
  have bound := section15QualifiedNativeBadCount_le_four inventory noEmpty
  have perm := data.section15OptionOneNativeOutputs_data_perm wf allC normalized direction d
  have four := data.section15MaintrOptionOne_retained_counts_of_noTwo wf allC orientation full noTwo
    (data.section15OptionOne_native_bond_preconnected wf allC native) w nonempty connected direction
  have same := (perm.filter (fun output => decide
    (output.incidence.PieceIsFour Finset.univ Finset.univ))).length_eq
  have count : (Finset.univ.filter fun i : Fin inventory.outputs.length =>
      (inventory.outputs.get i).1.1.incidence.PieceIsFour Finset.univ Finset.univ).card = 1 := by
    rw [native_indices_card inventory.outputs
      (fun output => output.1.1.incidence.PieceIsFour Finset.univ Finset.univ)]
    have mapped : (inventory.outputs.filter fun output => decide
        (output.1.1.incidence.PieceIsFour Finset.univ Finset.univ)).length =
        ((inventory.outputs.map (fun output => output.1.1)).filter fun output => decide
          (output.incidence.PieceIsFour Finset.univ Finset.univ)).length := by
      rw [List.filter_map, List.length_map]
      rfl
    exact mapped.trans (same.trans four.2.2)
  exact bound.trans count.le

/-- At the printed Option 1 scale, the SAME actual native counts satisfy
equation (15.1). This remains the full/native-connected/NoTwo branch. -/
theorem section15OptionOneQualifiedNative_scale_gain
    (dimension : 2 ≤ d) (epsilon : ℝ)
    (profile : data.incidence.Section15WeakTest orientation A → Bool)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
    (restriction : support ⊆ data.incidence.section15WeakCell orientation d epsilon profile)
    (K : ℝ) (Klarge : 1 ≤ K)
    (rank : (data.incidence.recollisionNumber orientation A : ℝ) ≤ K)
    (large : (section15FinalT d : ℝ) * K ≤
      ((data.incidence.section15WeakMarks orientation profile).card : ℝ)) :
    let inventory := data.section15OptionOneQualifiedNativeInventory wf allC full noTwo native orientation
      w nonempty connected direction d
    initialLinkUpsilon d / 2 ≤
      initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) -
        (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) := by
  have good := data.section15OptionOneQualifiedNative_good_lower wf allC full noTwo native orientation
    w nonempty connected direction d epsilon profile support restriction
  have bad := data.section15OptionOneQualifiedNative_bad_le_one wf allC full noTwo native orientation
    w nonempty connected direction d
  have margin := section15Final_optionOne d dimension K
    ((data.incidence.section15WeakMarks orientation profile).card : ℝ)
    (data.incidence.recollisionNumber orientation A) Klarge large rank
  have goodScaled := mul_le_mul_of_nonneg_left good
    (le_of_lt (div_pos (initialLinkUpsilon_pos d) (by norm_num : (0 : ℝ) < 2)))
  have badReal : (section15QualifiedNativeBadCount
      (data.section15OptionOneQualifiedNativeInventory wf allC full noTwo native orientation
        w nonempty connected direction d) : ℝ) ≤ 1 := by exact_mod_cast bad
  have badScaled := mul_le_mul_of_nonneg_left badReal (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  dsimp only at goodScaled margin badScaled ⊢
  linarith

end
end Boltzmann.Molecule.MoleculeData
