module

public import Boltzmann.Molecule.Cutting.Section15OptionOneDownMacroCounts

/-!
# Original-cell native weak gain on actual DOWN Option 1 outputs

Source: Definition 15.9 Option 1 and Proposition 15.10(1), (15.7),
DOWN dual. Reversal appears only in the legal raw DOWN trace. The reader
certificates, working macro, emitted complete molecules, full Option 1
output list, and source cell are all original and unreversed. The common
source keeps every current/prior time dependency. Only the sufficient
weak alternatives of (9.46) are counted here, not full GoodThree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
  (orientation : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)

set_option quotPrecheck false in
local notation "M" => data.incidence
set_option quotPrecheck false in
local notation "free" => (M).section15Select2Macro Finset.univ (M).toyCutInitialStateMap wf A
set_option quotPrecheck false in
local notation "freeWF" => (M).section15Select2Macro_wellFormed Finset.univ (M).toyCutInitialStateMap wf A
set_option quotPrecheck false in
local notation "freeC" => (M).section15Select2Macro_isCMolecule Finset.univ (M).toyCutInitialStateMap
  wf.linePathWellFormed allC wf A (Finset.subset_univ A)

include full noTwo

theorem section15OptionOneWeakGood_actual_down_gain
    (connected : ((M).bondSimpleGraph A).Preconnected) (nonempty : A.Nonempty)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15WeakTest orientation A → Bool) :
    (((M).section15WeakMarks orientation profile).card : ℝ) / 10 -
      (M).recollisionNumber orientation A - 1 ≤
    (((M).section15NativeWeakGoodIndices d epsilon
      ((M).section15WeakCell orientation d epsilon profile)
      ((free).section15SweepReadOutputsFrom freeWF freeC .down M d
        (data.section15OptionOneMacroRead wf A d).2)).card : ℝ) := by
  obtain ⟨steps, fin, run, done, paired⟩ := ((free).section15SweepActions_spec freeWF .down).1
  have sourceGain := data.section15OptionOneDownWeakGood_macro_source_gain wf allC full noTwo A
    orientation connected nonempty run done d epsilon profile
  have readers := ToyDownRun.section15_actual_read_piece_certificates (free).incidence
    (freeWF).linePathWellFormed freeC d run paired (free).incidence.toyReverse.toyUp_initial_invariant
    free freeWF (free).incidence.toyCutInitialStateMap id (fun _ _ => ⟨rfl, rfl⟩)
  have records : List.Forall₂ (fun output entry =>
      Nonempty ((free).incidence.Section15WeakReadPiece d entry output))
      ((free).section15SweepReadOutputs freeWF freeC .down d)
      (((free).incidence.toyReverse.section15OptionOneRecords steps).filter fun entry => decide (entry.2 ≠ ∅)) := by
    rw [section15OptionOneRecords, List.filter_map]
    exact List.forall₂_map_right_iff.mpr readers
  have nativeCount := section15_native_weak_good_card_le (freeWF).linePathWellFormed freeC d epsilon
    ((data.section15OptionOneMacroRead wf A d).2 '' (M).section15WeakCell orientation d epsilon profile)
    ((free).incidence.toyReverse.section15OptionOneRecords steps)
    ((free).section15SweepReadOutputs freeWF freeC .down d)
    (run.section15_records_disjoint (free).incidence.toyReverse.toyUp_initial_invariant) records
  have originalCount := section15_native_good_pullback_card
    (data.section15OptionOneMacroRead wf A d).2 epsilon
    ((M).section15WeakCell orientation d epsilon profile)
    ((free).section15SweepReadOutputs freeWF freeC .down d)
  exact sourceGain.trans (Nat.cast_le.mpr (nativeCount.trans originalCount))

theorem section15MaintrOptionOne_native_weak_down_gain
    (w : (M).Section15TransversalWitness A)
    (connected : ((M).bondSimpleGraph A).Preconnected) (nonempty : A.Nonempty)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15WeakTest orientation A → Bool) :
    (((M).section15WeakMarks orientation profile).card : ℝ) / 10 -
      (M).recollisionNumber orientation A - 1 ≤
    (((M).section15NativeWeakGoodIndices d epsilon ((M).section15WeakCell orientation d epsilon profile)
      (data.section15MaintrOptionOneReadOutputs wf allC w .down d)).card : ℝ) := by
  obtain ⟨later, actualPrefix⟩ := data.section15MaintrOptionOneReadOutputs_central_prefix
    wf allC w nonempty .down d
  rw [actualPrefix]
  have central := data.section15OptionOneWeakGood_actual_down_gain wf allC full noTwo orientation A
    connected nonempty d epsilon profile
  have more := section15_native_good_card_le_append epsilon ((M).section15WeakCell orientation d epsilon profile)
    ((free).section15SweepReadOutputsFrom freeWF freeC .down M d (data.section15OptionOneMacroRead wf A d).2) later
  exact central.trans (Nat.cast_le.mpr more)

theorem section15MaintrOptionOne_native_weak_down_retained_gain
    (w : (M).Section15TransversalWitness A)
    (connected : ((M).bondSimpleGraph A).Preconnected) (nonempty : A.Nonempty)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15WeakTest orientation A → Bool) :
    let result := data.section15MaintrOptionOneReadResult wf allC w .down d
    (((M).section15WeakMarks orientation profile).card : ℝ) / 10 -
      (M).recollisionNumber orientation A - 1 ≤
    (((M).section15NativeWeakGoodIndices d epsilon ((M).section15WeakCell orientation d epsilon profile)
      (result.outputs ++ (result.sweepRemainders ++ [result.remainder]))).card : ℝ) := by
  have gain := data.section15MaintrOptionOne_native_weak_down_gain wf allC full noTwo orientation A w
    connected nonempty d epsilon profile
  have more := section15_native_good_card_le_append epsilon ((M).section15WeakCell orientation d epsilon profile)
    (data.section15MaintrOptionOneReadResult wf allC w .down d).outputs
    ((data.section15MaintrOptionOneReadResult wf allC w .down d).sweepRemainders ++
      [(data.section15MaintrOptionOneReadResult wf allC w .down d).remainder])
  exact gain.trans (Nat.cast_le.mpr more)

end
end Boltzmann.Molecule.MoleculeData
