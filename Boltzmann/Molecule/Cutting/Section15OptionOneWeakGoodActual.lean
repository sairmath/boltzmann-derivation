module

public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodMacroCounts
public import Boltzmann.Molecule.Cutting.Section15OptionOneWeakGoodPullback

/-!
# The printed weak gain on the actual central-UP complete outputs

Source: Definition 15.9 Option 1 and Proposition 15.10(1), (15.7).
The reader decoration follows the chosen actual sweep operations. Its
common-source pullback is the actual initial free-macro reader composed
with every current and prior output reader. Forgetting readers gives
the same complete molecules, in order, not a same-cardinality surrogate.
The predicate remains the sufficient weak part of (9.46), not full good3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- Literal readers from this sweep's whole input on its chosen actual
action list. Empty control steps emit nothing, as in the actual executor. -/
def section15SweepReadOutputs (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : Section15SweepDirection) (d : ℕ) :
    List (ToyCutReadOutput data.incidence d) :=
  (data.incidence.toyCutMainActionsReaders allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap (data.section15SweepActions wf direction)
    data.incidence d id).1

theorem section15SweepReadOutputs_forget (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : Section15SweepDirection) (d : ℕ) :
    (data.section15SweepReadOutputs wf allC direction d).map Sigma.fst =
      (data.section15ActualSweep wf allC direction).outputs := by
  rw [data.section15ActualSweep_outputs wf allC direction]
  exact congrArg Prod.fst (data.incidence.toyCutMainActionsReaders_forget allC Finset.univ
    data wf data.incidence.toyCutInitialStateMap (data.section15SweepActions wf direction)
    data.incidence d id)

/-- One original reader is composed jointly with all actual sweep
outputs, including every output that may serve as a prior witness. -/
def section15SweepReadOutputsFrom (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : Section15SweepDirection)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    List (ToyCutReadOutput source d) :=
  (data.section15SweepReadOutputs wf allC direction d).map (section15ReadPullback reader)

theorem section15SweepReadOutputsFrom_forget (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) (direction : Section15SweepDirection)
    (source : RawIncidence) (d : ℕ)
    (reader : Definition73AllEdgeRealAssociatedVariables d source →
      Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    (data.section15SweepReadOutputsFrom wf allC direction source d reader).map Sigma.fst =
      (data.section15ActualSweep wf allC direction).outputs := by
  simpa only [section15SweepReadOutputsFrom, List.map_map, section15ReadPullback, Function.comp_def]
    using data.section15SweepReadOutputs_forget wf allC direction d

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

/-- The original printed constant counts native weak-good indices of
the SAME actual central-UP outputs, all read from one fixed source cell. -/
theorem section15OptionOneWeakGood_actual_up_gain
    (connected : ((M).bondSimpleGraph A).Preconnected) (nonempty : A.Nonempty)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15WeakTest orientation A → Bool) :
    (((M).section15WeakMarks orientation profile).card : ℝ) / 10 -
      (M).recollisionNumber orientation A - 1 ≤
    (((M).section15NativeWeakGoodIndices d epsilon
      ((M).section15WeakCell orientation d epsilon profile)
      ((free).section15SweepReadOutputsFrom freeWF freeC .up M d
        (data.section15OptionOneMacroRead wf A d).2)).card : ℝ) := by
  obtain ⟨steps, fin, run, done, paired⟩ := ((free).section15SweepActions_spec freeWF .up).1
  have sourceGain := data.section15OptionOneWeakGood_macro_source_gain wf allC full noTwo A
    orientation connected nonempty run done d epsilon profile
  have readers := run.section15_actual_read_piece_certificates (freeWF).linePathWellFormed
    freeC d paired (free).incidence.toyUp_initial_invariant free freeWF
    (free).incidence.toyCutInitialStateMap id (fun _ _ => ⟨rfl, rfl⟩)
  have records : List.Forall₂ (fun output entry =>
      Nonempty ((free).incidence.Section15WeakReadPiece d entry output))
      ((free).section15SweepReadOutputs freeWF freeC .up d)
      (((free).incidence.section15OptionOneRecords steps).filter fun entry => decide (entry.2 ≠ ∅)) := by
    rw [section15OptionOneRecords, List.filter_map]
    exact List.forall₂_map_right_iff.mpr readers
  have nativeCount := section15_native_weak_good_card_le (freeWF).linePathWellFormed freeC d epsilon
    ((data.section15OptionOneMacroRead wf A d).2 '' (M).section15WeakCell orientation d epsilon profile)
    ((free).incidence.section15OptionOneRecords steps)
    ((free).section15SweepReadOutputs freeWF freeC .up d)
    (run.section15_records_disjoint (free).incidence.toyUp_initial_invariant) records
  have originalCount := section15_native_good_pullback_card
    (data.section15OptionOneMacroRead wf A d).2 epsilon
    ((M).section15WeakCell orientation d epsilon profile)
    ((free).section15SweepReadOutputs freeWF freeC .up d)
  exact sourceGain.trans (Nat.cast_le.mpr (nativeCount.trans originalCount))

end
end Boltzmann.Molecule.MoleculeData
