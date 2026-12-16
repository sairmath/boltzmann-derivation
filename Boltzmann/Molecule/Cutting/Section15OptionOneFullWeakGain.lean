module

public import Boltzmann.Molecule.Cutting.Section15OptionOneFullReaders

/-!
# The printed native weak gain on the full actual UP Option 1 execution

Source: Definition 15.9 Option 1 and Proposition 15.10(1), (15.7).
The central decorated sweep is an exact prefix of the complete decorated
execution. Its prior-reader lists therefore remain literally unchanged.
The original constant carries to this same output list and also to the
list retaining every atomless inner/final remainder. The conclusion is
the sufficient weak part of (9.46), not a redefinition of full GoodThree.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

theorem section15_macro_transport_finish_fields {M : RawIncidence} {S T : Finset M.Atom}
    (equal : S = T) (result : M.Section15MacroSweepResult S) (allC : M.IsCMolecule)
    (direction : Section15SweepDirection) :
    ((equal ▸ result).finish allC direction).dataFields =
      (result.finish allC direction).dataFields := by
  subst T
  rfl

end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
noncomputable section
open Classical RawIncidence

/-- Actual full Option 1 reader decoration, with all retained remainders. -/
def section15MaintrOptionOneReadResult (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (direction : Section15SweepDirection)
    (d : ℕ) : Section15MacroReadResult data.incidence d :=
  data.incidence.section15MacroFinishReaders allC Finset.univ data wf data.incidence.toyCutInitialStateMap
    (section15MaintrOptionOneMacros w direction) (match direction with | .up => .down | .down => .up)
    data.incidence d id

def section15MaintrOptionOneReadOutputs (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (direction : Section15SweepDirection)
    (d : ℕ) : List (ToyCutReadOutput data.incidence d) :=
  (data.section15MaintrOptionOneReadResult wf allC w direction d).outputs

theorem section15MaintrOptionOneReadResult_forget (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (direction : Section15SweepDirection)
    (d : ℕ) :
    (data.section15MaintrOptionOneReadResult wf allC w direction d).forget =
      (data.section15MaintrOptionOneExecution wf allC w direction).dataFields := by
  unfold section15MaintrOptionOneReadResult section15MaintrOptionOneExecution
  rw [section15_macro_transport_finish_fields]
  exact data.incidence.section15MacroFinishReaders_forget allC Finset.univ data wf
    data.incidence.toyCutInitialStateMap (section15MaintrOptionOneMacros w direction) _ data.incidence d id

theorem section15MaintrOptionOneReadOutputs_forget (data : MoleculeData) (wf : data.WellFormed)
    (allC : data.IsCMolecule) {A : Finset data.incidence.Atom}
    (w : data.incidence.Section15TransversalWitness A) (direction : Section15SweepDirection)
    (d : ℕ) :
    (data.section15MaintrOptionOneReadOutputs wf allC w direction d).map Sigma.fst =
      (data.section15MaintrOptionOneExecution wf allC w direction).outputs :=
  congrArg Prod.fst (data.section15MaintrOptionOneReadResult_forget wf allC w direction d)

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)

set_option quotPrecheck false in
local notation "M" => data.incidence
set_option quotPrecheck false in
local notation "free" => (M).section15Select2Macro Finset.univ (M).toyCutInitialStateMap wf A
set_option quotPrecheck false in
local notation "freeWF" => (M).section15Select2Macro_wellFormed Finset.univ (M).toyCutInitialStateMap wf A
set_option quotPrecheck false in
local notation "freeC" => (M).section15Select2Macro_isCMolecule Finset.univ (M).toyCutInitialStateMap
  wf.linePathWellFormed allC wf A (Finset.subset_univ A)

/-- Exact prefix identity for either actual direction, on the original
complete molecule and original source coordinates. -/
theorem section15MaintrOptionOneReadOutputs_central_prefix
    (nonempty : A.Nonempty) (direction : Section15SweepDirection) (d : ℕ) :
    ∃ later : List (ToyCutReadOutput M d),
      data.section15MaintrOptionOneReadOutputs wf allC w direction d =
        (free).section15SweepReadOutputsFrom freeWF freeC direction M d
          (data.section15OptionOneMacroRead wf A d).2 ++ later := by
  have nonempty' : (Finset.univ : Finset (M).Atom) ∩ A ≠ ∅ := by
    simpa only [Finset.univ_inter] using nonempty.ne_empty
  cases direction <;>
    unfold section15MaintrOptionOneReadOutputs section15MaintrOptionOneReadResult <;>
    dsimp only [section15MaintrOptionOneMacros] <;>
    rw [section15MacroFinishReaders, ite_eq_right nonempty'] <;>
    exact ⟨_, rfl⟩

/-- The original bound on the SAME full actual UP Option 1 output list.
No terminal-side goodness premise is needed: the central prefix suffices. -/
theorem section15MaintrOptionOne_native_weak_up_gain
    (full : (M).IsFull) (noTwo : (M).NoTwoOvSegments)
    (orientation : (M).BondOrientationWellFormed)
    (connected : ((M).bondSimpleGraph A).Preconnected) (nonempty : A.Nonempty)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15WeakTest orientation A → Bool) :
    (((M).section15WeakMarks orientation profile).card : ℝ) / 10 -
      (M).recollisionNumber orientation A - 1 ≤
    (((M).section15NativeWeakGoodIndices d epsilon ((M).section15WeakCell orientation d epsilon profile)
      (data.section15MaintrOptionOneReadOutputs wf allC w .up d)).card : ℝ) := by
  obtain ⟨later, actualPrefix⟩ := data.section15MaintrOptionOneReadOutputs_central_prefix
    wf allC w nonempty .up d
  rw [actualPrefix]
  have central := data.section15OptionOneWeakGood_actual_up_gain wf allC full noTwo orientation A
    connected nonempty d epsilon profile
  have more := section15_native_good_card_le_append epsilon ((M).section15WeakCell orientation d epsilon profile)
    ((free).section15SweepReadOutputsFrom freeWF freeC .up M d (data.section15OptionOneMacroRead wf A d).2) later
  exact central.trans (Nat.cast_le.mpr more)

/-- Retaining all actual atomless inner residuals and the final residual
does not change the already proved chronological prefix witnesses. -/
theorem section15MaintrOptionOne_native_weak_up_retained_gain
    (full : (M).IsFull) (noTwo : (M).NoTwoOvSegments)
    (orientation : (M).BondOrientationWellFormed)
    (connected : ((M).bondSimpleGraph A).Preconnected) (nonempty : A.Nonempty)
    (d : ℕ) (epsilon : ℝ) (profile : (M).Section15WeakTest orientation A → Bool) :
    let result := data.section15MaintrOptionOneReadResult wf allC w .up d
    (((M).section15WeakMarks orientation profile).card : ℝ) / 10 -
      (M).recollisionNumber orientation A - 1 ≤
    (((M).section15NativeWeakGoodIndices d epsilon ((M).section15WeakCell orientation d epsilon profile)
      (result.outputs ++ (result.sweepRemainders ++ [result.remainder]))).card : ℝ) := by
  have gain := data.section15MaintrOptionOne_native_weak_up_gain wf allC w full noTwo orientation
    connected nonempty d epsilon profile
  have more := section15_native_good_card_le_append epsilon ((M).section15WeakCell orientation d epsilon profile)
    (data.section15MaintrOptionOneReadResult wf allC w .up d).outputs
    ((data.section15MaintrOptionOneReadResult wf allC w .up d).sweepRemainders ++
      [(data.section15MaintrOptionOneReadResult wf allC w .up d).remainder])
  exact gain.trans (Nat.cast_le.mpr more)

end
end Boltzmann.Molecule.MoleculeData
