module

public import Boltzmann.Estimates.Prop1215OptionTwoComponentIsolation
public import Boltzmann.Estimates.Prop1215OptionTwoFirstConvex
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeConvexForest
public import Boltzmann.Molecule.Cutting.Prop1215ActualOutputThinView

/-!
# The actual first Option 2 output and its literal partition

Construct the upper/lower partition on the actual first free molecule.
Lower is precisely the literal preimage of original V; upper is the
literal preimage of the original upper layer and whole middle band.
Actual parent paths and original thin order prove the one-way interface.
The original lower forest is transported by actual bond embeddings.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents

/-- The printed first free cut constructs its actual one-way partition
and lower forest, with exact original atom readers and actual fullness. -/
theorem q1215_option2_actual_first_partition
    (data : MoleculeData) (wf : data.WellFormed) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (loHi : lower.Lt upper)
    (Y : Finset data.incidence.Atom)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let hbond := wf.linePathWellFormed.bondOrientation
    let V := data.incidence.definition1214LayerV hbond R lower upper Y
    let first := data.incidence.definition1214Option2CutFirst hbond R lower upper Y
    let core := generalCutOutputData data wf first true
    let native := (generalCutOutputData_wellFormed data wf first true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf first true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ V)
    let Z := Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper)
    ∃ U : core.incidence.proposition1217UD,
      U.state = Finset.univ ∧ U.upper = Z ∧ U.lower = B ∧ core.incidence.IsFull ∧
      (∀ a ∈ U.lower, ∀ b ∈ U.upper, ¬ core.incidence.Parent a b) ∧
      core.incidence.IsForestIn native U.lower := by
  classical
  intro hbond V first core native atoms B Z
  let M := data.incidence
  let F := core.incidence
  have vLower {a : M.Atom} (member : a ∈ V) : R.thinLayer a = lower :=
    ((R.mem_atomsAtThin lower a).mp (M.ud_definition1214LayerV_subset hbond R lower upper Y member)).2
  have strict {a : M.Atom} (member : a ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) :
      lower.Lt (R.thinLayer a) := by
    rcases Finset.mem_union.mp member with high | middle
    · rw [((R.mem_atomsAtThin upper a).mp high).2]
      exact loHi
    · exact ((R.mem_atomsThinIoo lower upper a).mp middle).2.1
  have cover : Z ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a
    have member : (atoms a).val ∈ first := of_decide_eq_true (atoms a).property
    rcases Finset.mem_union.mp member with high | low
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, high⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, low⟩)
  have apart : Disjoint Z B := by
    apply Finset.disjoint_left.mpr
    intro a high low
    have less := strict (Finset.mem_filter.mp high).2
    rw [vLower (Finset.mem_filter.mp low).2] at less
    exact ThinLayer.lt_irrefl lower less
  let U : F.proposition1217UD := ⟨Finset.univ, Z, B, cover, apart⟩
  have noReverse : ∀ a ∈ B, ∀ b ∈ Z, ¬ F.Parent a b := by
    intro a low b high edge
    have sourcePath := p1218_actual_output_parent_original_path data wf first true a b edge
    have order := q1215_thin_parent_path_order M R ordered sourcePath
    rw [vLower (Finset.mem_filter.mp low).2] at order
    exact ThinLayer.lt_irrefl lower
      (ThinLayer.lt_of_lt_of_le (strict (Finset.mem_filter.mp high).2) order)
  have sourceForest : M.IsForestIn hbond V := by
    have monotone := M.def128_recollisionNumber_subset_le hbond
      (M.ud_definition1214LayerV_subset hbond R lower upper Y)
    change M.recollisionNumber hbond V ≤ M.recollisionNumber hbond (R.atomsAtThin lower) at monotone
    have nonnegative := M.recollisionNumber_nonneg hbond V
    change M.recollisionNumber hbond (R.atomsAtThin lower) = 0 at forest
    unfold IsForestIn
    omega
  have nativeForest : F.IsForestIn native B :=
    q1215_actual_free_convex_region_forest data wf hbond first V Finset.subset_union_right
      (q1215_option2_first_parent_convex hbond R empty ordered lower upper loHi Y) sourceForest
  exact ⟨U, rfl, rfl, rfl, ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf first full,
    noReverse, nativeForest⟩

end Boltzmann.HardSphere
