module

public import Boltzmann.Estimates.Prop1215OptionTwoDecisionCount
public import Boltzmann.Estimates.Prop1215OptionTwoOriginalG
public import Boltzmann.Estimates.Prop1215OptionTwoFirstConvex

/-!
# The first actual free-decision count is original G

Read the exact original V and upper/middle regions inside the printed
first free output. Convex materialization preserves the boundary test,
and original attachment excludes zero-boundary V components. Thus this
actual starting count equals unchanged Definition 12.14 G.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Classical MoleculeData.GeneralCutComponents

/-- The native current count on the actual first Option 2 output equals
the printed G on the same original refinement, layers and Y. -/
theorem q1215_option2_actual_first_free_count_eq_original_G
    (data : MoleculeData) (wf : data.WellFormed)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (loHi : lower.Lt upper)
    (Y : Finset data.incidence.Atom) (yMiddle : Y ⊆ R.atomsThinIoo lower upper) :
    let hbond := wf.linePathWellFormed.bondOrientation
    let V := data.incidence.definition1214LayerV hbond R lower upper Y
    let first := data.incidence.definition1214Option2CutFirst hbond R lower upper Y
    let core := generalCutOutputData data wf first true
    let native := (generalCutOutputData_wellFormed data wf first true).linePathWellFormed.bondOrientation
    let atoms := generalCutOutputAtomEquiv data wf first true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ V)
    let Z := Finset.univ.filter (fun a => (atoms a).val ∈ R.atomsAtThin upper ∪ R.atomsThinIoo lower upper)
    q1215OptionTwoFreeComponentNumber core.incidence native B Z =
      data.incidence.definition1214LayerG hbond R lower upper Y := by
  intro hbond V first core native atoms B Z
  have same := q1215_actual_free_convex_free_decision_count data wf hbond first V
    (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) Finset.subset_union_right Finset.subset_union_left
    (q1215_option2_first_parent_convex hbond R empty ordered lower upper loHi Y)
  change q1215OptionTwoFreeComponentNumber core.incidence native B Z =
    q1215OptionTwoFreeComponentNumber data.incidence hbond V (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper) at same
  rw [same]
  exact q1215_original_V_free_components_card hbond (R.atomsAtThin lower)
    (R.atomsAtThin upper ∪ Y) (R.atomsAtThin upper ∪ R.atomsThinIoo lower upper)
    (Finset.union_subset_union (Finset.Subset.refl _) yMiddle)

end Boltzmann.HardSphere
