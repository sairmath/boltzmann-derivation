module

public import Boltzmann.Estimates.Prop1215OptionTwoOriginalVFree
public import Boltzmann.Estimates.Prop1215OptionTwoFirstConvex
public import Boltzmann.Molecule.Cutting.Prop1215ActualFreeComponentBoundary

/-!
# The free V branch after the actual Option 2 first selection

Use the same printed first free output as the fixed branch. Transport a
specified original V component into that output with its exact boundary
count, derive its forest and parent convexity, then construct its actual
free output and original DOWN. It has exactly one Four and only Three/Four
pieces, without any native geometry, final tally or count hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open MoleculeData.GeneralCutComponents GeneralCutOutputRegular

/-- The free-component execution occurs inside Option 2's actual first
free output and retains the exact specified original V component reader. -/
theorem q1215_option2_first_free_component_down
    (data : MoleculeData) (wf : data.WellFormed)
    (regular : data.incidence.IsRegular) (noTwo : data.incidence.NoTwoOvSegments) (full : data.IsFull)
    (R : data.layers.Refinement) (empty : R.deleted = ∅)
    (ordered : ∀ a b, data.incidence.Parent a b → (R.thinLayer b).Le (R.thinLayer a))
    (lower upper : ThinLayer data.layers.bounds) (loHi : lower.Lt upper) (Y : Finset data.incidence.Atom)
    (forest : data.incidence.IsForestIn wf.linePathWellFormed.bondOrientation (R.atomsAtThin lower)) :
    let V := data.incidence.definition1214LayerV wf.linePathWellFormed.bondOrientation R lower upper Y
    let first := data.incidence.definition1214Option2CutFirst wf.linePathWellFormed.bondOrientation R lower upper Y
    let core := generalCutOutputData data wf first true
    let wfCore := generalCutOutputData_wellFormed data wf first true
    let atoms := generalCutOutputAtomEquiv data wf first true
    let B := Finset.univ.filter (fun a => (atoms a).val ∈ V)
    let target := R.atomsAtThin upper ∪ R.atomsThinIoo lower upper
    let Z := Finset.univ.filter (fun a => (atoms a).val ∈ target)
    ∀ c : data.incidence.BondComponent V, ∃ d : core.incidence.BondComponent B,
      (∀ a, a ∈ core.incidence.componentOfClass B d ↔ (atoms a).val ∈ data.incidence.componentOfClass V c) ∧
      (core.incidence.udBondsBetween wfCore.linePathWellFormed.bondOrientation
        (core.incidence.componentOfClass B d) Z).card =
        (data.incidence.udBondsBetween wf.linePathWellFormed.bondOrientation
          (data.incidence.componentOfClass V c) target).card ∧
      let A := core.incidence.componentOfClass B d
      let free := generalCutOutputData core wfCore A true
      ∃ (fin : DownState free.incidence) (T : free.incidence.proposition1217Tally),
        free.incidence.DownCountedRun free.incidence.initialDownState fin 0 1 0 ∧
        fin.remaining = ∅ ∧ T.start = Finset.univ ∧
        free.incidence.proposition133DownRecordedRun free.incidence.initialDownState T.steps fin ∧
        T.fourCount = 1 ∧
        ∀ sa ∈ T.steps, free.incidence.PieceIsThree sa.1 sa.2 ∨ free.incidence.PieceIsFour sa.1 sa.2 := by
  classical
  intro V first core wfCore atoms B target Z c
  let M := data.incidence
  let F := core.incidence
  let hbond := wf.linePathWellFormed.bondOrientation
  let native := wfCore.linePathWellFormed.bondOrientation
  let originalA := M.componentOfClass V c
  have vInside : V ⊆ first := Finset.subset_union_right
  have targetInside : target ⊆ first := Finset.subset_union_left
  have firstConvex := q1215_option2_first_parent_convex hbond R empty ordered lower upper loHi Y
  obtain ⟨d, members, boundary⟩ := q1215_actual_free_component_boundary_reader
    data wf hbond first V target vInside targetInside firstConvex c
  let A := F.componentOfClass B d
  obtain ⟨_sourceNonempty, _sourceConnected, sourceConvex, sourceForest⟩ :=
    q1215_original_V_component_geometry data wf R empty ordered lower upper Y forest c
  have selected : A = Finset.univ.filter (fun a => (atoms a).val ∈ originalA) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact members a
  have nativeForest : F.IsForestIn native A := by
    rw [selected]
    exact q1215_actual_free_convex_region_forest data wf hbond first originalA
      ((M.componentOfClass_subset V c).trans vInside) firstConvex sourceForest
  have pathBack {a b : F.Atom} (path : Relation.TransGen F.Parent a b) :
      Relation.TransGen M.Parent (atoms a).val (atoms b).val := by
    induction path with
    | single edge => exact p1218_actual_output_parent_original_path data wf first true _ _ edge
    | tail _ edge ih => exact ih.trans (p1218_actual_output_parent_original_path data wf first true _ _ edge)
  have nativeConvex : ∀ a ∈ A, ∀ b ∈ A, ∀ x,
      Relation.TransGen F.Parent a x → Relation.TransGen F.Parent x b → x ∈ A := by
    intro a ha b hb x firstPath lastPath
    apply (members x).mpr
    exact sourceConvex _ ((members a).mp ha) _ ((members b).mp hb) _
      (pathBack firstPath) (pathBack lastPath)
  have nonempty : A.Nonempty := by
    refine ⟨(Quotient.out d).val, ?_⟩
    apply (F.mem_componentOfClass B d _).mpr
    exact ⟨(Quotient.out d).property, Quotient.out_eq d⟩
  refine ⟨d, members, boundary, ?_⟩
  exact q1215_option2_actual_free_tree_down core wfCore
    (generalCutOutputData_isRegular data wf first regular true)
    (p1218_actual_output_noTwoOvSegments data wf noTwo first true)
    (ActualGeneralFreeFullness.generalCutOutput_free_isFull data wf first full)
    A nonempty (F.lemma127_isConnectedIn_componentOfClass B d) nativeConvex nativeForest

end Boltzmann.HardSphere
