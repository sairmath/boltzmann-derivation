module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnExecution
public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapesInvariant

/-!
# MAINTRDN's literal source prefix supplies the core invariants

Source: arXiv:2408.07818v3, the dual of Definition 15.9 Option 2(1)--(3),
page 184. Every removed original atom belongs to the original base or
lower two-connection seed. All supplied original base marks are actually
removed. These facts derive the core's no-bottom and seed-exclusion
conditions. No physical goodness or later-state invariant is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  {A : Finset data.incidence.Atom} (noTwo : data.incidence.NoTwoOvSegments)
  (extraMarks : Finset data.incidence.Atom)

/-- The actual prefix removes only original base atoms and the exact
original lower two-connection seed. -/
theorem section15MaintrDnCore_initial_removed :
    Finset.univ \
      (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ⊆
      A ∪ data.incidence.section15XMinusZero orientation A := by
  let M := data.incidence
  have selected := (data.section15MaintrDnComponentStage_fixed_trace_run
    wf allC orientation A noTwo extraMarks).selectedUnion_subset
    (base := A) (fun C member =>
      (M.section15MaintrComponent_subset member).trans Finset.inter_subset_left)
  have cleanup : M.section15MaintrDnPreprocessZ0 orientation A ⊆ A :=
    M.toyReverse.section15MaintrPreprocessZ0_subset (M.toyReverse_bondOrientation orientation) A
  intro n removed
  have absent := (Finset.mem_sdiff.mp removed).2
  rw [data.section15MaintrDnComponentStage_remaining, M.section15MaintrDnPreprocess_remaining] at absent
  by_cases base : n ∈ A
  · exact Finset.mem_union_left _ base
  · apply Finset.mem_union_right
    by_contra seed
    apply absent
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro member
      rcases Finset.mem_union.mp member with member | member
      · exact seed member
      · exact base (cleanup member)
    · exact fun member => base (selected member)

/-- The actual original lower seed is removed before the core, and
subsequent selected cuts cannot restore any of its atoms. -/
theorem section15MaintrDnCore_initial_seedGone :
    Disjoint
      (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining
      (data.incidence.section15XMinusZero orientation A) := by
  apply Finset.disjoint_left.mpr
  intro n survivor seed
  have before := (data.section15MaintrDnComponentStage_fixed_trace_run
    wf allC orientation A noTwo extraMarks).remaining_subset survivor
  change n ∈ (data.incidence.section15MaintrDnPreprocess orientation A).2 at before
  rw [data.incidence.section15MaintrDnPreprocess_remaining] at before
  exact (Finset.mem_sdiff.mp before).2 (Finset.mem_union_left _ seed)

/-- Original-current lower no-bottom follows from full source incidence
and the actual removed set, not from a claimed complete reversed molecule. -/
theorem section15MaintrDnCore_initial_lower_noBottom
    (w : data.incidence.Section15TransversalWitness A) (full : data.incidence.IsFull) :
    data.incidence.NoCBottomFixedEndIn
      (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining
      ((data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ∩
        data.incidence.section15XMinus orientation A) := by
  let M := data.incidence
  have removed := data.section15MaintrDnCore_initial_removed wf allC orientation (A := A) noTwo extraMarks
  rw [← M.section15Reverse_XPlusZero orientation A] at removed
  have result := M.toyReverse.section15MaintrCore_initial_noTop
    (M.toyReverse_linePath wf.linePathWellFormed) (M.toyReverse_parentAcyclic wf.parentAcyclic)
    allC full (M.toyReverse_twoTopPorts wf.atomsHaveTwoBottomPorts)
    (M.toyReverse_twoBottomPorts wf.atomsHaveTwoTopPorts) (M.toyReverse_bondOrientation orientation)
    w.toyReverse removed
  rw [M.section15MaintrDn_reverse_XPlus orientation A] at result
  exact (M.toyReverse_noCTopFixedEndIn allC _ _).mp result

/-- Every original base mark is absent from the actual central starting
state. The set remains generic until instantiated by physical weak marks. -/
theorem section15MaintrDnComponentStage_base_unmarked :
    (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ∩ A ⊆
      A \ extraMarks := by
  let M := data.incidence
  let initial := data.section15MaintrDnComponentInitialState wf allC orientation A noTwo
  have covered := M.section15MaintrComponentExecute_marks wf.linePathWellFormed allC
    (M.section15FeedbackVertexSet orientation A ∪ extraMarks) initial
    (A ∩ (M.section15MaintrDnPreprocess orientation A).2) Finset.inter_subset_right
  have same := M.section15MaintrDnComponentExecute_fixed_trace wf.linePathWellFormed allC
    (M.section15FeedbackVertexSet orientation A ∪ extraMarks) initial
    (M.section15MaintrComponents (A ∩ (M.section15MaintrDnPreprocess orientation A).2))
  intro n member
  obtain ⟨remaining, inA⟩ := Finset.mem_inter.mp member
  rw [data.section15MaintrDnComponentStage_remaining wf allC orientation A noTwo extraMarks] at remaining
  obtain ⟨before, notSelected⟩ := Finset.mem_sdiff.mp remaining
  refine Finset.mem_sdiff.mpr ⟨inA, fun marked => ?_⟩
  apply notSelected
  unfold section15MaintrDnComponentStage
  rw [same.2]
  exact covered (Finset.mem_inter.mpr
    ⟨Finset.mem_union_right _ marked, Finset.mem_inter.mpr ⟨inA, before⟩⟩)

end
end Boltzmann.Molecule.MoleculeData
