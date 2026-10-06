module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnComponent
public import Boltzmann.Molecule.Cutting.Section15MaintrDnComponentInvariant
public import Boltzmann.Molecule.Cutting.Section15MaintrDnControl

/-!
# Actual MAINTRDN component prefix derives central exhaustion

Source: arXiv:2408.07818v3, the dual of Definition 15.9 Option 2(1)--(4),
page 184. The component stage emits actual original-data UP outputs.
Only its saved fixed-state trace is shared with the generic component
bookkeeping relation. Original feedback marks, actual-current degree
three seeds and component separation derive the reverse-control proper
forest invariant. Nonempty original lower closure supplies an already
removed base atom. Final exhaustion is proved, never an input field.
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
  (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)
  (extraMarks : Finset data.incidence.Atom)

/-- The generic DOWN record is used solely to describe the same fixed
trace. Its output and residual lists are explicitly NOT the MAINTRDN lists. -/
theorem section15MaintrDnComponentStage_fixed_trace_run :
    let M := data.incidence
    let marks := M.section15FeedbackVertexSet orientation A ∪ extraMarks
    let initial := data.section15MaintrDnComponentInitialState wf allC orientation A noTwo
    let parts := M.section15MaintrComponents (A ∩ (M.section15MaintrDnPreprocess orientation A).2)
    let actual := data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks
    let reference := M.section15MaintrComponentExecute wf.linePathWellFormed allC marks initial parts
    M.Section15MaintrComponentRun wf.linePathWellFormed allC marks initial parts
      actual.entries reference.outputs reference.sweepRemainders actual.finalState := by
  dsimp only
  have same := data.incidence.section15MaintrDnComponentExecute_fixed_trace wf.linePathWellFormed allC
    (data.incidence.section15FeedbackVertexSet orientation A ∪ extraMarks)
    (data.section15MaintrDnComponentInitialState wf allC orientation A noTwo)
    (data.incidence.section15MaintrComponents (A ∩ (data.incidence.section15MaintrDnPreprocess orientation A).2))
  unfold section15MaintrDnComponentStage
  rw [same.1, same.2]
  exact data.incidence.section15MaintrComponentExecute_run wf.linePathWellFormed allC _ _ _

/-- Exact original surviving carrier for the actual selected-free-UP stage. -/
theorem section15MaintrDnComponentStage_remaining :
    let actual := data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks
    actual.finalState.remaining = (data.incidence.section15MaintrDnPreprocess orientation A).2 \
      section15MaintrComponentSelectedUnion wf.linePathWellFormed allC actual.entries :=
  (data.section15MaintrDnComponentStage_fixed_trace_run wf allC orientation A noTwo extraMarks).remaining_eq_sdiff

/-- The original feedback atoms are removed in their own actual components. -/
theorem section15MaintrDnComponentStage_forest :
    (data.incidence.inducedBondMultigraph orientation
      (A ∩ (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining)).IsForest := by
  let M := data.incidence
  let initial := data.section15MaintrDnComponentInitialState wf allC orientation A noTwo
  have covered := M.section15MaintrComponentExecute_marks wf.linePathWellFormed allC
    (M.section15FeedbackVertexSet orientation A ∪ extraMarks) initial
    (A ∩ (M.section15MaintrDnPreprocess orientation A).2) Finset.inter_subset_right
  have same := M.section15MaintrDnComponentExecute_fixed_trace wf.linePathWellFormed allC
    (M.section15FeedbackVertexSet orientation A ∪ extraMarks) initial
    (M.section15MaintrComponents (A ∩ (M.section15MaintrDnPreprocess orientation A).2))
  apply M.section15_induced_forest_subset orientation (T := A \ M.section15FeedbackVertexSet orientation A) ?_
    (M.section15FeedbackVertexSet_isForest orientation A)
  intro n member
  obtain ⟨inA, remaining⟩ := Finset.mem_inter.mp member
  rw [data.section15MaintrDnComponentStage_remaining wf allC orientation A noTwo extraMarks] at remaining
  obtain ⟨before, notSelected⟩ := Finset.mem_sdiff.mp remaining
  refine Finset.mem_sdiff.mpr ⟨inA, fun marked => ?_⟩
  apply notSelected
  unfold section15MaintrDnComponentStage
  rw [same.2]
  exact covered (Finset.mem_inter.mpr
    ⟨Finset.mem_union_left _ marked, Finset.mem_inter.mpr ⟨inA, before⟩⟩)

/-- All reverse-control initial fields are derived from the actual
original preprocessing and actual componentwise selected cuts. -/
theorem section15MaintrDnComponentStage_preprocessed
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A) :
    data.incidence.toyReverse.Section15MaintrCorePreprocessed A
      (data.incidence.section15XMinus orientation A)
      (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining := by
  let M := data.incidence
  let S := (M.section15MaintrDnPreprocess orientation A).2
  let base := A ∩ S
  let stage := data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks
  have run := data.section15MaintrDnComponentStage_fixed_trace_run wf allC orientation A noTwo extraMarks
  have carrier : section15MaintrComponentCarrier (M.section15MaintrComponents base) = base :=
    M.section15MaintrComponents_cover base
  have noTop := M.section15MaintrDnPreprocess_noTop orientation A wf.linePathWellFormed wf.parentAcyclic
    allC full wf.atomsHaveTwoTopPorts w
  have noDegreeTwo : ∀ n ∈ base, M.degreeIn S n ≠ 2 := by
    intro n member
    have degrees := M.section15MaintrDnPreprocess_degrees orientation A wf.linePathWellFormed wf.parentAcyclic
      allC full wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts w member
    change M.degreeIn S n = 3 ∨ M.degreeIn S n = 4 at degrees
    omega
  have forest : (M.inducedBondMultigraph orientation
      (base \ (M.section15FeedbackVertexSet orientation A ∪ extraMarks))).IsForest := by
    apply M.section15_induced_forest_subset orientation (T := A \ M.section15FeedbackVertexSet orientation A) ?_
      (M.section15FeedbackVertexSet_isForest orientation A)
    intro n member
    obtain ⟨inBase, unmarked⟩ := Finset.mem_sdiff.mp member
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp inBase).1,
      fun marked => unmarked (Finset.mem_union_left _ marked)⟩
  have result := run.proper_degrees_noTop wf.parentAcyclic orientation
    (M.section15MaintrComponents_separated base)
    (by rw [carrier]; exact Finset.inter_subset_right)
    (by rw [carrier]; exact noTop)
    (by rw [carrier]; exact noDegreeTwo)
    (by rw [carrier]; exact forest)
  rw [carrier] at result
  have finalSubset : stage.finalState.remaining ⊆ S := run.remaining_subset
  have sameBase : base ∩ stage.finalState.remaining = stage.finalState.remaining ∩ A := by
    ext n
    simp only [base, Finset.mem_inter]
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, finalSubset h.1⟩, h.1⟩⟩
  rw [sameBase] at result
  refine ⟨?_, (M.section15MaintrDn_reverse_proper allC _ _).mpr result.1, ?_, ?_, ?_⟩
  · rw [← M.section15MaintrDn_reverse_XPlus orientation A]
    exact M.toyReverse.section15MaintrSelectedState_disjoint (M.toyReverse_bondOrientation orientation) A
  · intro n member
    rw [data.incidence.toyReverse_degreeIn allC]
    exact result.2 n member
  · rw [M.toyReverse_bondSimpleGraph]
    apply M.section15MaintrSelectedState_simple_forest orientation
    have forest := data.section15MaintrDnComponentStage_forest wf allC orientation A noTwo extraMarks
    rw [Finset.inter_comm A] at forest
    exact forest
  · intro u upper a first b second edge₁ edge₂
    rw [← M.section15MaintrDn_reverse_XPlus orientation A] at upper
    exact M.toyReverse.section15MaintrSelectedState_unique_base
      (M.toyReverse_bondOrientation orientation) (M.toyReverse_twoTopPorts wf.atomsHaveTwoBottomPorts)
      (M.toyReverse_twoBottomPorts wf.atomsHaveTwoTopPorts) w.toyReverse finalSubset upper
      (Finset.mem_inter.mp first).2 (Finset.mem_inter.mp second).2 edge₁ edge₂

/-- The source dual degree-three seed is contained in the genuine ordered
component selections; no equality with a global SELECT2 choice is used. -/
theorem section15MaintrDnComponentStage_seed :
    data.incidence.toyReverse.section15MaintrPreprocessZ
      (data.incidence.toyReverse_bondOrientation orientation) A ⊆
      section15MaintrComponentSelectedUnion (M := data.incidence) wf.linePathWellFormed allC
        (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).entries := by
  let M := data.incidence
  let base := A ∩ (M.section15MaintrDnPreprocess orientation A).2
  have run := data.section15MaintrDnComponentStage_fixed_trace_run wf allC orientation A noTwo extraMarks
  have carrier : section15MaintrComponentCarrier (M.section15MaintrComponents base) = base :=
    M.section15MaintrComponents_cover base
  have result := run.initial_degreeThree_seed (M.section15MaintrComponents_separated base)
    (by rw [carrier]; exact Finset.inter_subset_right)
  rw [carrier] at result
  intro n member
  apply result
  change n ∈ (A ∩ (data.incidence.toyReverse.section15MaintrPreprocess
    (data.incidence.toyReverse_bondOrientation orientation) A).2).filter
      (fun n => data.incidence.degreeIn (data.incidence.toyReverse.section15MaintrPreprocess
        (data.incidence.toyReverse_bondOrientation orientation) A).2 n = 3)
  simpa only [section15MaintrPreprocessZ, data.incidence.toyReverse_degreeIn allC] using member

/-- Exact exhaustion of the actual reverse-control core after the actual
original component prefix. Nonempty `XMinus` supplies the missing base atom. -/
theorem section15MaintrDnComponentStage_core_remaining
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A)
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (lower : (data.incidence.section15XMinus orientation A).Nonempty) :
    let S := (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining
    (data.incidence.toyReverse.section15MaintrCoreExecution A
      (data.incidence.section15XMinus orientation A) S).2 =
      S \ (A ∪ data.incidence.section15XMinus orientation A) := by
  let M := data.incidence
  have remaining := data.section15MaintrDnComponentStage_remaining wf allC orientation A noTwo extraMarks
  have initial := data.section15MaintrDnComponentStage_preprocessed wf allC orientation A noTwo extraMarks full w
  rw [remaining, ← M.section15MaintrDn_reverse_XPlus orientation A] at initial
  have result := M.toyReverse.section15MaintrUpCoreExecution_after_preprocess_seed_cut
    (M.toyReverse_linePath wf.linePathWellFormed) (M.toyReverse_parentAcyclic wf.parentAcyclic)
    allC full (M.toyReverse_noTwoOvSegments noTwo)
    (M.toyReverse_twoTopPorts wf.atomsHaveTwoBottomPorts) (M.toyReverse_twoBottomPorts wf.atomsHaveTwoTopPorts)
    (M.toyReverse_bondOrientation orientation) w.toyReverse
    (by rwa [M.toyReverse_bondSimpleGraph])
    (by rwa [M.section15MaintrDn_reverse_XPlus orientation A])
    (data.section15MaintrDnComponentStage_seed wf allC orientation A noTwo extraMarks) initial
  rw [M.section15MaintrDn_reverse_XPlus orientation A] at result
  change (data.incidence.toyReverse.section15MaintrCoreExecution A
    (data.incidence.section15XMinus orientation A)
    ((data.incidence.section15MaintrDnPreprocess orientation A).2 \
      section15MaintrComponentSelectedUnion (M := data.incidence) wf.linePathWellFormed allC
        (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).entries)).2 =
    ((data.incidence.section15MaintrDnPreprocess orientation A).2 \
      section15MaintrComponentSelectedUnion (M := data.incidence) wf.linePathWellFormed allC
        (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).entries) \
      (A ∪ data.incidence.section15XMinus orientation A) at result
  rw [← remaining] at result
  exact result

end
end Boltzmann.Molecule.MoleculeData
