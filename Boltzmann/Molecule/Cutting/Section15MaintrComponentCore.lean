module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentActual
public import Boltzmann.Molecule.Cutting.Section15MaintrComponentInvariant

/-!
# Section 15: literal componentwise selection initializes the actual core

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(1)--(4).
The core invariant is derived for the actual componentwise selected union,
not imported from a different global SELECT2 choice. The original feedback
set is constructed. Extra marks are not identified with the source's Y1.
No quantitative/goodness conclusion or Proposition 15.10 is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The genuine current component list has no cross-component original bond. -/
theorem section15MaintrComponents_separated (M : RawIncidence) (base : Finset M.Atom) :
    (M.section15MaintrComponents base).Pairwise M.Section15MaintrComponentSeparated := by
  apply List.pairwise_of_coe_toFinset_pairwise
  · intro C first D second distinct
    have first' := List.mem_toFinset.mp first
    have second' := List.mem_toFinset.mp second
    exact ⟨M.section15MaintrComponents_disjoint first' second' distinct,
      fun a inC b inD => M.section15MaintrComponents_no_bond first' second' distinct inC inD⟩
  · exact M.section15MaintrComponents_nodup base

/-- Every original degree-three seed is selected in its own component.
Earlier nonadjacent selected cuts leave its original current degree intact. -/
theorem Section15MaintrComponentRun.initial_degreeThree_seed
    {M : RawIncidence} {path : M.LinePathWellFormed} {allC : M.IsCMolecule}
    {marks : Finset M.Atom} {state fin : M.Section15MaintrComponentState}
    {components : List (Finset M.Atom)} {entries : List M.Section15MaintrComponentSelection}
    {outputs residuals : List MoleculeData}
    (run : M.Section15MaintrComponentRun path allC marks state components entries outputs residuals fin)
    (separated : components.Pairwise M.Section15MaintrComponentSeparated)
    (inside : section15MaintrComponentCarrier components ⊆ state.remaining) :
    (section15MaintrComponentCarrier components).filter (fun n => M.degreeIn state.remaining n = 3) ⊆
      section15MaintrComponentSelectedUnion path allC entries := by
  induction run with
  | nil => simp
  | @cons state C rest entries outputs residuals fin tail ih =>
    let entry := state.selection C marks
    let selected := entry.selected path allC
    have Cinside : C ⊆ state.remaining := fun n hn => inside (by simp [hn])
    have intact : entry.component = C := Finset.inter_eq_right.mpr Cinside
    have selectedC : selected ⊆ C := by
      simpa only [← intact] using entry.selected_subset path allC
    have notSelected : ∀ D ∈ rest, ∀ n ∈ D, n ∉ selected := by
      intro D member n inD chosen
      exact Finset.disjoint_left.mp ((List.pairwise_cons.mp separated).1 D member).1
        (selectedC chosen) inD
    have nextInside : section15MaintrComponentCarrier rest ⊆
        (state.advance path allC C marks).remaining := by
      intro n member
      obtain ⟨D, listed, inD⟩ := (mem_section15MaintrComponentCarrier rest n).mp member
      exact Finset.mem_sdiff.mpr
        ⟨inside (by simp only [section15MaintrComponentCarrier_cons]; exact Finset.mem_union_right _ member),
          notSelected D listed n inD⟩
    intro n member
    obtain ⟨inCarrier, degree⟩ := Finset.mem_filter.mp member
    rw [section15MaintrComponentCarrier_cons] at inCarrier
    rcases Finset.mem_union.mp inCarrier with first | later
    · apply Finset.mem_union_left
      exact entry.degreeThree_seed path allC (Finset.mem_filter.mpr ⟨intact.symm ▸ first, degree⟩)
    · apply Finset.mem_union_right
      apply ih (List.pairwise_cons.mp separated).2 nextInside
      refine Finset.mem_filter.mpr ⟨later, ?_⟩
      have same : M.degreeIn (state.advance path allC C marks).remaining n =
          M.degreeIn state.remaining n := by
        apply M.toy_degree_cut_of_not_adjacent path allC (nextInside later)
        intro a chosen edge
        obtain ⟨D, listed, inD⟩ := (mem_section15MaintrComponentCarrier rest n).mp later
        exact ((List.pairwise_cons.mp separated).1 D listed).2 a (selectedC chosen) n inD edge
      exact same.trans degree

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed)
  (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)
  (extraMarks : Finset data.incidence.Atom)

/-- The whole-current-state core invariant for the literal componentwise
source prefix. No final properness, degree or forest field is an assumption. -/
theorem section15MaintrComponentStage_preprocessed
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A) :
    data.incidence.Section15MaintrCorePreprocessed A (data.incidence.section15XPlus orientation A)
      (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining := by
  let M := data.incidence
  let S := (M.section15MaintrPreprocess orientation A).2
  let base := A ∩ S
  let state := data.section15MaintrComponentInitialState wf allC orientation A noTwo
  let stage := data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks
  have run := data.section15MaintrComponentStage_run wf allC orientation A noTwo extraMarks
  have carrier : section15MaintrComponentCarrier (M.section15MaintrComponents base) = base :=
    M.section15MaintrComponents_cover base
  have noBottom : M.NoCBottomFixedEndIn S base :=
    M.section15MaintrPreprocess_noBottom wf.linePathWellFormed wf.parentAcyclic allC full
      wf.atomsHaveTwoBottomPorts orientation w
  have noDegreeTwo : ∀ n ∈ base, M.degreeIn S n ≠ 2 := by
    intro n member
    have degrees := M.section15MaintrPreprocess_degrees wf.linePathWellFormed wf.parentAcyclic
      allC full wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w member
    change M.degreeIn S n = 3 ∨ M.degreeIn S n = 4 at degrees
    omega
  have forest : (M.inducedBondMultigraph orientation
      (base \ (M.section15FeedbackVertexSet orientation A ∪ extraMarks))).IsForest := by
    apply M.section15_induced_forest_subset orientation
      (T := A \ M.section15FeedbackVertexSet orientation A) ?_
      (M.section15FeedbackVertexSet_isForest orientation A)
    intro n member
    obtain ⟨inBase, unmarked⟩ := Finset.mem_sdiff.mp member
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp inBase).1,
      fun marked => unmarked (Finset.mem_union_left _ marked)⟩
  have result := run.proper_degrees wf.parentAcyclic orientation
    (M.section15MaintrComponents_separated base)
    (by rw [carrier]; exact Finset.inter_subset_right)
    (by rw [carrier]; exact noBottom)
    (by rw [carrier]; exact noDegreeTwo)
    (by rw [carrier]; exact forest)
  rw [carrier] at result
  have finalSubset : stage.finalState.remaining ⊆ S := run.remaining_subset
  have sameBase : base ∩ stage.finalState.remaining = stage.finalState.remaining ∩ A := by
    ext n
    simp only [base, Finset.mem_inter]
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, finalSubset h.1⟩, h.1⟩⟩
  rw [sameBase] at result
  refine ⟨M.section15MaintrSelectedState_disjoint orientation A, result.1, result.2, ?_, ?_⟩
  · apply M.section15MaintrSelectedState_simple_forest orientation
    have result := data.section15MaintrComponentStage_forest wf allC orientation A noTwo extraMarks
    rw [Finset.inter_comm A] at result
    exact result
  · intro u upper a first b second edge₁ edge₂
    exact M.section15MaintrSelectedState_unique_base orientation wf.atomsHaveTwoTopPorts
      wf.atomsHaveTwoBottomPorts w finalSubset upper (Finset.mem_inter.mp first).2
      (Finset.mem_inter.mp second).2 edge₁ edge₂

/-- Original preprocessing Z, not a replacement seed, is removed by the
actual ordered componentwise selections. -/
theorem section15MaintrComponentStage_seed :
    data.incidence.section15MaintrPreprocessZ orientation A ⊆
      section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
        (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).entries := by
  let M := data.incidence
  let base := A ∩ (M.section15MaintrPreprocess orientation A).2
  have run := data.section15MaintrComponentStage_run wf allC orientation A noTwo extraMarks
  have carrier : section15MaintrComponentCarrier (M.section15MaintrComponents base) = base :=
    M.section15MaintrComponents_cover base
  have result := run.initial_degreeThree_seed (M.section15MaintrComponents_separated base)
    (by rw [carrier]; exact Finset.inter_subset_right)
  rw [carrier] at result
  exact result

/-- The actual maximal central run following the literal componentwise
prefix exhausts the central source region. Completion is a conclusion. -/
theorem section15MaintrComponentStage_core_remaining
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A)
    (connected : (data.incidence.bondSimpleGraph A).Preconnected)
    (upper : (data.incidence.section15XPlus orientation A).Nonempty) :
    let S := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining
    (data.incidence.section15MaintrCoreExecution A (data.incidence.section15XPlus orientation A) S).2 =
      S \ (A ∪ data.incidence.section15XPlus orientation A) := by
  have remaining := data.section15MaintrComponentStage_remaining wf allC orientation A noTwo extraMarks
  have preprocessed := data.section15MaintrComponentStage_preprocessed
    wf allC orientation A noTwo extraMarks full w
  rw [remaining] at preprocessed
  have result := data.incidence.section15MaintrUpCoreExecution_after_preprocess_seed_cut
    wf.linePathWellFormed wf.parentAcyclic allC full noTwo wf.atomsHaveTwoTopPorts
    wf.atomsHaveTwoBottomPorts orientation w connected upper
    (data.section15MaintrComponentStage_seed wf allC orientation A noTwo extraMarks) preprocessed
  simpa only [← remaining] using result

end
end Boltzmann.Molecule.MoleculeData
