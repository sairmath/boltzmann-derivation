module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCountsFour

/-!
# Actual shapes of componentwise SELECT2/free-cut/DOWN

Locked source: arXiv:2408.07818v3, Definition 15.9 Option 2(2),
Proposition 15.10, page 184. The no-bottom condition is propagated across
the literal separated original components. The already proved DOWN
theorem is then applied to each actual selected free branch. These are
atom-shape statements and do not classify native empty-edge components.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A literal selected free branch followed by actual DOWN has the
source elementary shapes and cannot produce thirty-three B or forty-four. -/
theorem Section15MaintrComponentSelection.cutDown_shapes
    {M : RawIncidence} (entry : M.Section15MaintrComponentSelection)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (noTwo : entry.carrier.incidence.NoTwoOvSegments)
    (noBottom : M.NoCBottomFixedEndIn entry.before entry.component) :
    ∀ output ∈ (entry.cutDown path allC).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  let B := entry.selected path allC
  let inside : B ⊆ entry.before := (entry.selected_subset path allC).trans Finset.inter_subset_left
  let free := M.section15Select2Macro entry.before entry.stateMap entry.wellFormed B
  let freeWF := M.section15Select2Macro_wellFormed entry.before entry.stateMap entry.wellFormed B
  let freeC := M.section15Select2Macro_isCMolecule entry.before entry.stateMap path allC
    entry.wellFormed B inside
  have freeBottom : free.incidence.NoCBottomFixedEndIn Finset.univ Finset.univ := by
    intro p _ _ side
    exact M.section15Trans_actual_noFixedSide path allC free
      (M.section15Select2MacroMap entry.before entry.stateMap path allC entry.wellFormed B inside)
      .bottom (fun p member bottom => noBottom p (entry.selected_subset path allC member) (allC _) bottom)
      p side
  have freeNoTwo := M.section15Select2Macro_noTwoOvSegments entry.before entry.stateMap allC
    entry.wellFormed B noTwo
  have shapes := (free.section15ActualSweep_down_spec freeWF freeC freeNoTwo freeBottom).1
  unfold Section15MaintrComponentSelection.cutDown
  split_ifs with empty
  · simp
  · exact shapes

/-- Actual output shape transport along the componentwise execution;
the source port invariant is derived on every later saved carrier. -/
theorem Section15MaintrComponentRun.actual_shapes
    {M : RawIncidence} {path : M.LinePathWellFormed} {allC : M.IsCMolecule}
    (acyclic : M.ParentAcyclic)
    {marks : Finset M.Atom} {state fin : M.Section15MaintrComponentState}
    {components : List (Finset M.Atom)} {entries : List M.Section15MaintrComponentSelection}
    {outputs residuals : List MoleculeData}
    (run : M.Section15MaintrComponentRun path allC marks state components entries outputs residuals fin)
    (separated : components.Pairwise M.Section15MaintrComponentSeparated)
    (inside : section15MaintrComponentCarrier components ⊆ state.remaining)
    (noBottom : M.NoCBottomFixedEndIn state.remaining (section15MaintrComponentCarrier components)) :
    ∀ output ∈ outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  induction run with
  | nil => simp
  | @cons state C rest entries outputs residuals fin tail ih =>
    let entry := state.selection C marks
    let B := entry.selected path allC
    let D := section15MaintrComponentCarrier rest
    have Cinside : C ⊆ state.remaining := fun n member => inside (by simp [member])
    have Dinside : D ⊆ state.remaining := fun n member => inside (by simp [D, member])
    have intact : entry.component = C := Finset.inter_eq_right.mpr Cinside
    have selectedC : B ⊆ C := by simpa only [← intact] using entry.selected_subset path allC
    have separate : M.Section15MaintrComponentSeparated C D := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro n first second
        obtain ⟨E, member, inE⟩ := (mem_section15MaintrComponentCarrier rest n).mp second
        exact Finset.disjoint_left.mp ((List.pairwise_cons.mp separated).1 E member).1 first inE
      · intro a first b second edge
        obtain ⟨E, member, inE⟩ := (mem_section15MaintrComponentCarrier rest b).mp second
        exact ((List.pairwise_cons.mp separated).1 E member).2 a first b inE edge
    have firstBottom : M.NoCBottomFixedEndIn state.remaining entry.component := by
      rw [intact]
      exact noBottom.mono (by intro n member; simp [member])
    have first := entry.cutDown_shapes path allC state.noTwo firstBottom
    have outside : ∀ n ∈ D, n ∉ B := fun n member chosen =>
      Finset.disjoint_left.mp separate.1 (selectedC chosen) member
    have nextInside : D ⊆ (state.advance path allC C marks).remaining :=
      fun n member => Finset.mem_sdiff.mpr ⟨Dinside member, outside n member⟩
    have same : D \ B = D := by
      ext n
      simp only [Finset.mem_sdiff]
      exact ⟨And.left, fun member => ⟨member, outside n member⟩⟩
    have nextBottom : M.NoCBottomFixedEndIn (state.advance path allC C marks).remaining D := by
      have result := M.section15Trans_noBottom_cut_set path acyclic allC Dinside
        (noBottom.mono (by intro n member; simp [D, member])) (C := B)
        (fun a chosen q member edge =>
          separate.2 a (selectedC chosen) q (Finset.mem_sdiff.mp member).1 (Or.inr edge))
      rwa [same] at result
    have last := ih (List.pairwise_cons.mp separated).2 nextInside nextBottom
    intro output member
    rcases List.mem_append.mp member with member | member
    · exact first output member
    · exact last output member

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section

/-- The exact phase-(2) output list has the source elementary/no-B/no-44
classification, with fixed-end hypotheses derived from actual preprocessing. -/
theorem section15MaintrComponentStage_actual_shapes
    (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed) {A : Finset data.incidence.Atom}
    (noTwo : data.incidence.NoTwoOvSegments) (extraMarks : Finset data.incidence.Atom)
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A) :
    ∀ output ∈ (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  let M := data.incidence
  let base := A ∩ (M.section15MaintrPreprocess orientation A).2
  have carrier : section15MaintrComponentCarrier (M.section15MaintrComponents base) = base :=
    M.section15MaintrComponents_cover base
  exact (data.section15MaintrComponentStage_run wf allC orientation A noTwo extraMarks).actual_shapes
    wf.parentAcyclic (M.section15MaintrComponents_separated base)
    (by rw [carrier]; exact Finset.inter_subset_right)
    (by rw [carrier]; exact M.section15MaintrPreprocess_noBottom wf.linePathWellFormed
          wf.parentAcyclic allC full wf.atomsHaveTwoBottomPorts orientation w)

end
end Boltzmann.Molecule.MoleculeData
