module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnComponentCounts

/-!
# Actual MAINTRDN component UP output shapes

Source: arXiv:2408.07818v3, dual Definition 15.9 Option 2(2) and
Proposition 15.10, page 184. The auxiliary trace is used only for its
saved states and selections. Every predicate here is tested on the
literal actual original-data UP outputs. No native component or physical
goodness classification is inferred from these atom-shape predicates.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A literal selected free branch followed by actual UP has the
source elementary shapes and cannot produce thirty-three B or forty-four. -/
theorem Section15MaintrComponentSelection.cutUp_shapes
    {M : RawIncidence} (entry : M.Section15MaintrComponentSelection)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (noTwo : entry.carrier.incidence.NoTwoOvSegments)
    (noTop : M.NoCTopFixedEndIn entry.before entry.component) :
    ∀ output ∈ (entry.cutUp path allC).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  let B := entry.selected path allC
  let inside : B ⊆ entry.before := (entry.selected_subset path allC).trans Finset.inter_subset_left
  let free := M.section15Select2Macro entry.before entry.stateMap entry.wellFormed B
  let freeWF := M.section15Select2Macro_wellFormed entry.before entry.stateMap entry.wellFormed B
  let freeC := M.section15Select2Macro_isCMolecule entry.before entry.stateMap path allC
    entry.wellFormed B inside
  have freeTop : free.incidence.NoCTopFixedEnd := by
    intro p _ side
    rw [← free.incidence.portForm_univ]
    exact M.section15Trans_actual_noFixedSide path allC free
      (M.section15Select2MacroMap entry.before entry.stateMap path allC entry.wellFormed B inside)
      .top (fun p member side => noTop p (entry.selected_subset path allC member) (allC _) side)
      p side
  have freeNoTwo := M.section15Select2Macro_noTwoOvSegments entry.before entry.stateMap allC
    entry.wellFormed B noTwo
  have shapes := (free.section15ActualSweep_up_spec freeWF freeC freeNoTwo freeTop).1
  dsimp only [Section15MaintrComponentSelection.cutUp]
  split_ifs with empty
  · simp
  · exact shapes

/-- Actual output shape transport along the componentwise execution;
the source port invariant is derived on every later saved carrier. -/
theorem Section15MaintrComponentRun.up_actual_shapes
    {M : RawIncidence} {path : M.LinePathWellFormed} {allC : M.IsCMolecule}
    (acyclic : M.ParentAcyclic)
    {marks : Finset M.Atom} {state fin : M.Section15MaintrComponentState}
    {components : List (Finset M.Atom)} {entries : List M.Section15MaintrComponentSelection}
    {outputs residuals : List MoleculeData}
    (run : M.Section15MaintrComponentRun path allC marks state components entries outputs residuals fin)
    (separated : components.Pairwise M.Section15MaintrComponentSeparated)
    (inside : section15MaintrComponentCarrier components ⊆ state.remaining)
    (noTop : M.NoCTopFixedEndIn state.remaining (section15MaintrComponentCarrier components)) :
    ∀ output ∈ entries.flatMap (fun entry => (entry.cutUp path allC).outputs),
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
    have firstTop : M.NoCTopFixedEndIn state.remaining entry.component := by
      rw [intact]
      exact noTop.mono (by intro n member; simp [member])
    have first := entry.cutUp_shapes path allC state.noTwo firstTop
    have outside : ∀ n ∈ D, n ∉ B := fun n member chosen =>
      Finset.disjoint_left.mp separate.1 (selectedC chosen) member
    have nextInside : D ⊆ (state.advance path allC C marks).remaining :=
      fun n member => Finset.mem_sdiff.mpr ⟨Dinside member, outside n member⟩
    have same : D \ B = D := by
      ext n
      simp only [Finset.mem_sdiff]
      exact ⟨And.left, fun member => ⟨member, outside n member⟩⟩
    have nextTop : M.NoCTopFixedEndIn (state.advance path allC C marks).remaining D := by
      have result := M.section15Trans_noTop_cut_set path acyclic allC Dinside
        (noTop.mono (by intro n member; simp [D, member])) (C := B)
        (fun a chosen q member edge =>
          separate.2 a (selectedC chosen) q (Finset.mem_sdiff.mp member).1 (Or.inl edge))
      rwa [same] at result
    have last := ih (List.pairwise_cons.mp separated).2 nextInside nextTop
    intro output member
    rw [List.flatMap_cons] at member
    rcases List.mem_append.mp member with member | member
    · exact first output member
    · exact last output member


end
end Boltzmann.Molecule.RawIncidence
