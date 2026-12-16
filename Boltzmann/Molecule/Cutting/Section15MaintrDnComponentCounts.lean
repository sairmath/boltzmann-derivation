module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnComponentCore
public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCountsFour

/-!
# MAINTRDN's actual componentwise UP four budget

Source: arXiv:2408.07818v3, the dual of Proposition 15.10, pages 184--185.
The actual original-data free UP branches are counted, not the auxiliary
DOWN outputs of the shared fixed-state trace. The full-component injection
uses the original selected atom decoder and original marked seeds.
Different original components have disjoint marks. Extra marks remain
generic, not an assumed physical weak-degeneracy set.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Actual output-list four count for a single component SELECT2/free-cut/UP.
The empty-selection branch performs no physical cut and contributes zero. -/
theorem Section15MaintrComponentSelection.cutUp_four_le
    {M : RawIncidence} (entry : M.Section15MaintrComponentSelection)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed)
    (noTwo : entry.carrier.incidence.NoTwoOvSegments)
    (noTop : M.NoCTopFixedEndIn entry.before entry.component) :
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (entry.cutUp path allC).outputs ≤ (entry.marks ∩ entry.component).card := by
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
  have four := (free.section15ActualSweep_up_spec freeWF freeC freeNoTwo freeTop).2
  have budget := entry.free_full_components_le path allC orientation
  have bound := four.trans budget
  dsimp only [Section15MaintrComponentSelection.cutUp]
  split_ifs with empty
  · simp [section15ActualOutputCount]
  · exact bound

/-- Sum over the actual ordered componentwise physical cuts. The original
marks on different requested components are disjoint, and every later
component inherits its true current no-top condition. -/
theorem Section15MaintrComponentRun.up_four_le_marks
    {M : RawIncidence} {path : M.LinePathWellFormed} {allC : M.IsCMolecule}
    (acyclic : M.ParentAcyclic) (orientation : M.BondOrientationWellFormed)
    {marks : Finset M.Atom} {state fin : M.Section15MaintrComponentState}
    {components : List (Finset M.Atom)} {entries : List M.Section15MaintrComponentSelection}
    {outputs residuals : List MoleculeData}
    (run : M.Section15MaintrComponentRun path allC marks state components entries outputs residuals fin)
    (separated : components.Pairwise M.Section15MaintrComponentSeparated)
    (inside : section15MaintrComponentCarrier components ⊆ state.remaining)
    (noTop : M.NoCTopFixedEndIn state.remaining (section15MaintrComponentCarrier components)) :
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (entries.flatMap (fun entry => (entry.cutUp path allC).outputs)) ≤
      (marks ∩ section15MaintrComponentCarrier components).card := by
  induction run with
  | nil => simp [section15ActualOutputCount]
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
    have first := entry.cutUp_four_le path allC orientation state.noTwo firstTop
    change section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (entry.cutUp path allC).outputs ≤ (marks ∩ entry.component).card at first
    rw [intact] at first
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
    have marked : (marks ∩ (C ∪ D)).card = (marks ∩ C).card + (marks ∩ D).card := by
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
      exact separate.1.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [List.flatMap_cons, section15ActualOutputCount_append, section15MaintrComponentCarrier_cons]
    change _ ≤ (marks ∩ (C ∪ D)).card
    rw [marked]
    exact Nat.add_le_add first last


end
end Boltzmann.Molecule.RawIncidence
