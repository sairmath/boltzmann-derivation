module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCountsFree
public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCounts
public import Boltzmann.Molecule.Cutting.Section15TransCentralActual

/-!
# Section 15: actual componentwise DOWN four-output budget

Locked source: arXiv:2408.07818v3, Proposition 15.10 proof, page 184.
Each full component of an actual selected free branch contains an original
marked atom. The existing DOWN theorem bounds actual four-shaped outputs
by those full atom components. Distinct original base components have
disjoint marks, so summation gives the printed `rho(A) + |extraMarks|`
budget for Option 2(2). Extra marks are not identified with physical Y1;
this is an actual-output shape count, not native good/bad classification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The genuine selected free output's full atom components inject into
the original marks of this component, through its actual atom decoder. -/
theorem Section15MaintrComponentSelection.free_full_components_le
    {M : RawIncidence} (entry : M.Section15MaintrComponentSelection)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed) :
    let F := (M.section15Select2Macro entry.before entry.stateMap entry.wellFormed
      (entry.selected path allC)).incidence
    (Finset.univ.filter (fun c : F.BondComponent Finset.univ =>
      ∀ a ∈ F.toyBondComponentAtoms Finset.univ c, F.degreeIn Finset.univ a = 4)).card ≤
      (entry.marks ∩ entry.component).card := by
  let inside := (entry.selected_subset path allC).trans Finset.inter_subset_left
  have bound := ((M.section15Select2Macro entry.before entry.stateMap entry.wellFormed
    (entry.selected path allC)).incidence).section15Maintr_full_component_count_le_marks
    (M.section15Select2MacroSelection entry.before entry.stateMap path allC entry.wellFormed
      (entry.selected path allC) inside (entry.marks ∩ entry.component))
    (entry.free_seed_connected path allC orientation)
  rw [M.section15Select2MacroSelection_card entry.before entry.stateMap path allC entry.wellFormed
    (entry.selected path allC) inside _ (entry.marks_seed path allC)] at bound
  exact bound

/-- Actual output-list four count for a single component SELECT2/free-cut/DOWN.
The empty-selection branch performs no physical cut and contributes zero. -/
theorem Section15MaintrComponentSelection.cutDown_four_le
    {M : RawIncidence} (entry : M.Section15MaintrComponentSelection)
    (path : M.LinePathWellFormed) (allC : M.IsCMolecule)
    (orientation : M.BondOrientationWellFormed)
    (noTwo : entry.carrier.incidence.NoTwoOvSegments)
    (noBottom : M.NoCBottomFixedEndIn entry.before entry.component) :
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (entry.cutDown path allC).outputs ≤ (entry.marks ∩ entry.component).card := by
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
  have four := (free.section15ActualSweep_down_spec freeWF freeC freeNoTwo freeBottom).2
  have budget := entry.free_full_components_le path allC orientation
  have bound := four.trans budget
  unfold Section15MaintrComponentSelection.cutDown
  split_ifs with empty
  · simp [section15ActualOutputCount]
  · exact bound

/-- Sum over the actual ordered componentwise physical cuts. The original
marks on different requested components are disjoint, and every later
component inherits its true current no-bottom condition. -/
theorem Section15MaintrComponentRun.four_le_marks
    {M : RawIncidence} {path : M.LinePathWellFormed} {allC : M.IsCMolecule}
    (acyclic : M.ParentAcyclic) (orientation : M.BondOrientationWellFormed)
    {marks : Finset M.Atom} {state fin : M.Section15MaintrComponentState}
    {components : List (Finset M.Atom)} {entries : List M.Section15MaintrComponentSelection}
    {outputs residuals : List MoleculeData}
    (run : M.Section15MaintrComponentRun path allC marks state components entries outputs residuals fin)
    (separated : components.Pairwise M.Section15MaintrComponentSeparated)
    (inside : section15MaintrComponentCarrier components ⊆ state.remaining)
    (noBottom : M.NoCBottomFixedEndIn state.remaining (section15MaintrComponentCarrier components)) :
    section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ) outputs ≤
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
    have firstBottom : M.NoCBottomFixedEndIn state.remaining entry.component := by
      rw [intact]
      exact noBottom.mono (by intro n member; simp [member])
    have first := entry.cutDown_four_le path allC orientation state.noTwo firstBottom
    change section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (entry.cutDown path allC).outputs ≤ (marks ∩ entry.component).card at first
    rw [intact] at first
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
    have marked : (marks ∩ (C ∪ D)).card = (marks ∩ C).card + (marks ∩ D).card := by
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
      exact separate.1.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [section15ActualOutputCount_append, section15MaintrComponentCarrier_cons]
    change _ ≤ (marks ∩ (C ∪ D)).card
    rw [marked]
    exact Nat.add_le_add first last

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The source phase-(2) four-shaped-output budget, for the exact saved
states and actual DOWN outputs of the literal componentwise algorithm.
No physical weak-degeneracy identification of `extraMarks` is assumed. -/
theorem section15MaintrComponentCounts_four_le_marks_rank
    (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed) {A : Finset data.incidence.Atom}
    (noTwo : data.incidence.NoTwoOvSegments) (extraMarks : Finset data.incidence.Atom)
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A) :
    (section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).outputs : ℤ) ≤
        (extraMarks.card : ℤ) + data.incidence.recollisionNumber orientation A := by
  let M := data.incidence
  let base := A ∩ (M.section15MaintrPreprocess orientation A).2
  have run := data.section15MaintrComponentStage_run wf allC orientation A noTwo extraMarks
  have carrier : section15MaintrComponentCarrier (M.section15MaintrComponents base) = base :=
    M.section15MaintrComponents_cover base
  have count := run.four_le_marks wf.parentAcyclic orientation
    (M.section15MaintrComponents_separated base) (by rw [carrier]; exact Finset.inter_subset_right)
    (by rw [carrier]; exact M.section15MaintrPreprocess_noBottom wf.linePathWellFormed
          wf.parentAcyclic allC full wf.atomsHaveTwoBottomPorts orientation w)
  rw [carrier] at count
  have first := Finset.card_le_card
    (Finset.inter_subset_left : (M.section15FeedbackVertexSet orientation A ∪ extraMarks) ∩ base ⊆ _)
  have second := Finset.card_union_le (M.section15FeedbackVertexSet orientation A) extraMarks
  have feedback := M.section15FeedbackVertexSet_card_le orientation A
  dsimp only [M, base] at count first second feedback
  omega

end
end Boltzmann.Molecule.MoleculeData
