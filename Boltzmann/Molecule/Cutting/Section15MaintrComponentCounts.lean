module

public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCountsRank
public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCore
public import Boltzmann.Molecule.Cutting.Section15MaintrPreprocessRank
public import Boltzmann.Molecule.Cutting.Section15MaintrPreprocessBoundary

/-!
# Section 15: the selected-union bound for actual componentwise SELECT2

Locked source: arXiv:2408.07818v3, Proposition 15.10 proof, page 185.
The selected set is the literal union of the choices in the actual ordered
componentwise execution. Rank additivity uses original bond identities.
Earlier cuts leave the degrees of untouched components unchanged, so the
degree-three seed counts sum to the original preprocessing seed, not an
unrelated collection of current degrees. Extra marks remain a supplied
set, not an identification with the source's physical Y1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem counts_head_separated {M : RawIncidence}
    {C : Finset M.Atom} {rest : List (Finset M.Atom)}
    (separated : (C :: rest).Pairwise M.Section15MaintrComponentSeparated) :
    M.Section15MaintrComponentSeparated C (section15MaintrComponentCarrier rest) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro n first second
    obtain ⟨D, member, inD⟩ := (mem_section15MaintrComponentCarrier rest n).mp second
    exact Finset.disjoint_left.mp ((List.pairwise_cons.mp separated).1 D member).1 first inD
  · intro a first b second edge
    obtain ⟨D, member, inD⟩ := (mem_section15MaintrComponentCarrier rest b).mp second
    exact ((List.pairwise_cons.mp separated).1 D member).2 a first b inD edge

/-- The paper's constant 10 applies to the literal union of the actual
componentwise choices; all initial current-state degree and rank terms
refer to that same run's original component carrier. -/
theorem Section15MaintrComponentRun.selectedUnion_card_le
    {M : RawIncidence} {path : M.LinePathWellFormed} {allC : M.IsCMolecule}
    (orientation : M.BondOrientationWellFormed)
    {marks : Finset M.Atom} {state fin : M.Section15MaintrComponentState}
    {components : List (Finset M.Atom)} {entries : List M.Section15MaintrComponentSelection}
    {outputs residuals : List MoleculeData}
    (run : M.Section15MaintrComponentRun path allC marks state components entries outputs residuals fin)
    (separated : components.Pairwise M.Section15MaintrComponentSeparated)
    (inside : section15MaintrComponentCarrier components ⊆ state.remaining) :
    ((section15MaintrComponentSelectedUnion path allC entries).card : ℤ) ≤
      10 * (((marks ∩ section15MaintrComponentCarrier components).card : ℤ) +
        (((section15MaintrComponentCarrier components).filter
          (fun n => M.degreeIn state.remaining n = 3)).card : ℤ) +
        M.recollisionNumber orientation (section15MaintrComponentCarrier components)) := by
  induction run with
  | nil =>
    simp only [section15MaintrComponentSelectedUnion, List.foldr_nil,
      section15MaintrComponentCarrier_nil, Finset.inter_empty, Finset.filter_empty,
      Finset.card_empty, Nat.cast_zero, zero_add]
    exact mul_nonneg (by omega) (M.recollisionNumber_nonneg orientation ∅)
  | @cons state C rest entries outputs residuals fin tail ih =>
    let entry := state.selection C marks
    let selected := entry.selected path allC
    let D := section15MaintrComponentCarrier rest
    have separatedCD := counts_head_separated separated
    have carrier : section15MaintrComponentCarrier (C :: rest) = C ∪ D :=
      section15MaintrComponentCarrier_cons C rest
    have Cinside : C ⊆ state.remaining := fun n hn => inside (by rw [carrier]; exact Finset.mem_union_left _ hn)
    have Dinside : D ⊆ state.remaining := fun n hn => inside (by rw [carrier]; exact Finset.mem_union_right _ hn)
    have intact : entry.component = C := Finset.inter_eq_right.mpr Cinside
    have selectedC : selected ⊆ C := by
      simpa only [← intact] using entry.selected_subset path allC
    have nextInside : D ⊆ (state.advance path allC C marks).remaining := by
      intro n member
      refine Finset.mem_sdiff.mpr ⟨Dinside member, fun chosen => ?_⟩
      exact Finset.disjoint_left.mp separatedCD.1 (selectedC chosen) member
    have degreeD : ∀ n ∈ D, M.degreeIn (state.advance path allC C marks).remaining n =
        M.degreeIn state.remaining n := by
      intro n member
      exact M.toy_degree_cut_of_not_adjacent path allC (nextInside member)
        (fun a chosen => separatedCD.2 a (selectedC chosen) n member)
    have seedD : D.filter (fun n => M.degreeIn (state.advance path allC C marks).remaining n = 3) =
        D.filter (fun n => M.degreeIn state.remaining n = 3) := by
      apply Finset.filter_congr
      intro n member
      rw [degreeD n member]
    have localBound := M.section15Select2MacroOriginalOutput_card_le entry.before entry.stateMap
      path allC entry.wellFormed entry.component Finset.inter_subset_left orientation
      (marks ∩ entry.component) Finset.inter_subset_right
    have seedC : (entry.component.filter fun n => M.pieceDegree entry.before entry.component n = 3) =
        C.filter (fun n => M.degreeIn state.remaining n = 3) := by
      rw [← intact]
      apply Finset.filter_congr
      intro n member
      rw [M.pieceDegree_eq_degreeIn path (M.isRegular_of_isCMolecule allC) member]
      rfl
    change (selected.card : ℤ) ≤ 10 * (((marks ∩ entry.component).card : ℤ) +
      ((entry.component.filter fun n => M.pieceDegree entry.before entry.component n = 3).card : ℤ) +
      M.recollisionNumber orientation entry.component) at localBound
    rw [seedC, intact] at localBound
    have tailBound := ih (List.pairwise_cons.mp separated).2 nextInside
    change ((section15MaintrComponentSelectedUnion path allC entries).card : ℤ) ≤
      10 * (((marks ∩ D).card : ℤ) +
        ((D.filter fun n => M.degreeIn (state.advance path allC C marks).remaining n = 3).card : ℤ) +
        M.recollisionNumber orientation D) at tailBound
    rw [seedD] at tailBound
    have marked : (marks ∩ (C ∪ D)).card = (marks ∩ C).card + (marks ∩ D).card := by
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
      exact separatedCD.1.mono Finset.inter_subset_right Finset.inter_subset_right
    have seeds : ((C ∪ D).filter fun n => M.degreeIn state.remaining n = 3).card =
        (C.filter fun n => M.degreeIn state.remaining n = 3).card +
        (D.filter fun n => M.degreeIn state.remaining n = 3).card := by
      rw [Finset.filter_union, Finset.card_union_of_disjoint]
      exact separatedCD.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have ranks := M.section15MaintrComponentCounts_rank_add orientation separatedCD
    have unionBound : ((selected ∪ section15MaintrComponentSelectedUnion path allC entries).card : ℤ) ≤
        (selected.card : ℤ) + (section15MaintrComponentSelectedUnion path allC entries).card := by
      exact_mod_cast Finset.card_union_le selected (section15MaintrComponentSelectedUnion path allC entries)
    change ((selected ∪ section15MaintrComponentSelectedUnion path allC entries).card : ℤ) ≤ _
    rw [carrier, marked]
    rw [seeds]
    dsimp only [D] at localBound tailBound marked unionBound ⊢
    rw [ranks]
    push_cast
    omega

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
  (noTwo : data.incidence.NoTwoOvSegments) (extraMarks : Finset data.incidence.Atom)

/-- Original seed/rank bound on the actual componentwise selected union.
`extraMarks` is not assumed to be the physical weak-degeneracy set Y1. -/
theorem section15MaintrComponentCounts_selected_le_seed_rank :
    ((section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
      (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).entries).card : ℤ) ≤
      10 * (((data.incidence.section15MaintrPreprocessZ orientation A).card : ℤ) +
        (extraMarks.card : ℤ) + 2 * data.incidence.recollisionNumber orientation A) := by
  let M := data.incidence
  let base := A ∩ (M.section15MaintrPreprocess orientation A).2
  have run := data.section15MaintrComponentStage_run wf allC orientation A noTwo extraMarks
  have carrier : section15MaintrComponentCarrier (M.section15MaintrComponents base) = base :=
    M.section15MaintrComponents_cover base
  have bound := run.selectedUnion_card_le orientation (M.section15MaintrComponents_separated base)
    (by rw [carrier]; exact Finset.inter_subset_right)
  rw [carrier] at bound
  have marked : (((M.section15FeedbackVertexSet orientation A ∪ extraMarks) ∩ base).card : ℤ) ≤
      M.recollisionNumber orientation A + (extraMarks.card : ℤ) := by
    have first := Finset.card_le_card
      (Finset.inter_subset_left : (M.section15FeedbackVertexSet orientation A ∪ extraMarks) ∩ base ⊆ _)
    have second := Finset.card_union_le (M.section15FeedbackVertexSet orientation A) extraMarks
    have feedback := M.section15FeedbackVertexSet_card_le orientation A
    omega
  have rank := M.section15RecollisionNumber_mono orientation (Finset.inter_subset_left : base ⊆ A)
  change (_ : ℤ) ≤ 10 * (_ + ((M.section15MaintrPreprocessZ orientation A).card : ℤ) +
    M.recollisionNumber orientation base) at bound
  dsimp only [M, base] at marked rank bound
  omega

/-- The displayed intermediate page-185 bound, obtained for the literal
componentwise run using the proved preprocessing degree-three estimate. -/
theorem section15MaintrComponentCounts_selected_le_preprocess
    (full : data.incidence.IsFull) :
    ((section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
      (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).entries).card : ℤ) ≤
      10 * (4 * ((data.incidence.section15MaintrPreprocessZ0 orientation A).card : ℤ) +
        4 * ((data.incidence.section15XPlusZero orientation A).card : ℤ) +
        (extraMarks.card : ℤ) + 2 * data.incidence.recollisionNumber orientation A) := by
  have bound := data.section15MaintrComponentCounts_selected_le_seed_rank wf allC orientation A noTwo extraMarks
  have seed := data.incidence.section15MaintrPreprocessZ_card_le wf.linePathWellFormed
    wf.parentAcyclic allC full wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation A
  omega

/-- The original relaxed constant `2 * 10^2` in the paper, with genuine
preprocessing and componentwise selected atoms. No final size estimate is an input. -/
theorem section15MaintrComponentCounts_selected_le_two_hundred
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A) :
    ((section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
      (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).entries).card : ℤ) ≤
      2 * 10 ^ 2 * (data.incidence.recollisionNumber orientation A +
        (extraMarks.card : ℤ) + ((data.incidence.section15XPlusZero orientation A).card : ℤ)) := by
  have bound := data.section15MaintrComponentCounts_selected_le_preprocess wf allC orientation A noTwo extraMarks full
  have cleanup := data.incidence.section15MaintrPreprocessZ0_card_le wf.linePathWellFormed
    wf.parentAcyclic allC full wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts orientation w
  have rank := data.incidence.recollisionNumber_nonneg orientation A
  norm_num
  omega

end
end Boltzmann.Molecule.MoleculeData
