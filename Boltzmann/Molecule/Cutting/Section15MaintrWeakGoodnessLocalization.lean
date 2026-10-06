module

public import Boltzmann.Molecule.Cutting.Section15MaintrCoreShapesPairs
public import Boltzmann.Molecule.Cutting.Section15MaintrUpCountsCore
public import Boltzmann.Molecule.Cutting.ToyRefinementEntries

/-!
# Original locations of the MAINTRUP core's thirty-three B pieces

Source: arXiv:2408.07818v3, Definition 15.9(2)--(4) and Proposition
15.10(2), printed pages 184--185. The actual componentwise SELECT2 choices
remove every supplied mark of the surviving original base. The core's
unsplit upper pair is thirty-three A, so a thirty-three B refinement can
only be a greedy base refinement. Its original atoms therefore belong to
`A \\ extraMarks`. No physical goodness, output correspondence or final
count is assumed. The extra marks are not yet identified with physical Y1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable {M : RawIncidence}

/-- A literal B refinement of a single source core step lies in the
current original base; in particular it is never the unsplit upper pair. -/
theorem Section15MaintrCoreStep.thirtyThreeB_in_base
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T : Finset M.Atom}
    (w : M.Section15TransversalWitness A) {op : ToyMainAction M}
    (step : M.Section15MaintrUpCoreStep orientation A S op T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
    {entry : UpState M × Finset M.Atom}
    (member : entry ∈ op.entries ⟨S, ∅, ∅⟩)
    (shape : M.PieceIsThirtyThreeB entry.1.remaining entry.2) :
    entry.2 ⊆ S ∩ A := by
  obtain ⟨B, _, _, cut⟩ := M.toyRefinementEntries_position
    (⟨S, ∅, ∅⟩ : UpState M) op.refinement op.refinement_subset
    step.refinement_pairwise entry member
  have inside : entry.2 ⊆ op.atoms := cut.trans Finset.sdiff_subset
  have pairA {n p : M.Atom} (equal : op = .upperPair n p) :=
    (equal ▸ step).upperPair_thirtyThreeA path acyclic allC noTwo top bottom
      orientation w seedGone noTop
  cases step with
  | @upperSingle n _ _ _ =>
      have small := Finset.card_le_card inside
      have two := M.card_eq_two_of_pieceIsThirtyThree shape.1
      simp only [ToyMainAction.atoms, Finset.card_singleton] at small
      omega
  | @upperPair n p _ _ _ _ _ =>
      have equal : entry = (⟨S, ∅, ∅⟩, {n,p}) := by
        simpa only [ToyMainAction.entries, ToyMainAction.refinement,
          toyRefinementEntries, List.mem_cons, List.not_mem_nil, or_false] using member
      subst entry
      exact False.elim (shape.2 (pairA rfl))
  | repair _ legal => exact inside.trans legal.atoms_subset
  | @finalSingle n _ _ _ _ =>
      have small := Finset.card_le_card inside
      have two := M.card_eq_two_of_pieceIsThirtyThree shape.1
      simp only [ToyMainAction.atoms, Finset.card_singleton] at small
      omega

/-- Mark exclusion propagates along the actual chronological run;
the conclusion refers to every original recorded refinement position. -/
theorem Section15MaintrCoreRun.thirtyThreeB_unmarked
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (noTwo : M.NoTwoOvSegments)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts)
    (orientation : M.BondOrientationWellFormed) {A S T marks : Finset M.Atom}
    (w : M.Section15TransversalWitness A)
    {steps : List (Finset M.Atom × ToyMainAction M)}
    (run : M.Section15MaintrUpCoreRun orientation A S steps T)
    (seedGone : Disjoint S (M.section15XPlusZero orientation A))
    (noTop : M.NoCTopFixedEndIn S (S ∩ M.section15XPlus orientation A))
    (unmarked : S ∩ A ⊆ A \ marks) :
    ∀ entry ∈ section15MaintrCoreRefinements steps,
      M.PieceIsThirtyThreeB entry.1.remaining entry.2 → entry.2 ⊆ A \ marks := by
  induction run with
  | nil => simp [section15MaintrCoreRefinements]
  | cons step tail ih =>
      intro entry member shape
      rcases List.mem_append.mp member with first | later
      · exact (step.thirtyThreeB_in_base path acyclic allC noTwo top bottom orientation w
          seedGone noTop first shape).trans unmarked
      · apply ih _ (step.noTop path acyclic allC
          (M.section15MaintrCore_noReverse orientation top bottom w) noTop) _ entry later shape
        · rw [step.remaining_eq]
          exact seedGone.mono_left Finset.sdiff_subset
        · rw [step.remaining_eq]
          intro n member
          exact unmarked (Finset.mem_inter.mpr
            ⟨Finset.sdiff_subset (Finset.mem_inter.mp member).1, (Finset.mem_inter.mp member).2⟩)

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The actual componentwise prefix removes every supplied marked atom
of the original base, not merely the feedback seed. -/
theorem section15MaintrComponentStage_base_unmarked
    (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    (A : Finset data.incidence.Atom) (noTwo : data.incidence.NoTwoOvSegments)
    (extraMarks : Finset data.incidence.Atom) :
    (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState.remaining ∩ A ⊆
      A \ extraMarks := by
  let M := data.incidence
  let state := data.section15MaintrComponentInitialState wf allC orientation A noTwo
  have covered := M.section15MaintrComponentExecute_marks wf.linePathWellFormed allC
    (M.section15FeedbackVertexSet orientation A ∪ extraMarks) state
    (A ∩ (M.section15MaintrPreprocess orientation A).2) Finset.inter_subset_right
  intro n member
  obtain ⟨remaining, inA⟩ := Finset.mem_inter.mp member
  rw [data.section15MaintrComponentStage_remaining] at remaining
  obtain ⟨before, notSelected⟩ := Finset.mem_sdiff.mp remaining
  refine Finset.mem_sdiff.mpr ⟨inA, fun marked => ?_⟩
  exact notSelected (covered (Finset.mem_inter.mpr
    ⟨Finset.mem_union_right _ marked, Finset.mem_inter.mpr ⟨inA, before⟩⟩))

/-- Source-derived localization for the chosen core after the literal
preprocessing and componentwise SELECT2/free-cut/DOWN prefix. -/
theorem section15MaintrUpCore_thirtyThreeB_unmarked
    (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
    (orientation : data.incidence.BondOrientationWellFormed)
    {A : Finset data.incidence.Atom} (w : data.incidence.Section15TransversalWitness A)
    (full : data.incidence.IsFull) (noTwo : data.incidence.NoTwoOvSegments)
    (extraMarks : Finset data.incidence.Atom) :
    let state := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState
    ∀ entry ∈ section15MaintrCoreRefinements
      (data.incidence.section15MaintrCoreExecution A (data.incidence.section15XPlus orientation A)
        state.remaining).1,
      data.incidence.PieceIsThirtyThreeB entry.1.remaining entry.2 → entry.2 ⊆ A \ extraMarks := by
  let state := (data.section15MaintrComponentStage wf allC orientation A noTwo extraMarks).finalState
  exact (data.incidence.section15MaintrCoreExecution_spec A
    (data.incidence.section15XPlus orientation A) state.remaining).1.thirtyThreeB_unmarked
      wf.linePathWellFormed wf.parentAcyclic allC noTwo wf.atomsHaveTwoTopPorts
      wf.atomsHaveTwoBottomPorts orientation w
      (data.section15MaintrCore_initial_seedGone wf allC orientation noTwo extraMarks)
      (data.section15MaintrCore_initial_upper_noTop wf allC orientation w full noTwo extraMarks)
      (data.section15MaintrComponentStage_base_unmarked wf allC orientation A noTwo extraMarks)

end
end Boltzmann.Molecule.MoleculeData
