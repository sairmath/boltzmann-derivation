module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnComponentShapes

/-!
# MAINTRDN actual phase-(2) output shapes and original four budget

Source: arXiv:2408.07818v3, the dual of Proposition 15.10 proof, page 184.
Only the original-data componentwise UP output list is counted. Its exact
four budget is the number of supplied original marks plus the original
integer recollision rank. The original feedback set is constructed.
Extra marks are not identified here with physical Y1; no native component
count or physical-goodness conclusion follows from these atom shapes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed) {A : Finset data.incidence.Atom}
  (noTwo : data.incidence.NoTwoOvSegments) (extraMarks : Finset data.incidence.Atom)
  (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A)

include full w

/-- All actual phase-(2) outputs are elementary and neither B nor 44. -/
theorem section15MaintrDnComponentStage_actual_shapes :
    ∀ output ∈ (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).outputs,
      output.incidence.PieceIsElementary Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∧
      ¬ output.incidence.PieceIsFortyFour Finset.univ Finset.univ := by
  let M := data.incidence
  let base := A ∩ (M.section15MaintrDnPreprocess orientation A).2
  have carrier : section15MaintrComponentCarrier (M.section15MaintrComponents base) = base :=
    M.section15MaintrComponents_cover base
  have result := (data.section15MaintrDnComponentStage_fixed_trace_run
    wf allC orientation A noTwo extraMarks).up_actual_shapes wf.parentAcyclic
    (M.section15MaintrComponents_separated base)
    (by rw [carrier]; exact Finset.inter_subset_right)
    (by
      rw [carrier]
      exact M.section15MaintrDnPreprocess_noTop orientation A wf.linePathWellFormed
        wf.parentAcyclic allC full wf.atomsHaveTwoTopPorts w)
  have outputs := (M.section15MaintrDnComponentExecute_outputs wf.linePathWellFormed allC
    (M.section15FeedbackVertexSet orientation A ∪ extraMarks)
    (data.section15MaintrDnComponentInitialState wf allC orientation A noTwo)
    (M.section15MaintrComponents base)).1
  change (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).outputs = _ at outputs
  rw [outputs]
  exact result

/-- Exact literal UP-list four count, bounded by original marks and rank. -/
theorem section15MaintrDnComponentStage_four_le_marks_rank :
    (section15ActualOutputCount (fun R => R.PieceIsFour Finset.univ Finset.univ)
      (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).outputs : ℤ) ≤
        (extraMarks.card : ℤ) + data.incidence.recollisionNumber orientation A := by
  let M := data.incidence
  let base := A ∩ (M.section15MaintrDnPreprocess orientation A).2
  have run := data.section15MaintrDnComponentStage_fixed_trace_run wf allC orientation A noTwo extraMarks
  have carrier : section15MaintrComponentCarrier (M.section15MaintrComponents base) = base :=
    M.section15MaintrComponents_cover base
  have count := run.up_four_le_marks wf.parentAcyclic orientation
    (M.section15MaintrComponents_separated base) (by rw [carrier]; exact Finset.inter_subset_right)
    (by
      rw [carrier]
      exact M.section15MaintrDnPreprocess_noTop orientation A wf.linePathWellFormed
        wf.parentAcyclic allC full wf.atomsHaveTwoTopPorts w)
  rw [carrier] at count
  have outputs := (M.section15MaintrDnComponentExecute_outputs wf.linePathWellFormed allC
    (M.section15FeedbackVertexSet orientation A ∪ extraMarks)
    (data.section15MaintrDnComponentInitialState wf allC orientation A noTwo)
    (M.section15MaintrComponents base)).1
  change (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).outputs = _ at outputs
  rw [outputs]
  have first := Finset.card_le_card
    (Finset.inter_subset_left : (M.section15FeedbackVertexSet orientation A ∪ extraMarks) ∩ base ⊆ _)
  have second := Finset.card_union_le (M.section15FeedbackVertexSet orientation A) extraMarks
  have feedback := M.section15FeedbackVertexSet_card_le orientation A
  dsimp only [M, base, section15MaintrDnComponentStage] at count first second feedback ⊢
  omega

end
end Boltzmann.Molecule.MoleculeData
