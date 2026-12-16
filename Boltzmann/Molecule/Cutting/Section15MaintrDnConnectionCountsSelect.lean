module

public import Boltzmann.Molecule.Cutting.Section15MaintrDnComponentCore
public import Boltzmann.Molecule.Cutting.Section15MaintrComponentCounts

/-!
# Exact original selected-union size for MAINTRDN

Source: arXiv:2408.07818v3, dual of the page-185 proof of (15.8).
The same original componentwise SELECT2 choices and saved fixed states
are counted. Only the control degree-two cleanup is reversed. No equality
of independently chosen SELECT2 outputs, final size bound, or physical Y1
is supplied as a premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable
variable (M : RawIncidence) (orientation : M.BondOrientationWellFormed) (A : Finset M.Atom)

/-- The exact original-current degree-three seed after lower preprocessing. -/
def section15MaintrDnPreprocessZ : Finset M.Atom :=
  (A ∩ (M.section15MaintrDnPreprocess orientation A).2).filter
    (fun n => M.degreeIn (M.section15MaintrDnPreprocess orientation A).2 n = 3)

/-- Reversing control preserves every degree-three seed identity. -/
theorem section15MaintrDnPreprocessZ_reverse (allC : M.IsCMolecule) :
    M.toyReverse.section15MaintrPreprocessZ (M.toyReverse_bondOrientation orientation) A =
      M.section15MaintrDnPreprocessZ orientation A := by
  simp only [section15MaintrPreprocessZ, section15MaintrDnPreprocessZ,
    section15MaintrDnPreprocess, M.toyReverse_degreeIn allC]

/-- Original lower-seed and cleanup sizes bound the actual degree-three seed. -/
theorem section15MaintrDnPreprocessZ_card_le
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (allC : M.IsCMolecule) (full : M.IsFull)
    (top : M.AtomsHaveTwoTopPorts) (bottom : M.AtomsHaveTwoBottomPorts) :
    (M.section15MaintrDnPreprocessZ orientation A).card ≤
      4 * ((M.section15MaintrDnPreprocessZ0 orientation A).card +
        (M.section15XMinusZero orientation A).card) := by
  have bound := M.toyReverse.section15MaintrPreprocessZ_card_le
    (M.toyReverse_linePath path) (M.toyReverse_parentAcyclic acyclic) allC full
    (M.toyReverse_twoTopPorts bottom) (M.toyReverse_twoBottomPorts top)
    (M.toyReverse_bondOrientation orientation) A
  rw [M.section15MaintrDnPreprocessZ_reverse orientation A allC,
    M.section15Reverse_XPlusZero orientation A] at bound
  exact bound

end
end Boltzmann.Molecule.RawIncidence

namespace Boltzmann.Molecule.MoleculeData
open RawIncidence
noncomputable section
attribute [local instance] Classical.propDecidable

variable (data : MoleculeData) (wf : data.WellFormed) (allC : data.IsCMolecule)
  (orientation : data.incidence.BondOrientationWellFormed) (A : Finset data.incidence.Atom)
  (noTwo : data.incidence.NoTwoOvSegments) (extraMarks : Finset data.incidence.Atom)

/-- The original constant ten applies to the literal selected union of
the same actual componentwise UP stage, with its original seed and rank. -/
theorem section15MaintrDnComponentCounts_selected_le_seed_rank :
    ((section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
      (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).entries).card : ℤ) ≤
      10 * (((data.incidence.section15MaintrDnPreprocessZ orientation A).card : ℤ) +
        (extraMarks.card : ℤ) + 2 * data.incidence.recollisionNumber orientation A) := by
  let M := data.incidence
  let base := A ∩ (M.section15MaintrDnPreprocess orientation A).2
  have run := data.section15MaintrDnComponentStage_fixed_trace_run wf allC orientation A noTwo extraMarks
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
  change (_ : ℤ) ≤ 10 * (_ + ((M.section15MaintrDnPreprocessZ orientation A).card : ℤ) +
    M.recollisionNumber orientation base) at bound
  dsimp only [M, base] at marked rank bound
  omega

/-- The displayed `2 * 10^2` relaxation holds for the actual original
selected atoms; its original lower seed is not replaced by a reverse choice. -/
theorem section15MaintrDnComponentCounts_selected_le_two_hundred
    (full : data.incidence.IsFull) (w : data.incidence.Section15TransversalWitness A) :
    ((section15MaintrComponentSelectedUnion wf.linePathWellFormed allC
      (data.section15MaintrDnComponentStage wf allC orientation A noTwo extraMarks).entries).card : ℤ) ≤
      2 * 10 ^ 2 * (data.incidence.recollisionNumber orientation A +
        (extraMarks.card : ℤ) + ((data.incidence.section15XMinusZero orientation A).card : ℤ)) := by
  have bound := data.section15MaintrDnComponentCounts_selected_le_seed_rank wf allC orientation A noTwo extraMarks
  have seed := data.incidence.section15MaintrDnPreprocessZ_card_le orientation A wf.linePathWellFormed
    wf.parentAcyclic allC full wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts
  have cleanup := data.incidence.section15MaintrDnPreprocessZ0_card_le orientation A wf.linePathWellFormed
    wf.parentAcyclic allC full wf.atomsHaveTwoTopPorts wf.atomsHaveTwoBottomPorts w
  have rank := data.incidence.recollisionNumber_nonneg orientation A
  norm_num
  omega

end
end Boltzmann.Molecule.MoleculeData
