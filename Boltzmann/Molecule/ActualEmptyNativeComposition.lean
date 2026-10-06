module

public import Boltzmann.Molecule.ActualEmptyFixedSource

/-!
# Literal free-before-fixed native composition for the empty selection

The FREE law is its independently defined retained kernel, not a source
image or a unit-mass convention. Actual zero atoms, inherited noEmpty and
edge arity derive its Dirac law. The surviving FIXED law is the independent
kernel identified by C2370 at the SAME actual current boundary. This is the
empty-node step for recursion on the existing actual CutTree, not tree closure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualEmptyNativeComposition

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery RetainedFixedTopDisintegration
open ActualEmptyFixedOutputEquiv ActualEmptyFixedSource ActualEmptyCutCollapse
open TerminalCutTopCoordinates TerminalCutSchedule GeneralCutOutputScheduleAlignment
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)

local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf ∅ true)

private theorem emptyFree_zero : (Free).atomCount = 0 := by
  letI : IsEmpty (Free).Atom := by
    refine ⟨fun atom => ?_⟩
    have impossible := (generalCutOutputAtomEquiv data wf ∅ true atom).property
    simp at impossible
  simpa only [Identity.card] using (Fintype.card_eq_zero (α := (Free).Atom))

/-- The actual empty-selection step includes BOTH independently defined
output laws, in literal FREE-before-FIXED order, with complete original Q. -/
theorem lintegral_retained_eq_empty_native_composition
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreTop : ∀ edge : data.incidence.Edge, edge ∈ data.incidence.fixedEndEdges →
      data.incidence.IsTopEnd edge)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule wf.linePathWellFormed
      presentations epsilon fixed) =
      ∫⁻ free, ∫⁻ next, Q (recoverOriginalCutPair data wf ∅ d (free, next))
        ∂retainedFixedTopKernel (emptyFixedSchedule data wf schedule)
          (generalCutOutputData_wellFormed data wf ∅ false).linePathWellFormed
          (emptyFixedPresentations data wf presentations) epsilon
          (outputFixedTopFromFreeState data wf ∅ false fixedAreTop fixed free)
        ∂retainedFixedTopKernel
          (generalCutOutputSchedule data wf ∅ true
            (originalRankWholeCutSchedule data wf ∅ schedule))
          (generalCutOutputData_wellFormed data wf ∅ true).linePathWellFormed
          (generalCutOutputBranchPresentationFamily data wf ∅ true
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
              wf.parentAcyclic ∅ presentations)) epsilon
          (outputFixedTopFromFreeState data wf ∅ true fixedAreTop fixed 0) := by
  rw [retainedFixedTopKernel_eq_dirac_of_zero_atoms_noEmpty
    (generalCutOutputData data wf ∅ true) (generalCutOutputData_wellFormed data wf ∅ true)
    (emptyFree_zero data wf) (generalCutOutput_noEmpty data wf noEmpty ∅ true)
    d _ _ epsilon _ (0 : Definition73AllEdgeRealAssociatedVariables d (Free)), lintegral_dirac]
  exact lintegral_retained_eq_empty_fixed data wf noEmpty fixedAreTop
    schedule presentations epsilon fixed 0 hQ

end

end Boltzmann.Molecule.ActualEmptyNativeComposition
