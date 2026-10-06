module

public import Boltzmann.Molecule.ActualNestedParameterizedStates
public import Boltzmann.Molecule.ActualCutTreeRegularContact
public import Boltzmann.Molecule.ActualNativeKeptFreeReadback
public import Boltzmann.Molecule.Definition73RegularPresentationInvariance

/-!
# Pointwise raw-state descent to the SAME actual free terminals

The finite selected F reader needs the literal terminal of a free child,
with its fixed coordinates obtained from the SAME complete raw state.
The existing first-free-state identity supplies this on every input.
Regularity is separately transported through the genuine cut and output
restriction, not through a source-AE or an inverse-restoration assertion.
No new terminal enumeration, source law, fixed fiber or analytic bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualRawTerminalFreeDescent

open Classical
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualCutTreeRegularContact
open ActualNativeKeptFreeReadback ActualNestedParameterizedStates
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates GeneralCutFreeFixedParameters
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction

noncomputable section

private theorem glue_restrict (d : ℕ) (M : RawIncidence)
    (phase : Definition73AllEdgePhaseConfiguration d M) :
    definition73GlueFixedPhase d M (definition73RestrictFixedPhase d M phase)
      (definition73RestrictStarPhase d M phase) = phase := by
  funext edge
  by_cases star : edge ∈ M.starEdges
  · exact definition73GlueFixedPhase_apply_star d M _ _ ⟨edge, star⟩
  · exact definition73GlueFixedPhase_apply_fixed d M _ _
      ⟨edge, (M.not_mem_starEdges_iff_mem_fixedEndEdges edge).mp star⟩

/-- The inherited free terminal reads exactly the child's raw state,
including its derived fixed tuple, on EVERY complete original state. -/
theorem terminalState_inl_raw
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (free : CutTree (generalCutOutputData data wf selection true)
      (generalCutOutputData_wellFormed data wf selection true))
    (fixed : CutTree (generalCutOutputData data wf selection false)
      (generalCutOutputData_wellFormed data wf selection false))
    (d : ℕ) (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (terminal : TerminalComponent free) :
    terminalState (.cut selection free fixed) d
      (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1, state.2) (Sum.inl terminal) =
      terminalState free d
        (definition73RestrictFixedPhase d (generalCutOutputData data wf selection true).incidence
          (freeReader data wf selection d state).1)
        (definition73RestrictStarPhase d (generalCutOutputData data wf selection true).incidence
          (freeReader data wf selection d state).1, (freeReader data wf selection d state).2)
        terminal := by
  have reader := firstFreeState_eq_glued data wf selection d
    (definition73RestrictFixedPhase d data.incidence state.1)
    (definition73RestrictStarPhase d data.incidence state.1, state.2)
  change freeReader data wf selection d
    (definition73GlueFixedPhase d data.incidence
      (definition73RestrictFixedPhase d data.incidence state.1)
      (definition73RestrictStarPhase d data.incidence state.1), state.2) = _ at reader
  rw [glue_restrict] at reader
  have fixed_glue (M : RawIncidence)
      (zFixed : Definition73FixedPhaseConfiguration d M)
      (zStar : Definition73StarPhaseConfiguration d M) :
      definition73RestrictFixedPhase d M (definition73GlueFixedPhase d M zFixed zStar) =
        zFixed := by
    funext edge
    exact definition73GlueFixedPhase_apply_fixed d M zFixed zStar edge
  have star_glue (M : RawIncidence)
      (zFixed : Definition73FixedPhaseConfiguration d M)
      (zStar : Definition73StarPhaseConfiguration d M) :
      definition73RestrictStarPhase d M (definition73GlueFixedPhase d M zFixed zStar) =
        zStar := by
    funext edge
    exact definition73GlueFixedPhase_apply_star d M zFixed zStar edge
  rw [terminalState_inl, reader, fixed_glue, star_glue]

/-- The SAME free reader transports arbitrary genuine original presentations
to arbitrary genuine child presentations, pointwise at the same epsilon. -/
theorem freeReader_regularContact
    (data : MoleculeData) (wf : data.WellFormed) (selection : Finset data.incidence.Atom)
    (d : ℕ) (epsilon : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (child : (generalCutOutputData data wf selection true).incidence.Definition73AtomBranchPresentationFamily)
    (regular : ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon) :
    ∀ atom, freeReader data wf selection d state ∈
      (child atom).definition73RegularContactStateSet epsilon := by
  intro atom
  let whole := generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
    wf.parentAcyclic selection presentations
  let wholeState := generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state
  let restriction := generalCutOutputRealization data wf selection true
  have contact := generalCutOriginalState_regularContact wf.linePathWellFormed
    wf.parentAcyclic selection d presentations epsilon state regular
  exact (restriction.definition73RegularContactStateSet_pullback_iff
    (child atom) (whole (restriction.atomEquiv.symm atom).val) wholeState epsilon).mpr
      (contact _)

end

end Boltzmann.Molecule.ActualRawTerminalFreeDescent
