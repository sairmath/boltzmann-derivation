module

public import Boltzmann.Molecule.ActualEmptyBottomSource
public import Boltzmann.Molecule.ActualTotalBottomComposition
public import Boltzmann.Molecule.SmallCutGeometry

/-!
# The actual retained-bottom cut step for singleton-or-zero molecules

An actual selection on at most one atom is EMPTY or TOTAL. The two proved
source formulas therefore give one uniform FREE-before-FIXED integral step,
with independently defined retained-bottom kernels on BOTH actual outputs.
The canonical schedules retain the original ranks and ordered presentations.

The supplied original bottom tuple expands to the SAME ALL-fixed tuple.
The fixed child reads its literal anchored current boundary from the actual
free STAR/time state inside the integral. Complete original Q is evaluated
only after actual two-output recovery, keeping all signed real clocks.

Both output bottom-only invariants are derived internally. The empty FREE
edge carrier uses zero atoms AND inherited noEmpty; a zero-atom molecule
with isolated empty edges is never assigned unit mass. No all-C, fullness,
positivity, source/matching identity, AE or finite-mass premise is added.
This module is a single cut step; it defines no tree or evaluator.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.SmallBottomCutStep

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchoredIntegral
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery RetainedFixedBottomDisintegration RetainedBottomStarFiber
open ActualEmptyCutCollapse ActualEmptyFixedOutputEquiv ActualEmptyBottomBoundary
open ActualEmptyBottomSource ActualTotalBottomComposition
open TerminalCutSchedule GeneralCutOutputScheduleAlignment
open scoped ENNReal

noncomputable section

/-- The actual current fixed-bottom tuple is the literal bottom subtuple
of the anchored ALL-fixed parameters, read from the SAME free raw state. -/
def outputFixedBottomFromFreeState
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    {d : ℕ} (fixed : FixedBottomPhase d data.incidence)
    (outer : Definition73AllEdgeRealAssociatedVariables d
      (generalCutOutputData data wf selection true).incidence) :
    FixedBottomPhase d (generalCutOutputData data wf selection side).incidence :=
  allFixedToFixedBottom d (generalCutOutputData data wf selection side).incidence
    (generalCutOutputFixedParameters data wf selection d side
      (generalCutAnchoredParameters data wf selection d
        (fixedBottomToAllFixed data fixedAreBottom fixed)
        (definition73RestrictStarPhase d
          (generalCutOutputData data wf selection true).incidence outer.1, outer.2)))

/-- The current-boundary reader is measurable in its actual free raw input;
neither a source identity nor a caller measurability premise is required. -/
theorem measurable_outputFixedBottomFromFreeState
    (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    {d : ℕ} (fixed : FixedBottomPhase d data.incidence) :
    Measurable (outputFixedBottomFromFreeState data wf selection side fixedAreBottom fixed) :=
  (measurable_allFixedToFixedBottom d (generalCutOutputData data wf selection side).incidence).comp
    ((measurable_generalCutOutputFixedParameters data wf selection d side).comp
      ((measurable_generalCutAnchoredParameters data wf selection d
        (fixedBottomToAllFixed data fixedAreBottom fixed)).comp
          (((measurable_definition73RestrictStarPhase d
            (generalCutOutputData data wf selection true).incidence).comp measurable_fst).prodMk
              measurable_snd)))

private theorem emptyFree_isEmpty_edges
    (data : MoleculeData) (wf : data.WellFormed)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) :
    IsEmpty (generalCutOutputData data wf ∅ true).incidence.Edge := by
  letI : IsEmpty (generalCutOutputData data wf ∅ true).incidence.Atom := by
    refine ⟨fun atom => ?_⟩
    have impossible := (generalCutOutputAtomEquiv data wf ∅ true atom).property
    simp at impossible
  have zero : (generalCutOutputData data wf ∅ true).incidence.atomCount = 0 := by
    simpa only [Identity.card] using
      (Fintype.card_eq_zero (α := (generalCutOutputData data wf ∅ true).incidence.Atom))
  exact isEmpty_edges_of_zero_atoms_noEmpty
    (generalCutOutputData data wf ∅ true) (generalCutOutputData_wellFormed data wf ∅ true)
    zero (generalCutOutput_noEmpty data wf noEmpty ∅ true)

/-- The actual EMPTY/TOTAL alternatives preserve bottom-only fixed ends on
BOTH outputs. No child orientation or boundary matching is assumed. -/
theorem output_fixedEndsAreBottom
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (selection : Finset data.incidence.Atom) (side : Bool)
    (edge : (generalCutOutputData data wf selection side).incidence.Edge)
    (fixed : edge ∈ (generalCutOutputData data wf selection side).incidence.fixedEndEdges) :
    (generalCutOutputData data wf selection side).incidence.IsBottomEnd edge := by
  rcases SmallCutGeometry.selection_empty_or_total data small selection with empty | total
  · subst selection
    cases side with
    | false => exact emptyFixed_fixedEndsAreBottom data wf noEmpty fixedAreBottom edge fixed
    | true =>
        letI := emptyFree_isEmpty_edges data wf noEmpty
        exact isEmptyElim edge
  · subst selection
    cases side with
    | false =>
        letI := totalFixed_isEmpty_edges data wf
        exact isEmptyElim edge
    | true => exact totalFree_fixedEndsAreBottom data wf fixedAreBottom edge fixed

/-- The two independent actual output sources reproduce the complete
original retained-bottom source at EVERY supplied current fixed tuple.
The inner fixed boundary is evaluated at the SAME outer free state. -/
theorem lintegral_retainedBottom_eq_native_cut
    (data : MoleculeData) (wf : data.WellFormed)
    (small : data.incidence.atomCount ≤ 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (fixedAreBottom : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsBottomEnd edge)
    (schedule : data.incidence.Definition73AtomLinearization)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (selection : Finset data.incidence.Atom)
    {d : ℕ} (epsilon : ℝ) (fixed : FixedBottomPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedBottomKernel schedule presentations epsilon fixed) =
      ∫⁻ free, ∫⁻ next, Q (recoverOriginalCutPair data wf selection d (free, next))
        ∂retainedFixedBottomKernel
          (generalCutOutputSchedule data wf selection false
            (originalRankWholeCutSchedule data wf selection schedule))
          (generalCutOutputBranchPresentationFamily data wf selection false
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
              wf.parentAcyclic selection presentations)) epsilon
          (allFixedToFixedBottom d (generalCutOutputData data wf selection false).incidence
            (generalCutOutputFixedParameters data wf selection d false
              (generalCutAnchoredParameters data wf selection d
                (fixedBottomToAllFixed data fixedAreBottom fixed)
                (definition73RestrictStarPhase d
                  (generalCutOutputData data wf selection true).incidence free.1, free.2))))
        ∂retainedFixedBottomKernel
          (generalCutOutputSchedule data wf selection true
            (originalRankWholeCutSchedule data wf selection schedule))
          (generalCutOutputBranchPresentationFamily data wf selection true
            (generalCutOriginalBranchPresentationFamily wf.linePathWellFormed
              wf.parentAcyclic selection presentations)) epsilon
          (allFixedToFixedBottom d (generalCutOutputData data wf selection true).incidence
            (generalCutOutputFixedParameters data wf selection d true
              (generalCutAnchoredParameters data wf selection d
                (fixedBottomToAllFixed data fixedAreBottom fixed) 0))) := by
  rcases SmallCutGeometry.selection_empty_or_total data small selection with empty | total
  · subst selection
    simpa only [emptyFixedSchedule, emptyFixedPresentations] using
      (lintegral_retainedBottom_eq_empty_native_composition data wf noEmpty fixedAreBottom
        schedule presentations epsilon fixed hQ)
  · subst selection
    unfold allFixedToFixedBottom
    exact lintegral_retained_eq_total_native_composition data wf fixedAreBottom
      schedule presentations epsilon fixed hQ

end

end Boltzmann.Molecule.SmallBottomCutStep
