module

public import Boltzmann.Estimates.Section14NextCutNativePhysicalIntegral

/-!
# Canonical original all-fixed source to the actual next native cut

Specialize the complete native source to the literal schedule and
presentations used in the independently defined original first-R
allFixedKernel. Its unchanged SAME-Q fiber formula supplies the LHS;
no new source law or kernel compatibility input is assumed. This is
used by the original weighted second-cut source for physical14.28,
Proposition6.1 and Theorem1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14CanonicalNextCutNativeSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchorFree
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalCutSchedule
open TerminalFreeFixedBoundary TerminalFreeBackwardKernel
open TerminalFreeLineEmbedding TerminalFixedLineEmbedding
open Section14FirstCutAllFixedSource Section14NextCutAllFixedSource
open Section14NextCutNativePhysicalIntegral Section14NextCutFreeNativeInput GeneralCutRawStateRecovery
open scoped ENNReal ProbabilityTheory

noncomputable section

private abbrev firstR (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount) :=
  generalCutOutputData data wf {schedule.atomAt last} false

private abbrev firstRWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount) :=
  generalCutOutputData_wellFormed data wf {schedule.atomAt last} false

private abbrev nextRWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount) :=
  generalCutOutputData_wellFormed (firstR data wf schedule last) (firstRWf data wf schedule last)
    {(nextSchedule).atomAt nextLast} false

private abbrev nextFreeWf (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (nextSchedule : (firstR data wf schedule last).incidence.Definition73AtomLinearization)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount) :=
  generalCutOutputData_wellFormed (firstR data wf schedule last) (firstRWf data wf schedule last)
    {(nextSchedule).atomAt nextLast} true

/-- The canonical original all-fixed kernel uses precisely the actual
second-cut source, preserving the SAME supplied tuple and complete Q. -/
theorem all_fixed_native_next_source
    (data : MoleculeData) (wf : data.WellFormed)
    (schedule : data.incidence.Definition73AtomLinearization) (last : Fin data.incidence.atomCount)
    (hlast : last.val + 1 = data.incidence.atomCount)
    (fixedAreTop : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
    (rootPresentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (nextLast : Fin (firstR data wf schedule last).incidence.atomCount)
    (nextTerminal : nextLast.val + 1 = (firstR data wf schedule last).incidence.atomCount)
    (selectedC : (firstR data wf schedule last).incidence.atomKind
      ((terminalOutputSchedule data wf schedule last false).atomAt nextLast) = .C)
    {d : ℕ}
    {epsilon : ℝ} (he : 0 < epsilon) (root : Definition73FixedPhaseConfiguration d (firstR data wf schedule last).incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d (firstR data wf schedule last).incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state
      ∂allFixedKernel data wf schedule last hlast fixedAreTop rootPresentations epsilon root) =
      ∫⁻ free, ∫⁻ remainder,
        Q (recoverOriginalCutPair (firstR data wf schedule last) (firstRWf data wf schedule last) ({((terminalOutputSchedule data wf schedule last false)).atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d (free, remainder))
        ∂nextAllFixedKernel data wf schedule last hlast fixedAreTop (terminalOutputSchedule data wf schedule last false) nextLast nextTerminal selectedC (terminalFixedPresentations data wf schedule last rootPresentations) epsilon
          (fun edge => generalCutFixedPhaseFromFree (firstR data wf schedule last) (firstRWf data wf schedule last) ({((terminalOutputSchedule data wf schedule last false)).atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) d
            root
            (definition73RestrictStarPhase d ((MoleculeData.incidence (generalCutOutputData (firstR data wf schedule last) (firstRWf data wf schedule last) ({((terminalOutputSchedule data wf schedule last false)).atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) true))) free.1)
            (generalCutOutputFixedEdge (firstR data wf schedule last) (firstRWf data wf schedule last) ({((terminalOutputSchedule data wf schedule last false)).atomAt nextLast} : Finset (firstR data wf schedule last).incidence.Atom) false edge))
        ∂retainedFixedTopKernel (terminalOutputSchedule (firstR data wf schedule last) (firstRWf data wf schedule last) (terminalOutputSchedule data wf schedule last false) nextLast true) (MoleculeData.WellFormed.linePathWellFormed (nextFreeWf data wf schedule last (terminalOutputSchedule data wf schedule last false) nextLast)) (terminalFreePresentations (firstR data wf schedule last) (firstRWf data wf schedule last) (terminalOutputSchedule data wf schedule last false) nextLast (terminalFixedPresentations data wf schedule last rootPresentations)) epsilon
          (terminalFreeFixedTop (firstR data wf schedule last) (firstRWf data wf schedule last) (terminalOutputSchedule data wf schedule last false) nextLast nextTerminal (sourceFixedTopInput data wf schedule last root)) := by
  have original := all_fixed_remainder_source_lintegral data wf schedule last hlast fixedAreTop
    rootPresentations epsilon root hQ
  exact original.trans (next_cut_native_physical_integral data wf schedule last (terminalOutputSchedule data wf schedule last false) nextLast
    hlast fixedAreTop nextTerminal selectedC (terminalFixedPresentations data wf schedule last rootPresentations) he root hQ)

end
end Boltzmann.Molecule.Section14CanonicalNextCutNativeSource
