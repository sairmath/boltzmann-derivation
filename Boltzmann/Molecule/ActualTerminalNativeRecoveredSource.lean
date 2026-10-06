module

public import Boltzmann.Molecule.Definition814TerminalNativeCutMeasure
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# Recovering the actual source from independent native terminal outputs

The existing native cut composition is independently defined from the two
retained-top laws. Its complete recovered raw-state pushforward is the
original retained law at EVERY supplied fixed tuple. The proof uses the
actual source-image theorem and the pointwise cut-pair left inverse, not
support, measure normalization, or an assumed conditional source equation.
This permits substitution at a singular current copied boundary. The
terminal singleton/all-C/top-fixed scope is unchanged. All empty coordinates,
signed clocks and infinite nonnegative tests are retained.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalNativeRecoveredSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open GeneralCutOutputKernelComposition GeneralCutRawStateRecovery
open RetainedFixedTopDisintegration TerminalNativeCutKernel TerminalNativeCutMeasure
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)

include allC

/-- The SAME complete original test, recovered from independently integrated
native outputs, at the exact supplied fixed tuple. No fullness is required. -/
theorem lintegral_recovered_terminalNativeCut
    {d : ℕ} (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule wf.linePathWellFormed
      presentations epsilon fixed) =
    ∫⁻ pair, Q (recoverOriginalCutPair data wf {schedule.atomAt last} d pair)
      ∂terminalNativeCutKernel data wf schedule last hlast fixedAreTop
        presentations epsilon fixed := by
  let selection : Finset data.incidence.Atom := {schedule.atomAt last}
  let reader := generalCutJointOutputState (d := d) data wf selection ∘
    generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection
  have hreader : Measurable reader :=
    (measurable_generalCutJointOutputState data wf selection).comp
      (measurable_generalCutOriginalState wf.linePathWellFormed
        wf.parentAcyclic selection d)
  rw [← retainedFixedTopKernel_map_terminalNativeCut data wf schedule last hlast
    fixedAreTop presentations allC epsilon fixed]
  apply Eq.symm
  refine (lintegral_map
    (hQ.comp (measurable_recoverOriginalCutPair data wf selection d)) hreader).trans ?_
  apply lintegral_congr
  intro state
  exact congrArg Q (recoverOriginalCutPair_read data wf selection d state)

/-- The positive native composition recovers the original retained measure,
not just its support or its compact continuous test values. -/
theorem map_recover_terminalNativeCut
    {d : ℕ} (epsilon : ℝ) (fixed : FixedTopPhase d data.incidence) :
    (terminalNativeCutKernel data wf schedule last hlast fixedAreTop
      presentations epsilon fixed).map
        (recoverOriginalCutPair data wf {schedule.atomAt last} d) =
    retainedFixedTopKernel schedule wf.linePathWellFormed presentations epsilon fixed := by
  apply Measure.ext_of_lintegral
  intro Q hQ
  rw [lintegral_map hQ (measurable_recoverOriginalCutPair data wf {schedule.atomAt last} d)]
  exact (lintegral_recovered_terminalNativeCut data wf schedule last hlast
    fixedAreTop presentations allC epsilon fixed hQ).symm

end
end Boltzmann.Molecule.ActualTerminalNativeRecoveredSource
