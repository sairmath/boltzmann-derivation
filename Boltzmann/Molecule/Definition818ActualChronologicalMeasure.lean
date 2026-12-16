module

public import Boltzmann.Molecule.Definition818ActualFlatExecutionEquality

/-!
# Actual chronological execution has the component-refined source law

Definition 8.16 and the ordered induction in Proposition 8.18. The source
is the EXISTING chronological kernel of literal local coordinate updates,
not a measure defined by the claimed target identity. Reading its final
terminal tuple back to the original associated coordinates gives exactly
the independently constructed component-refined cut-tree law.

The proved lower-integral execution theorem identifies these measures;
the resulting equality also transports signed real tests. All initial
terminal tuples and all original fixed parameters are retained. No all-C,
fullness, independence or mass-one hypothesis is needed for this structural
equality. Local profiles are ordinary measurable finite profiles; no native
singular source, physical indicator or unrestricted Delta is identified.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualChronologicalMeasure

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalPrefixKernel
open ActualTerminalExecutionOrder ActualTerminalOrderedExecution
open ActualFlatExecutionEquality ActualOrderedCutEvaluator
open ActualComponentRefinedCutTree FiniteDependentUpdateIntegral
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wellFormed : data.WellFormed}
  (tree : CutTree data wellFormed) (d : ℕ)

/-- Actual local-update execution, mapped by the literal final reader,
has the already constructed normalized component-refined law. No new
source-equivalence or alignment assumption occurs. -/
theorem chronologicalKernel_map_eq_componentRefinedKernel
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence) :
    (chronologicalKernel
      (terminalConfigurationKernel tree d presentations epsilon profiles finiteProfiles)
      (terminalExecutionOrder tree) (originalFixed, initialInputs)).map
        (fun state => (terminalMeasurableEquiv tree d).symm state.2) =
      componentRefinedKernel tree d presentations positive profiles
        measurableProfiles finiteProfiles originalFixed := by
  let source := terminalConfigurationKernel tree d presentations epsilon profiles finiteProfiles
  letI : ∀ part, IsSFiniteKernel (source part) := fun part =>
    isSFiniteKernel_terminalConfigurationKernel tree d presentations epsilon profiles
      finiteProfiles part
  have reader : Measurable (fun state :
      Definition73FixedPhaseConfiguration d data.incidence ×
        ((part : TerminalComponent tree) →
          Definition73RealAssociatedVariables d (terminalData tree part).incidence) =>
      (terminalMeasurableEquiv tree d).symm state.2) :=
    (terminalMeasurableEquiv tree d).symm.measurable.comp measurable_snd
  apply Measure.ext_of_lintegral _
  intro Q measurableQ
  rw [lintegral_map measurableQ reader]
  have execution := lintegral_chronologicalKernel source (terminalExecutionOrder tree)
    (Q := fun state => Q ((terminalMeasurableEquiv tree d).symm state.2))
    (measurableQ.comp reader) (originalFixed, initialInputs)
  exact execution.trans
    ((terminalOrderedIntegral_eq_orderedCutEvaluator tree d presentations epsilon profiles
      finiteProfiles originalFixed initialInputs Q).trans
      (orderedCutEvaluator_eq_lintegral_componentRefinedKernel tree d presentations
        positive profiles measurableProfiles finiteProfiles originalFixed Q measurableQ))

/-- Signed real joint tests read the same final coordinates under literal
chronological execution. This transports the actual measure identity;
it does not infer L1 from equality of total integrals. -/
theorem integral_chronologicalKernel_eq_componentRefinedKernel
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon)
    (profiles : data.incidence.Atom → Definition73LocalPhaseTimeOutput d → ℝ≥0∞)
    (measurableProfiles : ∀ atom, Measurable (profiles atom))
    (finiteProfiles : ∀ atom point, profiles atom point ≠ ∞)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (initialInputs : (part : TerminalComponent tree) →
      Definition73RealAssociatedVariables d (terminalData tree part).incidence)
    (Q : Definition73RealAssociatedVariables d data.incidence → ℝ)
    (stronglyMeasurableQ : StronglyMeasurable Q) :
    (∫ state, Q ((terminalMeasurableEquiv tree d).symm state.2)
      ∂chronologicalKernel
        (terminalConfigurationKernel tree d presentations epsilon profiles finiteProfiles)
        (terminalExecutionOrder tree) (originalFixed, initialInputs)) =
      ∫ input, Q input ∂componentRefinedKernel tree d presentations positive profiles
        measurableProfiles finiteProfiles originalFixed := by
  rw [← chronologicalKernel_map_eq_componentRefinedKernel tree d presentations positive
    profiles measurableProfiles finiteProfiles originalFixed initialInputs]
  exact (integral_map_of_stronglyMeasurable
    ((terminalMeasurableEquiv tree d).symm.measurable.comp measurable_snd)
    stronglyMeasurableQ).symm

end
end Boltzmann.Molecule.ActualChronologicalMeasure
