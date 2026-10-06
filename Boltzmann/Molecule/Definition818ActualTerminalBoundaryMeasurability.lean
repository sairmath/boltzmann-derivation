module

public import Boltzmann.Molecule.Definition818ActualTerminalBoundaryCausality

/-!
# Joint measurability of the actual terminal fixed tuples

Formalization of the copied-parameter dependency in Definition 8.16
and Remark 8.17, locked arXiv:2408.07818v3, printed page 74.

The exact existing terminalFixedParameters recursion is jointly measurable
in the original fixed tuple and ALL actual terminal associated inputs.
At each fixed child the same entire free tuple is reconstructed with the
actual inverse child chart; its actual anchored fixed tuple is then used.
No new reader, independent boundary, measurable-source hypothesis, or
applied measure is introduced. Isolated empty-edge components remain.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalBoundaryMeasurability

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualComponentProfileDensity GeneralCutFreeFixedParameters
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutAnchoredIntegral
open MoleculeData.GeneralCutOrderedCoordinates

noncomputable section

/-- The complete actual terminal boundary family is jointly measurable
without any kind, fullness, fixed-orientation, dimension or epsilon premise. -/
theorem measurable_terminalFixedParameters
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) :
    Measurable (fun input : Definition73FixedPhaseConfiguration d data.incidence ×
        ((terminal : TerminalComponent tree) →
          Definition73RealAssociatedVariables d (terminalData tree terminal).incidence) =>
      terminalFixedParameters tree d input.1 input.2) := by
  induction tree with
  | leaf data wellFormed =>
      apply measurable_pi_lambda
      intro component
      exact (measurable_fixedRestriction data wellFormed d component).comp measurable_fst
  | @cut data wellFormed selection free fixed ihFree ihFixed =>
      let Input := Definition73FixedPhaseConfiguration d data.incidence ×
        ((terminal : TerminalComponent (.cut selection free fixed)) →
          Definition73RealAssociatedVariables d
            (terminalData (.cut selection free fixed) terminal).incidence)
      have freeInputs : Measurable (fun input : Input =>
          fun terminal : TerminalComponent free => input.2 (Sum.inl terminal)) := by
        apply measurable_pi_lambda
        intro terminal
        exact (measurable_pi_apply (Sum.inl terminal)).comp measurable_snd
      have fixedInputs : Measurable (fun input : Input =>
          fun terminal : TerminalComponent fixed => input.2 (Sum.inr terminal)) := by
        apply measurable_pi_lambda
        intro terminal
        exact (measurable_pi_apply (Sum.inr terminal)).comp measurable_snd
      have freeBoundary : Measurable (fun input : Input =>
          generalCutFreeFixedParameters data wellFormed selection d input.1) :=
        (measurable_generalCutFreeFixedParameters data wellFormed selection d).comp
          measurable_fst
      have freeState : Measurable (fun input : Input =>
          (terminalMeasurableEquiv free d).symm
            (fun terminal => input.2 (Sum.inl terminal))) :=
        (terminalMeasurableEquiv free d).symm.measurable.comp freeInputs
      have fixedBoundary : Measurable (fun input : Input =>
          generalCutOutputFixedParameters data wellFormed selection d false
            (generalCutAnchoredParameters data wellFormed selection d input.1
              ((terminalMeasurableEquiv free d).symm
                (fun terminal => input.2 (Sum.inl terminal))))) :=
        (measurable_generalCutAnchoredFixedOutputParameters
          data wellFormed selection d).comp (measurable_fst.prodMk freeState)
      apply measurable_pi_lambda
      intro terminal
      cases terminal with
      | inl terminal =>
          change Measurable (fun input : Input =>
            terminalFixedParameters free d
              (generalCutFreeFixedParameters data wellFormed selection d input.1)
              (fun part => input.2 (Sum.inl part)) terminal)
          exact (measurable_pi_apply terminal).comp
            (ihFree.comp (freeBoundary.prodMk freeInputs))
      | inr terminal =>
          change Measurable (fun input : Input =>
            terminalFixedParameters fixed d
              (generalCutOutputFixedParameters data wellFormed selection d false
                (generalCutAnchoredParameters data wellFormed selection d input.1
                  ((terminalMeasurableEquiv free d).symm
                    (fun part => input.2 (Sum.inl part)))))
              (fun part => input.2 (Sum.inr part)) terminal)
          exact (measurable_pi_apply terminal).comp
            (ihFixed.comp (fixedBoundary.prodMk fixedInputs))

/-- In particular, each literal terminal's complete fixed tuple is a
jointly measurable function of those same original inputs. -/
theorem measurable_terminalFixedParameters_apply
    {data : MoleculeData} {wellFormed : data.WellFormed}
    (tree : CutTree data wellFormed) (d : ℕ) (terminal : TerminalComponent tree) :
    Measurable (fun input : Definition73FixedPhaseConfiguration d data.incidence ×
        ((part : TerminalComponent tree) →
          Definition73RealAssociatedVariables d (terminalData tree part).incidence) =>
      terminalFixedParameters tree d input.1 input.2 terminal) :=
  (measurable_pi_apply terminal).comp (measurable_terminalFixedParameters tree d)

end

end Boltzmann.Molecule.ActualTerminalBoundaryMeasurability
