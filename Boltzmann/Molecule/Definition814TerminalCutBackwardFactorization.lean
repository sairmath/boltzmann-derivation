module

public import Boltzmann.Molecule.Definition814TerminalFreeRawCutChart
public import Boltzmann.Molecule.Definition814TerminalFixedRawReconstruction
public import Boltzmann.Molecule.Definition814GeneralCutSourceComponentJoint

/-!
# Genuine terminal-cut backward-fiber factorization

At EVERY supplied complete original top, the actual original backward raw
law, mapped through both ACTUAL raw cut outputs, has a full joint integral
over the original terminal reverse step followed by the independently
constructed complete fixed-output backward history law.

The free raw chart is identified almost everywhere using the existing
every-input original-prefix live readback. The same measurable joint test
then survives genuine full-prefix reconstruction, and the actual fixed
raw chart commutes pointwise with that reconstruction. Every empty line,
ordered phase pair, original event and signed clock is retained.

No source identity, support, fixed-ends-are-top, positivity, fullness or
mass normalization premise is assumed. The all-C and actual terminality
hypotheses are explicit. This singular FIBER comparison does not yet
integrate native complementary tops and is not general Proposition 8.14.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TerminalCutBackwardFactorization

open Classical MeasureTheory ProbabilityTheory
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularKernelReconstruction
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors GeneralCutOutputKernelComposition
open GeneralCutOutputAtomKernel
open TerminalCutSchedule TerminalFixedLineEmbedding
open TerminalFreeBackwardKernel TerminalFreeRawCutChart
open TerminalFixedSourceReconstruction TerminalFixedRawReconstruction
open BackwardPrefixSuccessor BackwardPrefixJoint BackwardPrefixReadback LiveLineRestriction
open RegularJointBackwardAssembly TerminalFixedTopRawSurface TerminalRawChartIntegration
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {d : ℕ}
variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wellFormed selection false)
local notation "fixedPath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wellFormed schedule last false
local notation "SF" => Definition73AllEdgeRealAssociatedVariables d (Free)
local notation "SR" => Definition73AllEdgeRealAssociatedVariables d (Fixed)
local notation "J" => generalCutJointOutputState (d := d) data wellFormed selection
local notation "R" => generalCutOriginalState (d := d)
  wellFormed.linePathWellFormed wellFormed.parentAcyclic selection

/-- First derive the free-chart equality on the ACTUAL original prefix
fiber, then transport the SAME test by the proved full-prefix reconstruction. -/
private theorem lintegral_actualPast_joint
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence)
    {Q : SF × SR → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ past, Q (J (R (terminalRawChart schedule wellFormed.linePathWellFormed
      presentations last hlast (definition73GrowingHistoryAppend last.val
        (past, (actualTopOutputPair schedule presentations last top, step.1))))))
      ∂backwardPrefixKernel schedule wellFormed.linePathWellFormed presentations epsilon
        last.val (Nat.le_of_lt last.isLt) step.2) =
      ∫⁻ fixedHistory,
        Q (terminalFreeStepState data wellFormed schedule last hlast presentations top step,
          terminalStateMeasurableEquiv fixedSchedule fixedPath
            (terminalFixedPresentations data wellFormed schedule last presentations) fixedHistory)
        ∂backwardPrefixKernel fixedSchedule fixedPath
          (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
          (Fixed).atomCount le_rfl
          (lineRestrict (terminalFixedLineEmbedding data wellFormed schedule last hlast allC) step.2) := by
  let raw : Definition73GrowingHistoryPrefix d data.incidence last.val →
      Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    fun past => terminalRawChart schedule wellFormed.linePathWellFormed presentations last hlast
      (definition73GrowingHistoryAppend last.val
        (past, (actualTopOutputPair schedule presentations last top, step.1)))
  have hraw : Measurable raw :=
    (terminalRawChart schedule wellFormed.linePathWellFormed presentations last hlast).measurable.comp
      ((measurable_definition73GrowingHistoryAppend last.val).comp
        (measurable_id.prodMk measurable_const))
  have hfixed : Measurable (fun past =>
      generalCutOutputState data wellFormed selection false (R (raw past))) :=
    (measurable_generalCutOutputState data wellFormed selection false).comp
      ((measurable_generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection d).comp hraw)
  have htest : Measurable (fun past =>
      Q (terminalFreeStepState data wellFormed schedule last hlast presentations top step,
        generalCutOutputState data wellFormed selection false (R (raw past)))) :=
    hQ.comp (measurable_const.prodMk hfixed)
  calc
    _ = ∫⁻ past,
        Q (terminalFreeStepState data wellFormed schedule last hlast presentations top step,
          generalCutOutputState data wellFormed selection false (R (raw past)))
        ∂backwardPrefixKernel schedule wellFormed.linePathWellFormed presentations epsilon
          last.val (Nat.le_of_lt last.isLt) step.2 := by
      apply lintegral_congr_ae
      filter_upwards [backwardPrefixKernel_ae_live_readback schedule wellFormed.linePathWellFormed
        presentations epsilon last.val (Nat.le_of_lt last.isLt) step.2] with past readback
      change Q (generalCutOutputState data wellFormed selection true (R (raw past)),
        generalCutOutputState data wellFormed selection false (R (raw past))) = _
      rw [terminalFree_output_eq_stepState data wellFormed schedule last hlast allC
        presentations top step past readback]
    _ = ∫⁻ fixedHistory,
        Q (terminalFreeStepState data wellFormed schedule last hlast presentations top step,
          generalCutOutputState data wellFormed selection false
            (R (raw (terminalFixedHistoryExtend data wellFormed schedule last hlast allC
              step.2 fixedHistory))))
        ∂backwardPrefixKernel fixedSchedule fixedPath
          (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
          (Fixed).atomCount le_rfl
          (lineRestrict (terminalFixedLineEmbedding data wellFormed schedule last hlast allC) step.2) :=
      lintegral_terminalFixedBackwardPrefix_eq_extend data wellFormed schedule last hlast allC
        presentations epsilon step.2 htest
    _ = _ := by
      apply lintegral_congr
      intro fixedHistory
      have fixedRead := terminalFixed_output_reconstructed_history
        data wellFormed schedule last hlast allC presentations step.2 fixedHistory
        (actualTopOutputPair schedule presentations last top, step.1)
      exact congrArg
        (fun fixed => Q (terminalFreeStepState data wellFormed schedule last hlast
          presentations top step, fixed)) fixedRead

/-- SAME arbitrary joint observable of both complete ACTUAL raw cut
outputs. The fixed history law is its own independently constructed full
backward recursion at the exact restricted recovered live tuple. -/
theorem lintegral_terminalCutBackwardFactorization
    (hlast : last.val + 1 = data.incidence.atomCount)
    (allC : ∀ atom : data.incidence.Atom, data.incidence.atomKind atom = .C)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d data.incidence)
    {Q : SF × SR → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ outputs, Q outputs
      ∂(backwardRegularStateKernel schedule wellFormed.linePathWellFormed
        presentations epsilon top).map (J ∘ R)) =
      ∫⁻ step, ∫⁻ fixedHistory,
        Q (terminalFreeStepState data wellFormed schedule last hlast presentations top step,
          terminalStateMeasurableEquiv fixedSchedule fixedPath
            (terminalFixedPresentations data wellFormed schedule last presentations) fixedHistory)
        ∂backwardPrefixKernel fixedSchedule fixedPath
          (terminalFixedPresentations data wellFormed schedule last presentations) epsilon
          (Fixed).atomCount le_rfl
          (lineRestrict (terminalFixedLineEmbedding data wellFormed schedule last hlast allC) step.2)
        ∂actualReverseLiveKernel schedule wellFormed.linePathWellFormed presentations last
          epsilon top := by
  letI := isSFiniteKernel_backwardPrefixKernel (d := d) schedule wellFormed.linePathWellFormed
    presentations epsilon last.val (Nat.le_of_lt last.isLt)
  have hreader : Measurable (J ∘ R) :=
    (measurable_generalCutJointOutputState data wellFormed selection).comp
      (measurable_generalCutOriginalState wellFormed.linePathWellFormed
        wellFormed.parentAcyclic selection d)
  have hhistory : Measurable (fun pair : Definition73LinePhaseConfiguration d data.incidence ×
      Definition73GrowingHistoryPrefix d data.incidence (last.val + 1) =>
        Q (J (R (terminalRawChart schedule wellFormed.linePathWellFormed
          presentations last hlast pair.2)))) :=
    (hQ.comp hreader).comp
      ((terminalRawChart schedule wellFormed.linePathWellFormed presentations last hlast).measurable.comp
        measurable_snd)
  have htest : Measurable (fun state => Q (J (R state))) := hQ.comp hreader
  refine (lintegral_map hQ hreader).trans ?_
  refine (lintegral_backwardRegularStateKernel_terminalRawChart
    schedule wellFormed.linePathWellFormed presentations last hlast epsilon top
    (F := fun state => Q (J (R state))) htest).trans ?_
  rw [backwardPrefixKernel_succ]
  rw [lintegral_backwardPrefixSuccessor schedule wellFormed.linePathWellFormed
    presentations last epsilon
    (backwardPrefixKernel schedule wellFormed.linePathWellFormed presentations epsilon
      last.val (Nat.le_of_lt last.isLt)) top hhistory]
  apply lintegral_congr
  intro step
  exact lintegral_actualPast_joint data wellFormed schedule last hlast allC
    presentations epsilon top step hQ

end

end Boltzmann.Molecule.TerminalCutBackwardFactorization
