module

public import Boltzmann.Molecule.ActualSelectedOReadback
public import Boltzmann.Estimates.ActualFreeSpatialBoxDescent
public import Boltzmann.Molecule.ActualRecoveredClockCapDescent
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent
public import Boltzmann.Molecule.ActualMixedCommonScalar

/-!
# Actual selected-O unit trace preserves current spatial boxes

The original restored graph itself supplies complete free readback. Its tail equation is obtained by projecting the SAME whole
parameter equation, without an incoming-head witness or a source-AE law.
The selected scalar observable is unused by this unit test: the literal
unweighted trace therefore has a scalar-one bound, not a new density or
epsilon factor. Current fields, empty edges, full clocks and cap are kept.
This serves actual boxed-word finiteness, not the sharp gain or angular
integration required for the complete paper estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualSelectedOBoxTrace

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open ActualGeneralFreeFullness ActualNativeKeptFreeReadback
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedUnweightedTrace ActualUnweightedFluxDomination
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualRecoveredClockCapDescent ActualFreeOriginalPositionTube
open ActualFreeSpatialBoxDescent ActualNormalThreeAngularChart
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- A selected-O step retains the actual tail graph and pullback boxes,
with coefficient one in the unchanged unweighted trace at fixed angles. -/
theorem normalSelect_box_graph_bound
    (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (choices : Choices (.normalSelect deletion shape free next))
    (orientations : Orientations (.normalSelect deletion shape free next))
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ)
    (center : source.incidence.Edge → Position d)
    (radius : source.incidence.Edge → ℝ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (childPresentations : (A).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (theta : Angles (.normalSelect deletion shape free next) d) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let whole : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
      {output | (parameterProjection (.normalSelect deletion shape free next) d theta, output) ∈
          readbackGraph (.normalSelect deletion shape free next) choices orientations full d
            epsilon presentations ∧
        output ∈ edgePositionBox source.incidence center radius ∧
        output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
        (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧ chart.symm output ∈ event}
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
      {state | (parameterProjection next d theta.2, state) ∈
          readbackGraph next choices.2 orientations.2
            (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations ∧
        state ∈ edgePositionBox (A).incidence
          (center ∘ originalFreeEdge source wf S full)
          (radius ∘ originalFreeEdge source wf S full) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A).layers tau ∧
        ∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L}
    normalizedUnweightedTracePairing (.normalSelect deletion shape free next)
        choices full d epsilon theta
        (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      normalizedUnweightedTracePairing next choices.2
        (generalCutOutput_free_isFull source wf S full) d epsilon theta.2
        (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
  classical
  intro chart whole inherited
  have pointwise (output : Definition73AllEdgeRealAssociatedVariables d source.incidence)
      (member : output ∈ whole) : freeReader source wf S d output ∈ inherited := by
    have box := freeReader_mem_pullback_positionBox source wf S full
      center radius output member.2.1
    have regular := ActualRawTerminalFreeDescent.freeReader_regularContact
      source wf S d epsilon output presentations childPresentations member.1.1
    have tailParameters : parameterProjection next d theta.2 =
        parameterReader next choices.2 orientations.2
          (generalCutOutput_free_isFull source wf S full) d epsilon
          (freeReader source wf S d output) := congrArg Prod.snd member.1.2
    have graph : (parameterProjection next d theta.2, freeReader source wf S d output) ∈
        readbackGraph next choices.2 orientations.2
          (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations :=
      ⟨regular, tailParameters⟩
    let pair := generalCutJointOutputState source wf S
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S output)
    have recovery := recoverOriginalCutPair_read source wf S d output
    change recoverOriginalCutPair source wf S d pair = output at recovery
    have wholeUnit : (recoverOriginalCutPair source wf S d pair).2 ∈
          definition73RealAssociatedTimeDomain source.layers tau ∧
        ∀ edge : source.incidence.Edge,
          ‖((recoverOriginalCutPair source wf S d pair).1 edge).2‖ ≤ L := by
      rw [recovery]
      exact ⟨member.2.2.1, member.2.2.2.1⟩
    have clocksCap := recovered_clock_cap_mem_free source wf S full tau L
      pair.1 pair.2 wholeUnit
    exact ⟨graph, box, clocksCap⟩
  change normalizedUnweightedTracePairing next choices.2
      (generalCutOutput_free_isFull source wf S full) d epsilon theta.2
      (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞))
        (restore deletion choices.1 epsilon obs.2 theta.1)) ≤ _
  apply normalizedUnweightedTracePairing_mono next d epsilon
    (generalCutOutput_free_isFull source wf S full) choices.2 theta.2
  intro obs
  by_cases member : restore deletion choices.1 epsilon obs.2 theta.1 ∈ whole
  · have readback := ActualSelectedOReadback.freeReader_restore_of_original_regular
      deletion presentations choices.1 epsilon obs.2 theta.1 member.1.1
    have retained := pointwise (restore deletion choices.1 epsilon obs.2 theta.1) member
    rw [readback] at retained
    rw [Set.indicator_of_mem member, Set.indicator_of_mem retained]
  · rw [Set.indicator_of_notMem member]
    exact bot_le

end

end Boltzmann.Estimates.ActualSelectedOBoxTrace
