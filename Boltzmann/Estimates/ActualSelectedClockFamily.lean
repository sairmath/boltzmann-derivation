module

public import Boltzmann.Estimates.ActualSelectedOBoxTrace
public import Boltzmann.Estimates.ActualSelectedCBoxTrace

/-!
# Actual selected O/C steps retain a finite family of surviving clocks

Every future window has two actual free-output atoms as endpoints. Its
original test uses their literal original atom images; the same signed
clock difference is retained in the child graph/box/clock/cap test.
The current original regular graph supplies complete readback of the
actual restore, including the chosen O witness and FIRST/LAST C geometry.

The unit test ignores the selected scalar observable, so both conclusions
have coefficient one with no new epsilon factor. Only the arbitrary
original event is enlarged. No event-descent, source-AE, support, finite-tail
or matching premise is added. Empty and repeated families and real exponents
are allowed. These are two constructor bounds, not a word product,
classification, goodCount or sharp estimate. UNCOMPILED scratch draft.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualSelectedClockFamily

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open GeneralCutRecoveredOutputCoordinates
open ActualGeneralFreeFullness ActualNativeKeptFreeReadback ActualNativeFreeSpine
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedNormalAngularPrefix ActualNormalThreeAngularChart
open ActualMixedUnweightedTrace ActualUnweightedFluxDomination
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualRecoveredClockCapDescent ActualFreeOriginalPositionTube
open ActualFreeSpatialBoxDescent
open scoped ENNReal

noncomputable section

section Normal

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- The actual selected-O step keeps every surviving clock window in its
same next graph/box/clock/cap trace, with coefficient one at fixed angles. -/
theorem normalSelect_retained_clock_family_box_graph_bound
    (full : source.IsFull)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (choices : Choices (.normalSelect deletion shape free next))
    (orientations : Orientations (.normalSelect deletion shape free next))
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ)
    (count : ℕ) (left right : Fin count → (A).incidence.Atom)
    (futureUpsilon : Fin count → ℝ)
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
        (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
        (∀ i : Fin count,
          |output.2 (generalCutOutputAtomEquiv source wf S true (left i)).val -
            output.2 (generalCutOutputAtomEquiv source wf S true (right i)).val| ≤
              epsilon ^ futureUpsilon i) ∧
        chart.symm output ∈ event}
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
      {state | (parameterProjection next d theta.2, state) ∈
          readbackGraph next choices.2 orientations.2
            (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations ∧
        state ∈ edgePositionBox (A).incidence
          (center ∘ originalFreeEdge source wf S full)
          (radius ∘ originalFreeEdge source wf S full) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A).layers tau ∧
        (∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧
        ∀ i : Fin count, |state.2 (left i) - state.2 (right i)| ≤ epsilon ^ futureUpsilon i}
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
    refine ⟨graph, box, clocksCap.1, clocksCap.2, ?_⟩
    intro i
    have leftRead := recoverOriginalCutPair_free_time source wf S pair (left i)
    have rightRead := recoverOriginalCutPair_free_time source wf S pair (right i)
    rw [recovery] at leftRead rightRead
    have retained := member.2.2.2.2.1 i
    rw [leftRead, rightRead] at retained
    exact retained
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

end Normal

section Collision

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "S" => (Finset.univ.erase site)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- The actual selected FIRST/LAST C step keeps every surviving clock
window in its same next trace, with coefficient one and unchanged geometry. -/
theorem collisionSelect_retained_clock_family_box_graph_bound
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (geometry : CGeometry source site) (choices : Choices next)
    (orientations : Orientations next)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ)
    (count : ℕ) (left right : Fin count → (A).incidence.Atom)
    (futureUpsilon : Fin count → ℝ)
    (center : source.incidence.Edge → Position d)
    (radius : source.incidence.Edge → ℝ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (childPresentations : (A).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (theta : Angles (.collisionSelect wf site kind shape free next) d) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let whole : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
      {output | (parameterProjection (.collisionSelect wf site kind shape free next) d theta,
          output) ∈ readbackGraph (.collisionSelect wf site kind shape free next)
            (geometry, choices) orientations full d epsilon presentations ∧
        output ∈ edgePositionBox source.incidence center radius ∧
        output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
        (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
        (∀ i : Fin count,
          |output.2 (generalCutOutputAtomEquiv source wf S true (left i)).val -
            output.2 (generalCutOutputAtomEquiv source wf S true (right i)).val| ≤
              epsilon ^ futureUpsilon i) ∧
        chart.symm output ∈ event}
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
      {state | (parameterProjection next d theta.2, state) ∈
          readbackGraph next choices orientations
            (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations ∧
        state ∈ edgePositionBox (A).incidence
          (center ∘ originalFreeEdge source wf S full)
          (radius ∘ originalFreeEdge source wf S full) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A).layers tau ∧
        (∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧
        ∀ i : Fin count, |state.2 (left i) - state.2 (right i)| ≤ epsilon ^ futureUpsilon i}
    normalizedUnweightedTracePairing (.collisionSelect wf site kind shape free next)
        (geometry, choices) full d epsilon theta
        (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      normalizedUnweightedTracePairing next choices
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
        parameterReader next choices orientations
          (generalCutOutput_free_isFull source wf S full) d epsilon
          (freeReader source wf S d output) := congrArg Prod.snd member.1.2
    have graph : (parameterProjection next d theta.2, freeReader source wf S d output) ∈
        readbackGraph next choices orientations
          (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations :=
      ⟨regular, tailParameters⟩
    let pair := generalCutJointOutputState source wf S
      (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic S output)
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
    refine ⟨graph, box, clocksCap.1, clocksCap.2, ?_⟩
    intro i
    have leftRead := recoverOriginalCutPair_free_time source wf S pair (left i)
    have rightRead := recoverOriginalCutPair_free_time source wf S pair (right i)
    rw [recovery] at leftRead rightRead
    have retained := member.2.2.2.2.1 i
    rw [leftRead, rightRead] at retained
    exact retained
  change normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d epsilon theta.2
      (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞))
        (ActualNormalCStepAngular.restore source wf site full kind shape
          geometry epsilon obs.2 theta.1)) ≤ _
  apply normalizedUnweightedTracePairing_mono next d epsilon
    (generalCutOutput_free_isFull source wf S full) choices theta.2
  intro obs
  by_cases member : ActualNormalCStepAngular.restore source wf site full kind shape
      geometry epsilon obs.2 theta.1 ∈ whole
  · have retained := pointwise _ member
    have reader : freeReader source wf S d
        (ActualNormalCStepAngular.restore source wf site full kind shape
          geometry epsilon obs.2 theta.1) = obs.2 := by
      have diagonal := originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed S d
        presentations epsilon
        (ActualNormalCStepAngular.restore source wf site full kind shape
          geometry epsilon obs.2 theta.1) member.1.1
      cases geometry with
      | inl first =>
          exact ActualTopCFreeBottom.actualFreeReader_restore_of_diagonal
            source wf site full kind shape first.val first.property
            (canonicalFamily wf) epsilon obs.2 theta.1 diagonal
      | inr last =>
          exact ActualNormalCFreeReadback.actualFreeReader_restore_of_diagonal
            source wf site full kind shape last.val last.property
            (ActualNormalCBottomAngular.chosenPresentations source wf site full kind shape
              (canonicalFamily wf)) epsilon obs.2 theta.1.1 theta.1.2.1 theta.1.2.2 diagonal
    rw [reader] at retained
    rw [Set.indicator_of_mem member, Set.indicator_of_mem retained]
  · rw [Set.indicator_of_notMem member]
    exact bot_le

end Collision

end

end Boltzmann.Estimates.ActualSelectedClockFamily
