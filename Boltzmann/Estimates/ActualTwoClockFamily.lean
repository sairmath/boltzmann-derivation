module

public import Boltzmann.Estimates.ActualSameSideTwoBoxTrace
public import Boltzmann.Estimates.ActualMixedTwoBoxTrace

/-!
# Actual special-two steps retain a finite future clock family

UNCOMPILED scratch draft.

Both genuine sameSideTwo and mixedTwo constructors retain every given
window whose two endpoints are actual free-output atoms. The clocks are
read at their literal original images on the left and on that SAME free
state on the right. Current boxes, full signed clocks, cap, next graph,
choices and angles remain unchanged.

The existing OWN native unit bound consumes exactly one fixed-child
epsilon normalization and has coefficient one, including zero fibers.
Its own freeReader law gives zero outside the stronger inherited test.
No future gain, source-AE transfer, event measurability, support law or
finite continuation is assumed. This is not a word/counting theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualTwoClockFamily

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open GeneralCutRecoveredOutputCoordinates
open ActualGeneralFreeFullness ActualNativeFreeSpine ActualNativeKeptFreeReadback
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource ActualMixedUnweightedTrace
open ActualUnweightedFluxDomination ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualSameSideTwoUnitKernel ActualMixedTwoUnitKernel ActualRecoveredClockCapDescent
open ActualFreeOriginalPositionTube ActualFreeSpatialBoxDescent
open scoped ENNReal

noncomputable section

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- The genuine sameSideTwo constructor retains every specified future
free-clock window, with coefficient one and the SAME next graph, current
pullback boxes and complete clock/cap test. No finite tail is assumed. -/
theorem sameSideTwo_retained_clock_family_box_graph_bound
    (full : source.IsFull)
    (shape : (B).incidence.PieceIsTwo Finset.univ Finset.univ)
    (sameSide :
      (∀ edge : (B).incidence.Edge,
        edge ∈ (B).incidence.fixedEndEdges ↔ (B).incidence.IsBottomEnd edge) ∨
      (∀ edge : (B).incidence.Edge,
        edge ∈ (B).incidence.fixedEndEdges ↔ (B).incidence.IsTopEnd edge))
    (free : CutTree (A) (awf)) (next : Selection free)
    (choices : Choices next) (orientations : Orientations next)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ)
    (count : ℕ) (left right : Fin count → (A).incidence.Atom)
    (futureUpsilon : Fin count → ℝ)
    (center : source.incidence.Edge → Position d)
    (radius : source.incidence.Edge → ℝ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (childPresentations : (A).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (theta : Angles next d) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let whole : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
      {output | (parameterProjection (.sameSideTwo deletion shape sameSide free next) d theta,
          output) ∈ readbackGraph (.sameSideTwo deletion shape sameSide free next)
            choices orientations full d epsilon presentations ∧
        output ∈ edgePositionBox source.incidence center radius ∧
        output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
        (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
        (∀ i : Fin count,
          |output.2 (generalCutOutputAtomEquiv source wf S true (left i)).val -
            output.2 (generalCutOutputAtomEquiv source wf S true (right i)).val| ≤
              epsilon ^ futureUpsilon i) ∧
        chart.symm output ∈ event}
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
      {state | (parameterProjection next d theta, state) ∈
          readbackGraph next choices orientations
            (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations ∧
        state ∈ edgePositionBox (A).incidence
          (center ∘ originalFreeEdge source wf S full)
          (radius ∘ originalFreeEdge source wf S full) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A).layers tau ∧
        (∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧
        ∀ i : Fin count, |state.2 (left i) - state.2 (right i)| ≤ epsilon ^ futureUpsilon i}
    normalizedUnweightedTracePairing (.sameSideTwo deletion shape sameSide free next)
        choices full d epsilon theta
        (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      normalizedUnweightedTracePairing next choices
        (generalCutOutput_free_isFull source wf S full) d epsilon theta
        (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
  classical
  intro chart whole inherited
  let unit : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {output | output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
      ∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L}
  have pointwise (output : Definition73AllEdgeRealAssociatedVariables d source.incidence)
      (member : output ∈ whole) : freeReader source wf S d output ∈ inherited := by
    have box := freeReader_mem_pullback_positionBox source wf S full
      center radius output member.2.1
    have regular := ActualRawTerminalFreeDescent.freeReader_regularContact
      source wf S d epsilon output presentations childPresentations member.1.1
    have graph : (parameterProjection next d theta, freeReader source wf S d output) ∈
        readbackGraph next choices orientations
          (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations :=
      ⟨regular, member.1.2⟩
    let pair := generalCutJointOutputState source wf S
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S output)
    have recovery := recoverOriginalCutPair_read source wf S d output
    change recoverOriginalCutPair source wf S d pair = output at recovery
    have wholeUnit : recoverOriginalCutPair source wf S d pair ∈ unit := by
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
  have kernelBound (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence) :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
        (∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂sameSideStepKernel deletion full shape sameSide d epsilon state) ≤
        inherited.indicator (fun _ => (1 : ℝ≥0∞)) state := by
    by_cases inside : state ∈ inherited
    · rw [Set.indicator_of_mem inside]
      apply le_trans _ (sameSideStepKernel_unit_bound
        deletion full shape sameSide d epsilon state)
      apply mul_le_mul_right
      apply lintegral_mono
      intro output
      by_cases member : output ∈ whole
      · rw [Set.indicator_of_mem member]
      · rw [Set.indicator_of_notMem member]
        exact bot_le
    · have zero : (∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂sameSideStepKernel deletion full shape sameSide d epsilon state) = 0 := by
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [ae_sameSideStepKernel_freeReader
          deletion full d epsilon shape sameSide state] with output readback
        apply Set.indicator_of_notMem
        intro member
        have retained := pointwise output member
        rw [readback] at retained
        exact inside retained
      rw [zero, Set.indicator_of_notMem inside, mul_zero]
  change normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d epsilon theta
      (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
        ∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂sameSideStepKernel deletion full shape sameSide d epsilon obs.2) ≤
    normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d epsilon theta
      (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2)
  exact normalizedUnweightedTracePairing_mono next d epsilon
    (generalCutOutput_free_isFull source wf S full) choices theta _ _
    (fun obs => kernelBound obs.2)


/-- The genuine mixedTwo constructor retains every specified future
free-clock window with coefficient one. Its original upper/lower ports,
fixed-side proofs, complete state and next trace are unchanged. -/
theorem mixedTwo_retained_clock_family_box_graph_bound
    (full : source.IsFull)
    (shape : (B).incidence.PieceIsTwo Finset.univ Finset.univ)
    (upper lower : (B).incidence.Port)
    (upperSide : (B).incidence.portSide upper = .top)
    (lowerSide : (B).incidence.portSide lower = .bottom)
    (upperFixed : (B).incidence.edgeForm ((B).incidence.portEdge upper) = .nonemptyEnd .fixed)
    (lowerFixed : (B).incidence.edgeForm ((B).incidence.portEdge lower) = .nonemptyEnd .fixed)
    (free : CutTree (A) (awf)) (next : Selection free)
    (choices : Choices next) (orientations : Orientations next)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ)
    (count : ℕ) (left right : Fin count → (A).incidence.Atom)
    (futureUpsilon : Fin count → ℝ)
    (center : source.incidence.Edge → Position d)
    (radius : source.incidence.Edge → ℝ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (childPresentations : (A).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (theta : Angles next d) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let whole : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
      {output | (parameterProjection (.mixedTwo deletion shape upper lower
          upperSide lowerSide upperFixed lowerFixed free next) d theta, output) ∈
          readbackGraph (.mixedTwo deletion shape upper lower
            upperSide lowerSide upperFixed lowerFixed free next)
            choices orientations full d epsilon presentations ∧
        output ∈ edgePositionBox source.incidence center radius ∧
        output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
        (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
        (∀ i : Fin count,
          |output.2 (generalCutOutputAtomEquiv source wf S true (left i)).val -
            output.2 (generalCutOutputAtomEquiv source wf S true (right i)).val| ≤
              epsilon ^ futureUpsilon i) ∧
        chart.symm output ∈ event}
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
      {state | (parameterProjection next d theta, state) ∈
          readbackGraph next choices orientations
            (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations ∧
        state ∈ edgePositionBox (A).incidence
          (center ∘ originalFreeEdge source wf S full)
          (radius ∘ originalFreeEdge source wf S full) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A).layers tau ∧
        (∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L) ∧
        ∀ i : Fin count, |state.2 (left i) - state.2 (right i)| ≤ epsilon ^ futureUpsilon i}
    normalizedUnweightedTracePairing (.mixedTwo deletion shape upper lower
        upperSide lowerSide upperFixed lowerFixed free next) choices full d epsilon theta
        (fun obs => whole.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) ≤
      normalizedUnweightedTracePairing next choices
        (generalCutOutput_free_isFull source wf S full) d epsilon theta
        (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2) := by
  classical
  intro chart whole inherited
  let unit : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence) :=
    {output | output.2 ∈ definition73RealAssociatedTimeDomain source.layers tau ∧
      ∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L}
  have pointwise (output : Definition73AllEdgeRealAssociatedVariables d source.incidence)
      (member : output ∈ whole) : freeReader source wf S d output ∈ inherited := by
    have box := freeReader_mem_pullback_positionBox source wf S full
      center radius output member.2.1
    have regular := ActualRawTerminalFreeDescent.freeReader_regularContact
      source wf S d epsilon output presentations childPresentations member.1.1
    have graph : (parameterProjection next d theta, freeReader source wf S d output) ∈
        readbackGraph next choices orientations
          (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations :=
      ⟨regular, member.1.2⟩
    let pair := generalCutJointOutputState source wf S
      (generalCutOriginalState deletion.sourceWellFormed.linePathWellFormed
        deletion.sourceWellFormed.parentAcyclic S output)
    have recovery := recoverOriginalCutPair_read source wf S d output
    change recoverOriginalCutPair source wf S d pair = output at recovery
    have wholeUnit : recoverOriginalCutPair source wf S d pair ∈ unit := by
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
  have kernelBound (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence) :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
        (∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂mixedStepKernel deletion full shape upper lower
            upperSide lowerSide upperFixed lowerFixed d epsilon state) ≤
        inherited.indicator (fun _ => (1 : ℝ≥0∞)) state := by
    by_cases inside : state ∈ inherited
    · rw [Set.indicator_of_mem inside]
      apply le_trans _ (mixedStepKernel_unit_bound deletion full shape upper lower
        upperSide lowerSide upperFixed lowerFixed d epsilon state)
      apply mul_le_mul_right
      apply lintegral_mono
      intro output
      by_cases member : output ∈ whole
      · rw [Set.indicator_of_mem member]
      · rw [Set.indicator_of_notMem member]
        exact bot_le
    · have zero : (∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂mixedStepKernel deletion full shape upper lower
            upperSide lowerSide upperFixed lowerFixed d epsilon state) = 0 := by
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [ae_mixedStepKernel_freeReader deletion full d epsilon shape
          upper lower upperSide lowerSide upperFixed lowerFixed state] with output readback
        apply Set.indicator_of_notMem
        intro member
        have retained := pointwise output member
        rw [readback] at retained
        exact inside retained
      rw [zero, Set.indicator_of_notMem inside]
      exact le_of_eq (by simp only [mul_zero])
  change normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d epsilon theta
      (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d (B).incidence epsilon) *
        ∫⁻ output, whole.indicator (fun _ => (1 : ℝ≥0∞)) output
          ∂mixedStepKernel deletion full shape upper lower
            upperSide lowerSide upperFixed lowerFixed d epsilon obs.2) ≤
    normalizedUnweightedTracePairing next choices
      (generalCutOutput_free_isFull source wf S full) d epsilon theta
      (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2)
  exact normalizedUnweightedTracePairing_mono next d epsilon
    (generalCutOutput_free_isFull source wf S full) choices theta _ _
    (fun obs => kernelBound obs.2)


end

end Boltzmann.Estimates.ActualTwoClockFamily

