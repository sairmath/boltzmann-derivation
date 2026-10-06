module

public import Boltzmann.Estimates.ActualFreeSpatialBoxDescent
public import Boltzmann.Molecule.ActualTopCFreeBottom
public import Boltzmann.Molecule.ActualNormalCStepAngular
public import Boltzmann.Molecule.ActualRecoveredClockCapDescent
public import Boltzmann.Molecule.ActualRawTerminalFreeDescent
public import Boltzmann.Molecule.ActualMixedParameterGraphMajorant

/-!
# Actual selected-C unit trace preserves current spatial boxes

FIRST and LAST use the SAME supplied geometry and actual restoration. Original regular contact in the current graph
supplies the affected-bond diagonal, so the existing pointwise C reader
recovers the supplied free state. No source-AE statement is transferred
to a tail trace, and no regularity or reader equation is assumed for it.

The unit test ignores the selected scalar observable. Its bound therefore
has coefficient one and no new child epsilon factor. The SAME next graph,
pullback edge fields, whole strict signed clocks and all-edge cap remain.
This is a fixed-angle constructor bound, not angular integration, a finite
word assertion, or the sharp estimate (9.77).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualSelectedCBoxTrace

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open GeneralCutRawStateRecovery GeneralCutOutputKernelComposition
open ActualGeneralFreeFullness ActualNativeKeptFreeReadback ActualNativeFreeSpine
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedNormalAngularPrefix ActualNormalThreeAngularChart
open ActualMixedUnweightedTrace ActualUnweightedFluxDomination
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualRecoveredClockCapDescent ActualFreeOriginalPositionTube
open ActualFreeSpatialBoxDescent
open scoped ENNReal

noncomputable section

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "S" => (Finset.univ.erase site)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

private theorem freeReader_restore_of_regular
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (geometry : CGeometry source site) {d : ℕ} (epsilon : ℝ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (state : Definition73AllEdgeRealAssociatedVariables d (A).incidence)
    (theta : AngularVariables d)
    (regular : ∀ atom, ActualNormalCStepAngular.restore source wf site full kind shape
      geometry epsilon state theta ∈
        (presentations atom).definition73RegularContactStateSet epsilon) :
    freeReader source wf S d
      (ActualNormalCStepAngular.restore source wf site full kind shape
        geometry epsilon state theta) = state := by
  have diagonal := originalAffectedBondDiagonal_of_regularContact wf.linePathWellFormed S d
    presentations epsilon
    (ActualNormalCStepAngular.restore source wf site full kind shape
      geometry epsilon state theta) regular
  cases geometry with
  | inl first =>
      exact ActualTopCFreeBottom.actualFreeReader_restore_of_diagonal
        source wf site full kind shape first.val first.property
        (canonicalFamily wf) epsilon state theta diagonal
  | inr last =>
      exact ActualNormalCFreeReadback.actualFreeReader_restore_of_diagonal
        source wf site full kind shape last.val last.property
        (ActualNormalCBottomAngular.chosenPresentations source wf site full kind shape
          (canonicalFamily wf)) epsilon state theta.1 theta.2.1 theta.2.2 diagonal

/-- A selected FIRST/LAST C step retains the SAME actual tail graph and
pullback boxes, with coefficient one at the supplied fixed angular tuple.
The arbitrary original event is enlarged, not identified with a child event. -/
theorem collisionSelect_box_graph_bound
    (full : source.IsFull) (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (geometry : CGeometry source site) (choices : Choices next)
    (orientations : Orientations next)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (L : ℝ)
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
        (∀ edge : source.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧ chart.symm output ∈ event}
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
      {state | (parameterProjection next d theta.2, state) ∈
          readbackGraph next choices orientations
            (generalCutOutput_free_isFull source wf S full) d epsilon childPresentations ∧
        state ∈ edgePositionBox (A).incidence
          (center ∘ originalFreeEdge source wf S full)
          (radius ∘ originalFreeEdge source wf S full) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A).layers tau ∧
        ∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L}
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
    exact ⟨graph, box, clocksCap⟩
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
    have reader := freeReader_restore_of_regular source wf site full kind shape
      geometry epsilon presentations obs.2 theta.1 member.1.1
    rw [reader] at retained
    rw [Set.indicator_of_mem member, Set.indicator_of_mem retained]
  · rw [Set.indicator_of_notMem member]
    exact bot_le

end

end Boltzmann.Estimates.ActualSelectedCBoxTrace
