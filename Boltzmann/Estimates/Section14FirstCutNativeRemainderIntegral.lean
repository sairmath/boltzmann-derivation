module

public import Boltzmann.Estimates.Section14FirstCutNativeInputs
public import Boltzmann.Estimates.Section14FirstCutFreeNativeInput
public import Boltzmann.Estimates.Section14FirstCutAllFixedSource
public import Boltzmann.Molecule.Definition814GeneralCutRawStateRecovery

/-!
# SAME physical Q in the actual all-fixed native remainder source

For EACH original root tuple and free native step, the SAME free state
chooses the copied tuple before integrating the actual OtherPhase volume.
The original chart and actual extended free step give exactly the native
ALL-fixed chart inverse. Its genuine kernel therefore consumes this SAME
recovered physical Q without an ambient-volume slice argument.
This is the native remainder assembly for physical14.28/P6.1/Theorem1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutNativeRemainderIntegral

open Classical MeasureTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchorFree
open RetainedFixedTopDisintegration TerminalCutTopCoordinates
open TerminalCutSchedule TerminalFixedLineEmbedding TerminalFreeLineEmbedding
open TerminalFreeBackwardKernel TerminalFreeNativeStep BackwardSpectatorReconstruction
open Section14FirstCutInitialPins Section14FirstCutCollisionLive
open Section14FirstCutComplementLines Section14FirstCutComplementVolume
open Section14FirstCutNativeInputs Section14FirstCutFreeNativeInput Section14FirstCutAllFixedSource
open RegularJointBackwardAssembly GeneralCutRawStateRecovery
open scoped ENNReal

noncomputable section

variable (data : MoleculeData) (wf : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)
  (hlast : last.val + 1 = data.incidence.atomCount)
  (fixedAreTop : ∀ edge : data.incidence.Edge,
    edge ∈ data.incidence.fixedEndEdges → data.incidence.IsTopEnd edge)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  {d : ℕ}

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "hp" => wf.linePathWellFormed
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection true)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "fixedP" => terminalFixedPresentations data wf schedule last
local notation "split" => firstCutComplementSplit data wf schedule last hlast fixedAreTop d

/-- The actual all-fixed native chart reads the SAME standard copied tuple
and supplied complementary volume pointwise, at each original native root. -/
theorem first_cut_all_fixed_native_chart
    (root : FixedTopPhase d data.incidence) (freeOther : ComplementTopPhase d freePath)
    (other : OtherPhase data wf schedule last d)
    (small : Definition73LinePhaseConfiguration d (Free)) (clock : ℝ) :
    let top := (topSplit hp).symm (root, (split).symm (freeOther, other))
    let step : ℝ × Definition73LinePhaseConfiguration d data.incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding data wf schedule last hlast) top small)
    let fixed := firstCutStandardFixed data wf schedule last hlast presentations
      (fixedTopToAllFixed data fixedAreTop root) top step
    allFixedSplit data wf schedule last hlast fixedAreTop
        (firstCutLive data wf schedule last fixed step.2) = (fixed, other) := by
  dsimp only
  rw [allFixedSplit_apply]
  apply Prod.ext
  · funext edge
    exact first_cut_standard_all_fixed_native_readback data wf schedule last hlast fixedAreTop
      presentations root ((split).symm (freeOther, other)) small clock edge
  · funext line
    have read := first_cut_standard_other_native_readback data wf schedule last hlast fixedAreTop
      presentations root ((split).symm (freeOther, other)) small clock line
    simpa only [MeasurableEquiv.apply_symm_apply] using read

/-- The pointwise chart inverse needed to exchange the actual Other
volume and genuine free reverse-step integral. The tuple is chosen by
the SAME full free state before either integral. -/
theorem first_cut_native_remainder_input
    (root : FixedTopPhase d data.incidence) (freeOther : ComplementTopPhase d freePath)
    (other : OtherPhase data wf schedule last d)
    (small : Definition73LinePhaseConfiguration d (Free)) (clock : ℝ) :
    let free := terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther (clock, small)
    let fixed : Definition73FixedPhaseConfiguration d (Fixed) := fun edge =>
      generalCutFixedPhaseFromFree data wf selection d (fixedTopToAllFixed data fixedAreTop root)
        (definition73RestrictStarPhase d (Free) free.1)
        (generalCutOutputFixedEdge data wf selection false edge)
    let top := (topSplit hp).symm (root, (split).symm (freeOther, other))
    let step : ℝ × Definition73LinePhaseConfiguration d data.incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding data wf schedule last hlast) top small)
    firstCutLive data wf schedule last
        (firstCutStandardFixed data wf schedule last hlast presentations
          (fixedTopToAllFixed data fixedAreTop root) top step) step.2 =
      (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other) := by
  dsimp only
  let free := terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther (clock, small)
  let fixed : Definition73FixedPhaseConfiguration d (Fixed) := fun edge =>
    generalCutFixedPhaseFromFree data wf selection d (fixedTopToAllFixed data fixedAreTop root)
      (definition73RestrictStarPhase d (Free) free.1)
      (generalCutOutputFixedEdge data wf selection false edge)
  let top := (topSplit hp).symm (root, (split).symm (freeOther, other))
  let step : ℝ × Definition73LinePhaseConfiguration d data.incidence :=
    (clock, lineExtend (terminalFreeLineEmbedding data wf schedule last hlast) top small)
  let standard := firstCutStandardFixed data wf schedule last hlast presentations
    (fixedTopToAllFixed data fixedAreTop root) top step
  have freeRead := first_cut_free_native_step_readback data wf schedule last hlast fixedAreTop
    presentations root freeOther other small clock
  change free = terminalFreeStepState data wf schedule last hlast presentations top step at freeRead
  have fixedRead : standard = fixed := by
    change (fun edge : Definition73FixedEdge Fixed =>
      generalCutFixedPhaseFromFree data wf selection d (fixedTopToAllFixed data fixedAreTop root)
        (definition73RestrictStarPhase d (Free)
          (terminalFreeStepState data wf schedule last hlast presentations top step).1)
        (generalCutOutputFixedEdge data wf selection false edge)) = fixed
    rw [← freeRead]
  have chart := first_cut_all_fixed_native_chart data wf schedule last hlast fixedAreTop
    presentations root freeOther other small clock
  change allFixedSplit data wf schedule last hlast fixedAreTop
    (firstCutLive data wf schedule last standard step.2) = (standard, other) at chart
  change firstCutLive data wf schedule last standard step.2 =
    (allFixedSplit data wf schedule last hlast fixedAreTop).symm (fixed, other)
  rw [fixedRead] at chart ⊢
  apply (allFixedSplit data wf schedule last hlast fixedAreTop).injective
  rw [chart, MeasurableEquiv.apply_symm_apply]
  rfl

/-- EACH original root and actual native free step chooses its copied
ALL-fixed tuple before the SAME OtherPhase volume. The unchanged recovered
original Q is then integrated against that tuple's genuine allFixedKernel. -/
theorem first_cut_native_remainder_physical_integral
    (root : FixedTopPhase d data.incidence) (freeOther : ComplementTopPhase d freePath)
    (small : Definition73LinePhaseConfiguration d (Free)) (clock : ℝ) (epsilon : ℝ)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    let free := terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther (clock, small)
    let fixed : Definition73FixedPhaseConfiguration d (Fixed) := fun edge =>
      generalCutFixedPhaseFromFree data wf selection d (fixedTopToAllFixed data fixedAreTop root)
        (definition73RestrictStarPhase d (Free) free.1)
        (generalCutOutputFixedEdge data wf selection false edge)
    (∫⁻ other : OtherPhase data wf schedule last d,
      let top := (topSplit hp).symm (root, (split).symm (freeOther, other))
      let step : ℝ × Definition73LinePhaseConfiguration d data.incidence :=
        (clock, lineExtend (terminalFreeLineEmbedding data wf schedule last hlast) top small)
      ∫⁻ remainder, Q (recoverOriginalCutPair data wf selection d (free, remainder))
        ∂backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon
          (firstCutLive data wf schedule last
            (firstCutStandardFixed data wf schedule last hlast presentations
              (fixedTopToAllFixed data fixedAreTop root) top step) step.2)) =
      ∫⁻ remainder, Q (recoverOriginalCutPair data wf selection d (free, remainder))
        ∂allFixedKernel data wf schedule last hlast fixedAreTop presentations epsilon fixed := by
  dsimp only
  let free := terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther (clock, small)
  let fixed : Definition73FixedPhaseConfiguration d (Fixed) := fun edge =>
    generalCutFixedPhaseFromFree data wf selection d (fixedTopToAllFixed data fixedAreTop root)
      (definition73RestrictStarPhase d (Free) free.1)
      (generalCutOutputFixedEdge data wf selection false edge)
  let test := fun remainder : Definition73AllEdgeRealAssociatedVariables d (Fixed) =>
    Q (recoverOriginalCutPair data wf selection d (free, remainder))
  have htest : Measurable test := hQ.comp
    ((measurable_recoverOriginalCutPair data wf selection d).comp
      (measurable_const.prodMk measurable_id))
  change (∫⁻ other : OtherPhase data wf schedule last d,
    let top := (topSplit hp).symm (root, (split).symm (freeOther, other))
    let step : ℝ × Definition73LinePhaseConfiguration d data.incidence :=
      (clock, lineExtend (terminalFreeLineEmbedding data wf schedule last hlast) top small)
    ∫⁻ remainder, test remainder ∂backwardRegularStateKernel fixedSchedule fixedPath (fixedP presentations) epsilon
      (firstCutLive data wf schedule last
        (firstCutStandardFixed data wf schedule last hlast presentations
          (fixedTopToAllFixed data fixedAreTop root) top step) step.2)) =
    ∫⁻ remainder, test remainder
      ∂allFixedKernel data wf schedule last hlast fixedAreTop presentations epsilon fixed
  rw [all_fixed_remainder_source_lintegral data wf schedule last hlast fixedAreTop
    presentations epsilon fixed htest]
  apply lintegral_congr
  intro other
  have input := first_cut_native_remainder_input data wf schedule last hlast fixedAreTop
    presentations root freeOther other small clock
  dsimp only at input ⊢
  rw [input]

end
end Boltzmann.Molecule.Section14FirstCutNativeRemainderIntegral
