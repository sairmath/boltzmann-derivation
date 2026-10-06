module

public import Boltzmann.Estimates.Section14FirstCutBackwardPhysicalSource
public import Boltzmann.Estimates.Section14FirstCutFreeNativeInput
public import Boltzmann.Molecule.Definition73ReverseLiveSpectatorReconstruction

/-!
# SAME original Q at each actual native first-cut input

The original reverse step is restored from the genuine actual free step
and the SAME original top. The free top and full raw decoder read only
the root tuple and actual free complementary coordinates. The remainder
keeps the SAME standard tuple and its genuine backward source. This is
the pointwise input to the physical14.28/P6.1/Theorem1 native integral.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14FirstCutNativeTopPhysicalSource

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOrderedCoordinates MoleculeData.GeneralCutAnchorFree
open RetainedFixedTopDisintegration TerminalCutTopCoordinates TerminalCutSchedule
open TerminalFreeLineEmbedding TerminalFreeFixedBoundary TerminalFreeBackwardKernel
open TerminalFixedLineEmbedding
open TerminalFreeNativeStep BackwardSpectatorReconstruction ReverseLiveSpectatorReconstruction
open Section14FirstCutInitialPins Section14FirstCutCollisionLive
open Section14FirstCutComplementVolume Section14FirstCutFreeNativeInput
open Section14FirstCutBackwardPhysicalSource GeneralCutRawStateRecovery
open BackwardPrefixSuccessor RegularJointBackwardAssembly LiveLineRestriction
open scoped ENNReal ProbabilityTheory

noncomputable section

private theorem measurable_lintegral_pair_comap
    {A B C X : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace X]
    (kernel : Kernel C X) [IsSFiniteKernel kernel]
    (free : A → B) (hfree : Measurable free)
    (input : A → C) (hinput : Measurable input)
    {Q : B × X → ℝ≥0∞} (hQ : Measurable Q) :
    Measurable (fun a => ∫⁻ remainder, Q (free a, remainder) ∂kernel (input a)) := by
  let pulled : Kernel A X := kernel.comap input hinput
  have test : Measurable (fun pair : A × X => Q (free pair.1, pair.2)) :=
    hQ.comp ((hfree.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.lintegral_kernel_prod_right' (κ := pulled) test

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
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wf selection true)
local notation "Fixed" => MoleculeData.incidence (generalCutOutputData data wf selection false)
local notation "freePath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection true)
local notation "fixedPath" => MoleculeData.WellFormed.linePathWellFormed
  (generalCutOutputData_wellFormed data wf selection false)
local notation "freeSchedule" => terminalOutputSchedule data wf schedule last true
local notation "fixedSchedule" => terminalOutputSchedule data wf schedule last false
local notation "freeP" => terminalFreePresentations data wf schedule last presentations
local notation "fixedP" => terminalFixedPresentations data wf schedule last presentations
local notation "freeIndex" => Fin.cast (Eq.symm (terminalFree_atomCount data wf schedule last)) (0 : Fin 1)
local notation "embedding" => terminalFreeLineEmbedding data wf schedule last hlast
local notation "split" => firstCutComplementSplit data wf schedule last hlast fixedAreTop d

private theorem root_fixed_reader
    (root : FixedTopPhase d data.incidence) (other : ComplementTopPhase d hp) :
    (fun edge : Definition73FixedEdge data.incidence =>
      (topSplit hp).symm (root, other) (data.incidence.lineOfEdge edge.val)) =
        fixedTopToAllFixed data fixedAreTop root := by
  funext edge
  have inverse := (topSplit (d := d) hp).apply_symm_apply (root, other)
  rw [topSplit_apply] at inverse
  exact congrArg (fun pair : FixedTopPhase d data.incidence × ComplementTopPhase d hp =>
    pair.1 (fixedEdgeAsTop data fixedAreTop edge)) inverse

/-- EACH original root and both actual complementary tuples retains the
SAME full original Q. Only the actual free reverse step is integrated
outside the independently defined genuine remainder backward source. -/
theorem first_cut_native_top_physical_source
    (selectedC : data.incidence.atomKind (schedule.atomAt last) = .C)
    {epsilon : ℝ} (he : 0 < epsilon)
    (root : FixedTopPhase d data.incidence) (freeOther : ComplementTopPhase d freePath)
    (other : OtherPhase data wf schedule last d)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    let top := (topSplit hp).symm (root, (split).symm (freeOther, other))
    (∫⁻ state, Q state ∂backwardRegularStateKernel schedule hp presentations epsilon top) =
      ∫⁻ small,
        let step : ℝ × Definition73LinePhaseConfiguration d data.incidence :=
          (small.1, lineExtend embedding top small.2)
        ∫⁻ remainder,
          Q (recoverOriginalCutPair data wf selection d
            (terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther small,
              remainder))
          ∂backwardRegularStateKernel fixedSchedule fixedPath fixedP epsilon
            (firstCutLive data wf schedule last
              (firstCutStandardFixed data wf schedule last hlast presentations
                (fixedTopToAllFixed data fixedAreTop root) top step) step.2)
        ∂actualReverseLiveKernel freeSchedule freePath freeP freeIndex epsilon
          ((topSplit freePath).symm (terminalFreeFixedTop data wf schedule last hlast root, freeOther)) := by
  dsimp only
  let top := (topSplit hp).symm (root, (split).symm (freeOther, other))
  let originalFixed := fixedTopToAllFixed data fixedAreTop root
  let free := terminalFreeStepState data wf schedule last hlast presentations top
  let copied := firstCutStandardFixed data wf schedule last hlast presentations originalFixed top
  let input := fun step : ℝ × Definition73LinePhaseConfiguration d data.incidence =>
    firstCutLive data wf schedule last (copied step) step.2
  let test := fun step : ℝ × Definition73LinePhaseConfiguration d data.incidence =>
    ∫⁻ remainder, Q (recoverOriginalCutPair data wf selection d (free step, remainder))
      ∂backwardRegularStateKernel fixedSchedule fixedPath fixedP epsilon (input step)
  have hfree : Measurable free := Measurable.of_uncurry_left
    (f := terminalFreeStepState data wf schedule last hlast presentations) (x := top)
    (measurable_terminalFreeStepState data wf schedule last hlast presentations)
  have hcopied : Measurable copied := by
    apply measurable_pi_lambda
    intro edge
    exact (measurable_pi_apply (generalCutOutputFixedEdge data wf selection false edge)).comp
      ((measurable_generalCutFixedPhaseFromFree data wf selection d originalFixed).comp
        ((measurable_definition73RestrictStarPhase d (Free)).comp (measurable_fst.comp hfree)))
  have hinput : Measurable input :=
    (measurable_firstCutLive data wf schedule last).comp (hcopied.prodMk measurable_snd)
  letI := isSFiniteKernel_backwardRegularStateKernel (d := d) fixedSchedule fixedPath fixedP epsilon
  have htest : Measurable test := measurable_lintegral_pair_comap
    (backwardRegularStateKernel fixedSchedule fixedPath fixedP epsilon)
    free hfree input hinput (hQ.comp (measurable_recoverOriginalCutPair data wf selection d))
  have physical := first_cut_backward_physical_source data wf schedule last hlast fixedAreTop
    selectedC presentations he top hQ
  dsimp only at physical
  have reader := root_fixed_reader data wf fixedAreTop root ((split).symm (freeOther, other))
  change (fun edge : Definition73FixedEdge data.incidence =>
    top (data.incidence.lineOfEdge edge.val)) = originalFixed at reader
  rw [reader] at physical
  calc
    _ = ∫⁻ step, test step
        ∂actualReverseLiveKernel schedule hp presentations last epsilon top := physical
    _ = ∫⁻ small, test (stepExtend embedding top small)
        ∂actualReverseLiveKernel freeSchedule freePath freeP freeIndex epsilon
          (lineRestrict embedding top) := by
      rw [terminalFree_actualReverseLiveKernel_eq_map_extend data wf schedule last hlast
        presentations epsilon top]
      exact lintegral_map htest ((measurable_stepExtend embedding).comp measurable_prodMk_left)
    _ = _ := by
      have restricted := first_cut_free_native_top_readback data wf schedule last hlast fixedAreTop
        root freeOther other
      change lineRestrict embedding top = _ at restricted
      rw [restricted]
      apply lintegral_congr
      intro small
      have decoded := first_cut_free_native_step_readback data wf schedule last hlast fixedAreTop
        presentations root freeOther other small.2 small.1
      change terminalFreeNativeStepState data wf schedule last hlast presentations root freeOther small =
        free (stepExtend embedding top small) at decoded
      change (∫⁻ remainder, Q (recoverOriginalCutPair data wf selection d
        (free (stepExtend embedding top small), remainder))
        ∂backwardRegularStateKernel fixedSchedule fixedPath fixedP epsilon
          (input (stepExtend embedding top small))) = _
      rw [← decoded]
      rfl

end
end Boltzmann.Molecule.Section14FirstCutNativeTopPhysicalSource
