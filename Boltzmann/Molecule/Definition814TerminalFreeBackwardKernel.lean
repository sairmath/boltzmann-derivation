module

public import Boltzmann.Molecule.Definition814TerminalFreeLineEmbedding
public import Boltzmann.Molecule.Definition73TerminalRawChartIntegration

/-!
# The actual terminal free output's complete backward law

The free output has its proved original-rank singleton schedule. Expanding
its EXISTING backward recursion once leaves the genuine deterministic
zero-history seed, which retains every free bottom, spectator and empty
line. The existing terminal raw chart then records the actual ordered top
pair and the SAME signed clock.

The original terminal reverse law maps to this independently constructed
FULL free backward law through the actual free-line embedding. No source
identity, contact support, all-C, fixed-top, positivity or fullness premise
is added. Dimension and epsilon are arbitrary and zero fibers are retained.

This is not yet commutation with the actual raw cut-output map, nor native
free/fixed singular composition. In particular the discarded original
spectators are not reconstructed by this free restriction alone.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

namespace Boltzmann.Molecule.TerminalFreeBackwardKernel

open Classical MeasureTheory ProbabilityTheory
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFreeLineEmbedding LiveLineRestriction
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixJoint
open RegularJointBackwardAssembly TerminalFixedTopRawSurface TerminalRawChartIntegration
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {d : ℕ}

/-- The existing exact-count raw chart applied to the actual one-step
history. This private reader does not define the law it will be compared to. -/
private def singletonStepState {M : RawIncidence}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (top : Definition73LinePhaseConfiguration d M)
    (step : ℝ × Definition73LinePhaseConfiguration d M) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  terminalRawChart schedule hpath presentations (⟨0, by omega⟩ : Fin M.atomCount) one.symm
    (definition73GrowingHistoryAppend 0
      (backwardZeroHistory hpath step.2,
        (actualTopOutputPair schedule presentations (⟨0, by omega⟩ : Fin M.atomCount) top,
          step.1)))

private theorem measurable_singletonStepState {M : RawIncidence}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1) :
    Measurable (fun pair : Definition73LinePhaseConfiguration d M ×
        (ℝ × Definition73LinePhaseConfiguration d M) =>
      singletonStepState schedule hpath presentations one pair.1 pair.2) :=
  (terminalRawChart schedule hpath presentations
    (⟨0, by omega⟩ : Fin M.atomCount) one.symm).measurable.comp
      ((measurable_definition73GrowingHistoryAppend 0).comp
        (((measurable_backwardZeroHistory hpath).comp
          (measurable_snd.comp measurable_snd)).prodMk
          (((measurable_actualTopOutputPair schedule presentations
            (⟨0, by omega⟩ : Fin M.atomCount)).comp measurable_fst).prodMk
            (measurable_fst.comp measurable_snd))))

private theorem measurable_singletonStepState_fixed {M : RawIncidence}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (top : Definition73LinePhaseConfiguration d M) :
    Measurable (singletonStepState schedule hpath presentations one top) :=
  (measurable_singletonStepState schedule hpath presentations one).comp
    (measurable_const.prodMk measurable_id)

private theorem measurable_curried_precompose {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (f : β → γ → δ) (g : α → β) (h : α → γ)
    (hf : Measurable (fun pair : β × γ => f pair.1 pair.2))
    (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x => f (g x) (h x)) :=
  hf.comp (hg.prodMk hh)

private theorem measurable_singletonRestrictedStepState {M N : RawIncidence}
    (embedding : N.Line ↪ M.Line)
    (schedule : N.Definition73AtomLinearization) (hpath : N.LinePathWellFormed)
    (presentations : N.Definition73AtomBranchPresentationFamily) (one : N.atomCount = 1) :
    Measurable (fun pair : Definition73LinePhaseConfiguration d M ×
        (ℝ × Definition73LinePhaseConfiguration d M) =>
      singletonStepState (M := N) (d := d) schedule hpath presentations one
        (lineRestrict (M := M) (N := N) (d := d) embedding pair.1)
        (stepRestrict (M := M) (N := N) (d := d) embedding pair.2)) := by
  have htop : Measurable (fun pair : Definition73LinePhaseConfiguration d M ×
      (ℝ × Definition73LinePhaseConfiguration d M) =>
        lineRestrict (M := M) (N := N) (d := d) embedding pair.1) :=
    (measurable_lineRestrict (M := M) (N := N) (d := d) embedding).comp measurable_fst
  have hstep : Measurable (fun pair : Definition73LinePhaseConfiguration d M ×
      (ℝ × Definition73LinePhaseConfiguration d M) =>
        stepRestrict (M := M) (N := N) (d := d) embedding pair.2) :=
    (measurable_stepRestrict (M := M) (N := N) (d := d) embedding).comp measurable_snd
  exact measurable_curried_precompose
    (α := Definition73LinePhaseConfiguration d M × (ℝ × Definition73LinePhaseConfiguration d M))
    (β := Definition73LinePhaseConfiguration d N)
    (γ := ℝ × Definition73LinePhaseConfiguration d N)
    (δ := Definition73AllEdgeRealAssociatedVariables d N)
    (singletonStepState (M := N) (d := d) schedule hpath presentations one)
    (fun pair => lineRestrict (M := M) (N := N) (d := d) embedding pair.1)
    (fun pair => stepRestrict (M := M) (N := N) (d := d) embedding pair.2)
    (measurable_singletonStepState (M := N) (d := d) schedule hpath presentations one)
    htop hstep

/-- This compares against the already defined full recursive raw law.
The only mass-one law used is its existing deterministic zero-history seed. -/
private theorem singletonBackwardRegularState_map {M : RawIncidence}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d M) :
    (actualReverseLiveKernel schedule hpath presentations
        (⟨0, by omega⟩ : Fin M.atomCount) epsilon top).map
        (singletonStepState schedule hpath presentations one top) =
      backwardRegularStateKernel schedule hpath presentations epsilon top := by
  letI := isSFiniteKernel_backwardPrefixZero (d := d) hpath
  apply Measure.ext_of_lintegral _
  intro Q hQ
  rw [lintegral_map hQ
    (measurable_singletonStepState_fixed schedule hpath presentations one top)]
  rw [lintegral_backwardRegularStateKernel_terminalRawChart
    schedule hpath presentations (⟨0, by omega⟩ : Fin M.atomCount) one.symm epsilon top hQ]
  rw [backwardPrefixKernel_succ, backwardPrefixKernel_zero]
  have iterated := lintegral_backwardPrefixSuccessor
    schedule hpath presentations (⟨0, by omega⟩ : Fin M.atomCount) epsilon
    (backwardPrefixZero hpath) top
    (Q := fun pair => Q (terminalRawChart schedule hpath presentations
      (⟨0, by omega⟩ : Fin M.atomCount) one.symm pair.2))
    (hQ.comp ((terminalRawChart schedule hpath presentations
      (⟨0, by omega⟩ : Fin M.atomCount) one.symm).measurable.comp measurable_snd))
  letI : StandardBorelSpace (PhasePoint d) := inferInstance
  letI : StandardBorelSpace (Definition73LocalPhaseTimeOutput d) :=
    StandardBorelSpace.prod
  letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d M) :=
    StandardBorelSpace.pi_countable
  letI : StandardBorelSpace (Fin 0 → Definition73LocalPhaseTimeOutput d) :=
    StandardBorelSpace.pi_countable
  haveI : MeasurableSingletonClass (Definition73GrowingHistoryPrefix d M 0) := inferInstance
  simpa only [backwardPrefixZero, Kernel.deterministic_apply, lintegral_dirac,
    singletonStepState] using iterated.symm

/-- Public exact-coordinate consumer of the genuine one-atom backward
law. The reader uses the existing raw chart and complete zero-history
seed; no measure is defined by this comparison. -/
theorem singletonBackwardRegularState_map_explicit {M : RawIncidence}
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (one : M.atomCount = 1)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d M) :
    (actualReverseLiveKernel schedule hpath presentations
        (⟨0, by omega⟩ : Fin M.atomCount) epsilon top).map
        (fun step => terminalRawChart schedule hpath presentations
          (⟨0, by omega⟩ : Fin M.atomCount) one.symm
          (definition73GrowingHistoryAppend 0
            (backwardZeroHistory hpath step.2,
              (actualTopOutputPair schedule presentations
                (⟨0, by omega⟩ : Fin M.atomCount) top, step.1)))) =
      backwardRegularStateKernel schedule hpath presentations epsilon top :=
  singletonBackwardRegularState_map schedule hpath presentations one epsilon top

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "Free" => MoleculeData.incidence (generalCutOutputData data wellFormed selection true)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed selection true)
local notation "freeSchedule" => terminalOutputSchedule data wellFormed schedule last true
local notation "freeIndex" =>
  Fin.cast (Eq.symm (terminalFree_atomCount data wellFormed schedule last)) (0 : Fin 1)

/-- Keep the complete recovered free live tuple as the zero-history
bottom seed, then use the existing free terminal raw chart. -/
def terminalFreeStepState
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence) :
    Definition73AllEdgeRealAssociatedVariables d (Free) :=
  singletonStepState freeSchedule freePath
    (terminalFreePresentations data wellFormed schedule last presentations)
    (terminalFree_atomCount data wellFormed schedule last)
    (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) top)
    (stepRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) step)

/-- Joint measurability retains the original current top as a parameter
for arbitrary later joint tests, not just fixed-top test functions. -/
theorem measurable_terminalFreeStepState
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily) :
    Measurable (fun pair : Definition73LinePhaseConfiguration d data.incidence ×
        (ℝ × Definition73LinePhaseConfiguration d data.incidence) =>
      terminalFreeStepState data wellFormed schedule last hlast presentations pair.1 pair.2) :=
  measurable_singletonRestrictedStepState (M := data.incidence) (N := Free) (d := d)
    (terminalFreeLineEmbedding data wellFormed schedule last hlast)
    freeSchedule freePath (terminalFreePresentations data wellFormed schedule last presentations)
    (terminalFree_atomCount data wellFormed schedule last)

/-- The appended pair is the ORIGINAL ordered last output, read from
current top; the bottom seed uses recovered previous live and time is unchanged. -/
theorem terminalFreeStepState_eq_original_append
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (top : Definition73LinePhaseConfiguration d data.incidence)
    (step : ℝ × Definition73LinePhaseConfiguration d data.incidence) :
    terminalFreeStepState data wellFormed schedule last hlast presentations top step =
      terminalRawChart freeSchedule freePath
        (terminalFreePresentations data wellFormed schedule last presentations) freeIndex
        (Eq.symm (terminalFree_atomCount data wellFormed schedule last))
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory freePath
            (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) step.2),
            (actualTopOutputPair schedule presentations last top, step.1))) := by
  have owners := terminalFree_owners data wellFormed schedule last hlast presentations
  dsimp only at owners
  have pairEq :
      actualTopOutputPair freeSchedule
          (terminalFreePresentations data wellFormed schedule last presentations) freeIndex
          (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) top) =
        actualTopOutputPair schedule presentations last top := by
    exact congrArg (fun pair : data.incidence.Line × data.incidence.Line =>
      (top pair.1, top pair.2)) owners
  unfold terminalFreeStepState singletonStepState
  change terminalRawChart freeSchedule freePath
      (terminalFreePresentations data wellFormed schedule last presentations) freeIndex
      (Eq.symm (terminalFree_atomCount data wellFormed schedule last))
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory freePath
          (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) step.2),
          (actualTopOutputPair freeSchedule
            (terminalFreePresentations data wellFormed schedule last presentations) freeIndex
            (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) top),
            step.1))) = _
  rw [pairEq]

/-- Original terminal local law, mapped through the actual free-line
restriction and chart, equals the output's independently constructed FULL law. -/
theorem terminalFreeBackwardRegularState_map
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d data.incidence) :
    (actualReverseLiveKernel schedule wellFormed.linePathWellFormed presentations last
        epsilon top).map
        (terminalFreeStepState data wellFormed schedule last hlast presentations top) =
      backwardRegularStateKernel freeSchedule freePath
        (terminalFreePresentations data wellFormed schedule last presentations) epsilon
        (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) top) := by
  change (actualReverseLiveKernel schedule wellFormed.linePathWellFormed presentations last
      epsilon top).map
      (singletonStepState freeSchedule freePath
        (terminalFreePresentations data wellFormed schedule last presentations)
        (terminalFree_atomCount data wellFormed schedule last)
        (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) top) ∘
          stepRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast)) = _
  rw [← Measure.map_map
    (measurable_singletonStepState_fixed freeSchedule freePath
      (terminalFreePresentations data wellFormed schedule last presentations)
      (terminalFree_atomCount data wellFormed schedule last)
      (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) top))
    (measurable_stepRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast))]
  rw [terminalFree_actualReverseLiveKernel_map data wellFormed schedule last hlast
    presentations epsilon top]
  exact singletonBackwardRegularState_map freeSchedule freePath
    (terminalFreePresentations data wellFormed schedule last presentations)
    (terminalFree_atomCount data wellFormed schedule last) epsilon
    (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) top)

/-- SAME arbitrary full raw-state test, preserving signed time and all
free spectators. There is no asserted independence from discarded original data. -/
theorem lintegral_terminalFreeBackwardRegularState
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d (Free) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂backwardRegularStateKernel freeSchedule freePath
      (terminalFreePresentations data wellFormed schedule last presentations) epsilon
      (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) top)) =
      ∫⁻ step, Q (terminalFreeStepState data wellFormed schedule last hlast presentations top step)
        ∂actualReverseLiveKernel schedule wellFormed.linePathWellFormed presentations last
          epsilon top := by
  rw [← terminalFreeBackwardRegularState_map data wellFormed schedule last hlast
    presentations epsilon top]
  have hs : Measurable
      (terminalFreeStepState data wellFormed schedule last hlast presentations top) :=
    (measurable_singletonStepState_fixed (d := d) freeSchedule freePath
      (terminalFreePresentations data wellFormed schedule last presentations)
      (terminalFree_atomCount data wellFormed schedule last)
      (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) top)).comp
        (measurable_stepRestrict (d := d)
          (terminalFreeLineEmbedding data wellFormed schedule last hlast))
  exact lintegral_map hQ hs

end

end Boltzmann.Molecule.TerminalFreeBackwardKernel
