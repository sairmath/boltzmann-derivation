module

public import Boltzmann.Molecule.Definition73BackwardSpectatorReconstruction
public import Boltzmann.Molecule.Definition814TerminalFreeLineEmbedding

/-!
# Full reverse-step reconstruction from the actual retained line law

The original reverse step changes only its two actual ordered owner lines.
When an injective target line carrier retains those owners, every omitted
original live coordinate is the SAME supplied top coordinate almost
everywhere on the actual original fiber. This follows from the existing
every-input reverse-step readback, with no positivity or support premise.

Extend the independently constructed target local law by these original
spectators and keep its signed time literally. The exact restriction law
and the derived almost-everywhere inverse give the FULL original measure,
not only its retained marginal. Arbitrary full-step tests are preserved.

The terminal free-output instance obtains all finite owner/kind alignment
from its actual cut geometry and original-rank schedule. Neither native cut
composition nor commutation with the raw cut-output chart is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ReverseLiveSpectatorReconstruction

open Classical MeasureTheory ProbabilityTheory
open LiveLineRestriction BackwardSpectatorReconstruction
open BackwardPrefixSuccessor BackwardPrefixReadback
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open TerminalCutSchedule TerminalFreeLineEmbedding
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M N : RawIncidence} {d : ℕ}

/-- Retain the target signed clock and restore only omitted original
live coordinates from the SAME supplied original top. -/
def stepExtend (e : N.Line ↪ M.Line)
    (top : Definition73LinePhaseConfiguration d M)
    (small : ℝ × Definition73LinePhaseConfiguration d N) :
    ℝ × Definition73LinePhaseConfiguration d M :=
  (small.1, lineExtend e top small.2)

theorem measurable_stepExtend (e : N.Line ↪ M.Line) :
    Measurable (fun pair : Definition73LinePhaseConfiguration d M ×
        (ℝ × Definition73LinePhaseConfiguration d N) =>
      stepExtend e pair.1 pair.2) :=
  (measurable_fst.comp measurable_snd).prodMk
    ((measurable_lineExtend e).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- Every target coordinate, including time, survives extension and
restriction pointwise; no measure or top-support premise is involved. -/
theorem stepRestrict_stepExtend (e : N.Line ↪ M.Line)
    (top : Definition73LinePhaseConfiguration d M)
    (small : ℝ × Definition73LinePhaseConfiguration d N) :
    stepRestrict e (stepExtend e top small) = small := by
  apply Prod.ext
  · rfl
  exact lineRestrict_lineExtend e top small.2

/-- The source inverse is DERIVED on every actual fiber from owner
retention and the existing reverse-step spectator readback. -/
theorem actualReverseLiveKernel_ae_extend_restrict (e : N.Line ↪ M.Line)
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (index : Fin M.atomCount)
    (retained :
      (actualBottomOwnerPair schedule presentations index).1 ∈ Set.range e ∧
      (actualBottomOwnerPair schedule presentations index).2 ∈ Set.range e)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d M) :
    ∀ᵐ step ∂actualReverseLiveKernel schedule hpath presentations index epsilon top,
      stepExtend e top (stepRestrict e step) = step := by
  filter_upwards [ae_actualReverseLiveKernel_restore
    schedule hpath presentations index epsilon top] with step restored
  apply Prod.ext
  · rfl
  change lineExtend e top (lineRestrict e step.2) = step.2
  apply lineExtend_lineRestrict e top step.2
  intro line omitted
  have first : line ≠ (actualBottomOwnerPair schedule presentations index).1 := by
    intro same
    exact omitted (same.symm ▸ retained.1)
  have second : line ≠ (actualBottomOwnerPair schedule presentations index).2 := by
    intro same
    exact omitted (same.symm ▸ retained.2)
  have readback := congrFun restored line
  simpa only [restoreOwnerPair, Function.update_of_ne second, Function.update_of_ne first]
    using readback

/-- The FULL original local reverse law is the independently constructed
target local law with its omitted original spectators restored. Only exact
finite owner/kind alignment is assumed, never a source or support equation. -/
theorem actualReverseLiveKernel_eq_map_extend (e : N.Line ↪ M.Line)
    (sourceSchedule : M.Definition73AtomLinearization) (sourcePath : M.LinePathWellFormed)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (sourceIndex : Fin M.atomCount)
    (targetSchedule : N.Definition73AtomLinearization) (targetPath : N.LinePathWellFormed)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (targetIndex : Fin N.atomCount)
    (owners :
      (e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).1,
        e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).2) =
      actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex)
    (kind : M.atomKind (sourceSchedule.atomAt sourceIndex) =
      N.atomKind (targetSchedule.atomAt targetIndex))
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d M) :
    actualReverseLiveKernel sourceSchedule sourcePath sourcePresentations sourceIndex epsilon top =
      (actualReverseLiveKernel targetSchedule targetPath targetPresentations targetIndex
        epsilon (lineRestrict e top)).map (stepExtend e top) := by
  have retained :
      (actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex).1 ∈ Set.range e ∧
      (actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex).2 ∈ Set.range e := by
    constructor
    · exact ⟨(actualBottomOwnerPair targetSchedule targetPresentations targetIndex).1,
        congrArg Prod.fst owners⟩
    · exact ⟨(actualBottomOwnerPair targetSchedule targetPresentations targetIndex).2,
        congrArg Prod.snd owners⟩
  have inverse := actualReverseLiveKernel_ae_extend_restrict e sourceSchedule sourcePath
    sourcePresentations sourceIndex retained epsilon top
  calc
    _ = (actualReverseLiveKernel sourceSchedule sourcePath sourcePresentations sourceIndex
        epsilon top).map (stepExtend e top ∘ stepRestrict e) := by
      exact ((Measure.map_congr inverse).trans Measure.map_id).symm
    _ = ((actualReverseLiveKernel sourceSchedule sourcePath sourcePresentations sourceIndex
        epsilon top).map (stepRestrict e)).map (stepExtend e top) :=
      (Measure.map_map ((measurable_stepExtend e).comp measurable_prodMk_left)
        (measurable_stepRestrict e)).symm
    _ = _ := by
      rw [actualReverseLiveKernel_map_restrict e sourceSchedule sourcePath sourcePresentations
        sourceIndex targetSchedule targetPath targetPresentations targetIndex owners kind epsilon top]

/-- SAME arbitrary original full-step test, including omitted coordinates
and the complete signed clock; neither fiber is normalized. -/
theorem lintegral_actualReverseLiveKernel_extend (e : N.Line ↪ M.Line)
    (sourceSchedule : M.Definition73AtomLinearization) (sourcePath : M.LinePathWellFormed)
    (sourcePresentations : M.Definition73AtomBranchPresentationFamily)
    (sourceIndex : Fin M.atomCount)
    (targetSchedule : N.Definition73AtomLinearization) (targetPath : N.LinePathWellFormed)
    (targetPresentations : N.Definition73AtomBranchPresentationFamily)
    (targetIndex : Fin N.atomCount)
    (owners :
      (e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).1,
        e (actualBottomOwnerPair targetSchedule targetPresentations targetIndex).2) =
      actualBottomOwnerPair sourceSchedule sourcePresentations sourceIndex)
    (kind : M.atomKind (sourceSchedule.atomAt sourceIndex) =
      N.atomKind (targetSchedule.atomAt targetIndex))
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d M)
    {Q : ℝ × Definition73LinePhaseConfiguration d M → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ step, Q step
      ∂actualReverseLiveKernel sourceSchedule sourcePath sourcePresentations sourceIndex
        epsilon top) =
      ∫⁻ small, Q (stepExtend e top small)
        ∂actualReverseLiveKernel targetSchedule targetPath targetPresentations targetIndex
          epsilon (lineRestrict e top) := by
  rw [actualReverseLiveKernel_eq_map_extend e sourceSchedule sourcePath sourcePresentations
    sourceIndex targetSchedule targetPath targetPresentations targetIndex owners kind epsilon top]
  exact lintegral_map hQ ((measurable_stepExtend e).comp measurable_prodMk_left)

variable (data : MoleculeData) (wellFormed : data.WellFormed)
  (schedule : data.incidence.Definition73AtomLinearization)
  (last : Fin data.incidence.atomCount)

local notation "selection" => ({schedule.atomAt last} : Finset data.incidence.Atom)
local notation "freePath" =>
  MoleculeData.WellFormed.linePathWellFormed
    (generalCutOutputData_wellFormed data wellFormed selection true)
local notation "freeSchedule" => terminalOutputSchedule data wellFormed schedule last true
local notation "freeIndex" =>
  Fin.cast (Eq.symm (terminalFree_atomCount data wellFormed schedule last)) (0 : Fin 1)

/-- For the ACTUAL terminal free output, all ordered-owner and atom-kind
alignment comes from its literal geometry and original-rank schedule. -/
theorem terminalFree_actualReverseLiveKernel_eq_map_extend
    (hlast : last.val + 1 = data.incidence.atomCount)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (top : Definition73LinePhaseConfiguration d data.incidence) :
    actualReverseLiveKernel schedule wellFormed.linePathWellFormed presentations last epsilon top =
      (actualReverseLiveKernel freeSchedule freePath
        (terminalFreePresentations data wellFormed schedule last presentations) freeIndex epsilon
        (lineRestrict (terminalFreeLineEmbedding data wellFormed schedule last hlast) top)).map
          (stepExtend (terminalFreeLineEmbedding data wellFormed schedule last hlast) top) :=
  actualReverseLiveKernel_eq_map_extend
    (terminalFreeLineEmbedding data wellFormed schedule last hlast)
    schedule wellFormed.linePathWellFormed presentations last freeSchedule freePath
    (terminalFreePresentations data wellFormed schedule last presentations) freeIndex
    (terminalFree_owners data wellFormed schedule last hlast presentations)
    (terminalFree_kind data wellFormed schedule last) epsilon top

end

end Boltzmann.Molecule.ReverseLiveSpectatorReconstruction
