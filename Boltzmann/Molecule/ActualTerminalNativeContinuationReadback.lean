module

public import Boltzmann.Molecule.ActualTerminalNativeRootRecovery

/-!
# The native local vector and the SAME updated whole-source continuation

Recovering the local root is not permission to freeze later copies. Replace
both actual local root blocks inside the complete grouped original source.
Earlier roots remain the same by their proved owner order; the current
terminal STAR reader becomes exactly the independently sampled native vector.
The joint integral retains the complete original observable and local factor
together, with every original fixed parameter and signed clock unchanged.

This is an exact vector-source substitution for the Section 9 local contact
consumer, not yet that contact-kernel identification or a profile limit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalNativeContinuationReadback

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalRootGrouping ActualTerminalStarBlocks
open ActualTerminalStarOrigin
open ActualTerminalClassStarSource ActualTerminalNativeVectorLaw
open ActualTerminalNativeRootRecovery
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree) (d : ℕ)

/-- Change the actual local native roots, not the later dependent source states. -/
def replaceGrouped (grouped : GroupedRootBlocks tree d)
    (input : RootInput tree terminal d) : GroupedRootBlocks tree d :=
  (Function.update grouped.1 terminal input.1,
    Function.update grouped.2 terminal input.2)

theorem measurable_replaceGrouped (grouped : GroupedRootBlocks tree d) :
    Measurable (replaceGrouped tree terminal d grouped) :=
  ((measurable_update grouped.1).comp measurable_fst).prodMk
    ((measurable_update grouped.2).comp measurable_snd)

theorem earlierRoots_replaceGrouped (grouped : GroupedRootBlocks tree d)
    (input : RootInput tree terminal d) :
    earlierRoots tree terminal d (replaceGrouped tree terminal d grouped input) =
      earlierRoots tree terminal d grouped := by
  funext edgeClass
  have different : classOwner tree edgeClass.val ≠ terminal := by
    intro same
    have before := edgeClass.property
    rw [same] at before
    exact (lt_irrefl _ before)
  exact congrFun (Function.update_of_ne different input.2 grouped.2)
    ⟨edgeClass.val, rfl⟩

/-- Read the current terminal from the SAME updated whole original source. -/
theorem terminalReader_replaceGrouped (grouped : GroupedRootBlocks tree d)
    (input : RootInput tree terminal d) :
    terminalPhaseEquiv tree d terminal
        (blockRootReader tree terminal d (earlierRoots tree terminal d grouped) input) =
      fun edge => starReader tree d
        (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input))
        (terminalStarSigmaEquiv tree ⟨terminal, edge⟩) := by
  have localRead := blockRootReader_grouped tree terminal d
    (replaceGrouped tree terminal d grouped input)
  rw [earlierRoots_replaceGrouped] at localRead
  have ownRead :
      ((replaceGrouped tree terminal d grouped input).1 terminal,
        (replaceGrouped tree terminal d grouped input).2 terminal) = input := by
    simp only [replaceGrouped, Function.update_self]
  rw [ownRead] at localRead
  exact (congrArg (terminalPhaseEquiv tree d terminal) localRead).trans
    (terminalPhaseEquiv_grouped tree d terminal
      (replaceGrouped tree terminal d grouped input))

/-- Actual current STAR data recover the local roots pointwise; no off-image
right inverse on arbitrary STAR tuples is asserted. -/
theorem rootRecover_updated_terminal (grouped : GroupedRootBlocks tree d)
    (input : RootInput tree terminal d) :
    rootRecover tree terminal d (fun edge => starReader tree d
      (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input))
      (terminalStarSigmaEquiv tree ⟨terminal, edge⟩)) = input := by
  rw [← terminalReader_replaceGrouped]
  exact rootRecover_terminalReader tree terminal d _ input

/-- Both the actual local factor and its complete later-dependent continuation
are paired on one native vector law. No factorization or new source premise. -/
theorem lintegral_actual_complete_continuation_native
    (grouped : GroupedRootBlocks tree d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : Definition73RealAtomTimes data.incidence)
    (F : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
      Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ input,
      F ((allEdgeReader tree d fixed
          (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input)), times),
        fun edge => starReader tree d
          (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input))
          (terminalStarSigmaEquiv tree ⟨terminal, edge⟩))
      ∂rootMeasure tree terminal d) =
      ∫⁻ phases,
        F ((allEdgeReader tree d fixed
            (groupedBlockReader tree d (replaceGrouped tree terminal d grouped
              (rootRecover tree terminal d phases))), times), phases)
        ∂vectorMeasure tree terminal d (earlierRoots tree terminal d grouped) := by
  let originalState (input : RootInput tree terminal d) :
      Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (allEdgeReader tree d fixed
      (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input)), times)
  have stateMeasurable : Measurable originalState :=
    ((measurable_allEdgeReader tree d fixed).comp
      ((measurable_groupedBlockReader tree d).comp
        (measurable_replaceGrouped tree terminal d grouped))).prodMk measurable_const
  let H : RootInput tree terminal d ×
      Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence → ℝ≥0∞ :=
    fun pair => F (originalState pair.1, pair.2)
  have hH : Measurable H :=
    hF.comp ((stateMeasurable.comp measurable_fst).prodMk measurable_snd)
  refine Eq.trans ?_ (lintegral_native_with_recovered_roots tree terminal d
    (earlierRoots tree terminal d grouped) H hH).symm
  apply lintegral_congr
  intro input
  change F (originalState input, _) = F (originalState input, _)
  rw [terminalReader_replaceGrouped]

end

end Boltzmann.Molecule.ActualTerminalNativeContinuationReadback
