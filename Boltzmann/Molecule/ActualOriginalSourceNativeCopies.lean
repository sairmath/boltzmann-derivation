module

public import Boltzmann.Molecule.ActualNonownerNativeCopyFactor
public import Boltzmann.Molecule.ActualTerminalOrderedSource
public import Boltzmann.Molecule.Definition814ActualCutClassProduct

/-!
# Insert own-native copies into the SAME actual original source observable

At one specified actual terminal, override only original split-class bonds
whose owner is another terminal and whose literal STAR location is this
terminal. Every untouched original STAR, every other terminal/class bond,
the supplied original fixed phases and all original signed clocks remain.

At the actual owner-root tuple the override restores the original grouped
source pointwise. Insert its genuine finite Dirac product, then use the
proved own-native copy factor. The final theorem starts with the existing
original sourceMeasure and the SAME original all-edge/time Q, not a newly
assumed observable descent or a free-standing triple-integral interface.
No contact/radial source law or completed native single-atom kernel is
claimed. Ignored draft; ROOT alone compiles and promotes it.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOriginalSourceNativeCopies

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalOwnedChain ActualTerminalStarOrigin
open ActualTerminalCoordinateChart ActualTerminalBoundaryCausality
open ActualTerminalClassStarSource ActualTerminalRootGrouping ActualTerminalOrderedSource
open ActualNonownerNativeCopyFactor
open RawIncidence.OvSegment AffectedSegmentPorts
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree) (d : ℕ)

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance indexedVolume_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance groupedMeasure_sigmaFinite : SigmaFinite (groupedRootBlockMeasure tree d) := by
  letI : SigmaFinite (groupedUntouchedMeasure tree d) := Measure.pi.sigmaFinite _
  letI : SigmaFinite (groupedRootMeasure tree d) := Measure.pi.sigmaFinite _
  unfold groupedRootBlockMeasure
  infer_instance

/-- Override precisely the actual nonowner original bonds located here.
The original nonbond FREE and empty STAR block is untouched. -/
def overrideBlocks (block : PhaseBlocks tree d)
    (copies : NonOwnerBondAt tree terminal → PhasePoint d) : PhaseBlocks tree d :=
  (block.1, fun c bond =>
    if nonowner : classOwner tree c ≠ terminal then
      if located : bondTerminal tree c.val bond = terminal then
        copies ⟨⟨c, nonowner⟩, ⟨bond, located⟩⟩
      else block.2 c bond
    else block.2 c bond)

/-- Every untouched original coordinate is literally unchanged. -/
theorem overrideBlocks_untouched (block : PhaseBlocks tree d)
    (copies : NonOwnerBondAt tree terminal → PhasePoint d) (edge : UntouchedStar tree) :
    (overrideBlocks tree terminal d block copies).1 edge = block.1 edge := rfl

/-- A selected actual nonowner coordinate reads its supplied copy value. -/
theorem overrideBlocks_nonowner (block : PhaseBlocks tree d)
    (copies : NonOwnerBondAt tree terminal → PhasePoint d)
    (entry : NonOwnerBondAt tree terminal) :
    (overrideBlocks tree terminal d block copies).2 entry.1.val entry.2.val = copies entry := by
  simp only [overrideBlocks, dif_pos entry.1.property, dif_pos entry.2.property]

/-- Every other original class/bond coordinate is literally unchanged. -/
theorem overrideBlocks_outside (block : PhaseBlocks tree d)
    (copies : NonOwnerBondAt tree terminal → PhasePoint d)
    (c : OriginalSplitClass tree)
    (bond : OriginalBond (canonicalOriginalSegment wf.linePathWellFormed c.val))
    (outside : ¬ (classOwner tree c ≠ terminal ∧ bondTerminal tree c.val bond = terminal)) :
    (overrideBlocks tree terminal d block copies).2 c bond = block.2 c bond := by
  dsimp only [overrideBlocks]
  split_ifs with nonowner located
  · exact False.elim (outside ⟨nonowner, located⟩)
  · rfl
  · rfl

/-- At the SAME actual owner-root tuple, all overwritten coordinates agree
pointwise with the original grouped source. -/
theorem overrideBlocks_groupedRoots (grouped : GroupedRootBlocks tree d) :
    overrideBlocks tree terminal d (groupedBlockReader tree d grouped)
      (fun entry : NonOwnerBondAt tree terminal =>
        grouped.2 (classOwner tree entry.1.val) ⟨entry.1.val, rfl⟩) =
      groupedBlockReader tree d grouped := by
  apply Prod.ext
  · rfl
  · funext c bond
    dsimp only [overrideBlocks]
    split_ifs
    · change grouped.2 (classOwner tree c) ⟨c, rfl⟩ = (groupedRootJoin tree d grouped).2 c
      exact (groupedRootJoin_class tree d grouped c).symm
    · rfl
    · rfl

/-- The SAME actual original all-edge/time observable, with supplied fixed
phases and complete original signed-clock volume, now contains this
terminal's actual own-native copy factor. Only measurable Q is required;
its events, epsilon factors and other variables are not factored or erased. -/
theorem lintegral_originalState_nativeCopies
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) :
    (∫⁻ input, Q (allEdgeReader tree d originalFixed input.1, input.2)
      ∂sourceMeasure tree d) =
      ∫⁻ grouped, ∫⁻ times : data.incidence.Atom → ℝ, ∫⁻ copies,
        Q (allEdgeReader tree d originalFixed
          (overrideBlocks tree terminal d (groupedBlockReader tree d grouped) copies), times)
          ∂nativeCopyProduct tree terminal d
            (terminalFixedParameters tree d originalFixed
              (terminalMeasurableEquiv tree d
                (starReader tree d (groupedBlockReader tree d grouped), times)) terminal)
          ∂volume ∂groupedRootBlockMeasure tree d := by
  let sourceQ : SourceVariables tree d → ℝ≥0∞ :=
    fun input => Q (allEdgeReader tree d originalFixed input.1, input.2)
  have measurableSourceQ : Measurable sourceQ :=
    hQ.comp (((measurable_allEdgeReader tree d originalFixed).comp measurable_fst).prodMk
      measurable_snd)
  let reader : GroupedRootBlocks tree d × Definition73RealAtomTimes data.incidence →
      SourceVariables tree d := fun input => (groupedBlockReader tree d input.1, input.2)
  have preserving : MeasurePreserving reader
      ((groupedRootBlockMeasure tree d).prod
        (volume : Measure (Definition73RealAtomTimes data.incidence)))
      (sourceMeasure tree d) :=
    (measurePreserving_groupedBlockReader tree d).prod (MeasurePreserving.id _)
  calc
    _ = ∫⁻ input, sourceQ (reader input)
        ∂(groupedRootBlockMeasure tree d).prod
          (volume : Measure (Definition73RealAtomTimes data.incidence)) := by
      change (∫⁻ input, sourceQ input ∂sourceMeasure tree d) = _
      rw [← preserving.map_eq]
      exact lintegral_map measurableSourceQ preserving.measurable
    _ = ∫⁻ grouped, ∫⁻ times : data.incidence.Atom → ℝ,
        Q (allEdgeReader tree d originalFixed (groupedBlockReader tree d grouped), times)
          ∂volume ∂groupedRootBlockMeasure tree d :=
      lintegral_prod _ (measurableSourceQ.comp preserving.measurable).aemeasurable
    _ = ∫⁻ grouped, ∫⁻ times : data.incidence.Atom → ℝ, ∫⁻ copies,
        Q (allEdgeReader tree d originalFixed
          (overrideBlocks tree terminal d (groupedBlockReader tree d grouped) copies), times)
          ∂groupedCopyProduct tree terminal d grouped
          ∂volume ∂groupedRootBlockMeasure tree d := by
      apply lintegral_congr
      intro grouped
      apply lintegral_congr
      intro times
      unfold groupedCopyProduct
      simp_rw [definition814SerialResidualDirac_eq_dirac]
      rw [ActualCutClassProduct.finitePiDirac, lintegral_dirac,
        overrideBlocks_groupedRoots]
    _ = _ := lintegral_groupedSource_nativeCopyProduct tree terminal d originalFixed
      (fun grouped times copies => Q (allEdgeReader tree d originalFixed
        (overrideBlocks tree terminal d (groupedBlockReader tree d grouped) copies), times))

end

end Boltzmann.Molecule.ActualOriginalSourceNativeCopies
