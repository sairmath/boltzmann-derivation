module

public import Boltzmann.Molecule.ActualTerminalNativeOContinuation
public import Boltzmann.Molecule.ActualTerminalNativeContinuationReadback

/-!
# Actual one-fixed O vector sampling with the complete continuation

Choose the actual one-fixed O presentation and its complementary root tags
once, before any dimension, grouped source, original fixed tuple, full signed
clock tuple or joint test. The already proved native vector normalization is
then composed with the pointwise local-root recovery and whole-source update.
The right side explicitly replaces the SAME grouped local roots by the
one-phase or two-phase input; later copied-boundary dependence stays inside F.

This is the finite native vector-source continuation needed before the local
contact operator application. It does not assert a radial/contact law, a
profile limit, or the full (9.66). The same-tag branch is not discarded.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualOneFixedNativeContinuation

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalRootGrouping ActualTerminalStarBlocks
open ActualTerminalStarOrigin ActualTerminalClassStarSource ActualTerminalNativeVectorLaw
open ActualNonownerNativeCopyFactor ActualThreeNativePairing
open ActualTerminalNativeRootRecovery ActualTerminalNativeContinuationReadback
open ActualTerminalNativeOContinuation
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed}
  (tree : CutTree data wf) (terminal : TerminalComponent tree)

/-- Internal composition of the two existing source laws. Its sampling law is
discharged below by the actual complementary-tag normalization, never exposed
as an additional premise of the actual molecule consumer. -/
private theorem lintegral_complete_continuation_sample
    (d : ℕ) (grouped : GroupedRootBlocks tree d)
    (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (times : Definition73RealAtomTimes data.incidence)
    (F : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
      Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence → ℝ≥0∞)
    (hF : Measurable F) {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (sample : X → RootInput tree terminal d)
    (sampling : MeasurePreserving
      (fun x => terminalPhaseEquiv tree d terminal
        (blockRootReader tree terminal d (earlierRoots tree terminal d grouped) (sample x)))
      μ (vectorMeasure tree terminal d (earlierRoots tree terminal d grouped))) :
    (∫⁻ input,
      F ((allEdgeReader tree d fixed
          (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input)), times),
        fun edge => starReader tree d
          (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input))
          (terminalStarSigmaEquiv tree ⟨terminal, edge⟩))
      ∂rootMeasure tree terminal d) =
      ∫⁻ x,
        F ((allEdgeReader tree d fixed
            (groupedBlockReader tree d (replaceGrouped tree terminal d grouped (sample x))), times),
          terminalPhaseEquiv tree d terminal
            (blockRootReader tree terminal d (earlierRoots tree terminal d grouped) (sample x)))
        ∂μ := by
  let originalState (input : RootInput tree terminal d) :
      Definition73AllEdgeRealAssociatedVariables d data.incidence :=
    (allEdgeReader tree d fixed
      (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input)), times)
  have stateMeasurable : Measurable originalState :=
    ((measurable_allEdgeReader tree d fixed).comp
      ((measurable_groupedBlockReader tree d).comp
        (measurable_replaceGrouped tree terminal d grouped))).prodMk measurable_const
  let H : Definition73StarPhaseConfiguration d
      (terminalData tree terminal).incidence → ℝ≥0∞ :=
    fun phases => F (originalState (rootRecover tree terminal d phases), phases)
  have hH : Measurable H :=
    hF.comp ((stateMeasurable.comp (measurable_rootRecover tree terminal d)).prodMk measurable_id)
  refine (lintegral_actual_complete_continuation_native tree terminal d
    grouped fixed times F hF).trans ?_
  change (∫⁻ phases, H phases ∂vectorMeasure tree terminal d
      (earlierRoots tree terminal d grouped)) = _
  refine (sampling.lintegral_comp hH).symm.trans ?_
  apply lintegral_congr
  intro x
  change F (originalState (rootRecover tree terminal d
      (terminalPhaseEquiv tree d terminal
        (blockRootReader tree terminal d (earlierRoots tree terminal d grouped) (sample x)))), _) =
    F (originalState (sample x), _)
  rw [rootRecover_terminalReader]

/-- A genuine actual whole-{3} terminal gives one or two phase-volume
integrals of the SAME complete original-state/local-STAR test. The original
fixed tuple and every original signed clock are retained, and all presentation
and tag witnesses are selected before any analytical parameters. -/
theorem exists_actual_complete_continuation_one_or_two_phases
    (shape : (terminalData tree terminal).incidence.PieceIsThree Finset.univ Finset.univ)
    (copy : NonOwnerBondAt tree terminal)
    (original : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily) :
    ∃ (atom : (terminalData tree terminal).incidence.Atom)
      (presentations : (terminalData tree terminal).incidence.Definition73AtomBranchPresentationFamily)
      (side : Side)
      (bottom top : Definition73StarEdge (terminalData tree terminal).incidence)
      (first second : LocalRootTag tree terminal),
      (terminalData tree terminal).incidence.atomKind atom = .O ∧
      (nativeFixed tree terminal copy).val =
        (if side = .bottom then (presentations atom).bottomEdgeAtSlot 0
          else (presentations atom).topEdgeAtSlot 0) ∧
      (nativeStar tree terminal copy).val =
        (if side = .bottom then (presentations atom).topEdgeAtSlot 0
          else (presentations atom).bottomEdgeAtSlot 0) ∧
      bottom.val = (presentations atom).bottomEdgeAtSlot 1 ∧
      top.val = (presentations atom).topEdgeAtSlot 1 ∧
      (∀ tag : LocalRootTag tree terminal, tag = first ∨ tag = second) ∧
      (Direct (original atom) (presentations atom) ∨
        SimultaneouslySwapped (original atom) (presentations atom)) ∧
      (∀ (d : ℕ) (earlier : EarlierClass tree terminal → PhasePoint d)
        (input : RootInput tree terminal d),
        (terminalPhaseEquiv tree d terminal (blockRootReader tree terminal d earlier input) bottom,
         terminalPhaseEquiv tree d terminal (blockRootReader tree terminal d earlier input) top) =
          (Sum.elim input.1 input.2 first, Sum.elim input.1 input.2 second)) ∧
      (∀ (d : ℕ) (grouped : GroupedRootBlocks tree d)
        (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (times : Definition73RealAtomTimes data.incidence)
        (F : Definition73AllEdgeRealAssociatedVariables d data.incidence ×
          Definition73StarPhaseConfiguration d (terminalData tree terminal).incidence → ℝ≥0∞),
        Measurable F →
        (first = second →
          (∫⁻ input,
            F ((allEdgeReader tree d fixed
                (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input)), times),
              fun edge => starReader tree d
                (groupedBlockReader tree d (replaceGrouped tree terminal d grouped input))
                (terminalStarSigmaEquiv tree ⟨terminal, edge⟩))
            ∂rootMeasure tree terminal d) =
            ∫⁻ phase,
              F ((allEdgeReader tree d fixed
                  (groupedBlockReader tree d (replaceGrouped tree terminal d grouped
                    (onePhaseInput tree terminal d phase))), times),
                terminalPhaseEquiv tree d terminal
                  (blockRootReader tree terminal d (earlierRoots tree terminal d grouped)
                    (onePhaseInput tree terminal d phase)))
              ∂(volume : Measure (PhasePoint d))) ∧
        (first ≠ second →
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
                    (twoPhaseInput tree terminal first d phases))), times),
                terminalPhaseEquiv tree d terminal
                  (blockRootReader tree terminal d (earlierRoots tree terminal d grouped)
                    (twoPhaseInput tree terminal first d phases)))
              ∂((volume : Measure (PhasePoint d)).prod volume))) := by
  obtain ⟨atom, presentations, side, bottom, top, first, second, kind, anchor, mate,
    bottomSlot, topSlot, exhausts, comparison, pairRead, nativeLaw⟩ :=
    exists_complementary_phase_normalization tree terminal shape copy original
  refine ⟨atom, presentations, side, bottom, top, first, second, kind, anchor, mate,
    bottomSlot, topSlot, exhausts, comparison, pairRead, ?_⟩
  intro d grouped fixed times F hF
  constructor
  · intro same
    exact lintegral_complete_continuation_sample tree terminal d grouped fixed times F hF
      volume (onePhaseInput tree terminal d)
      ((nativeLaw d (earlierRoots tree terminal d grouped)).1 same)
  · intro different
    exact lintegral_complete_continuation_sample tree terminal d grouped fixed times F hF
      ((volume : Measure (PhasePoint d)).prod volume) (twoPhaseInput tree terminal first d)
      ((nativeLaw d (earlierRoots tree terminal d grouped)).2 different)

end

end Boltzmann.Molecule.ActualOneFixedNativeContinuation
