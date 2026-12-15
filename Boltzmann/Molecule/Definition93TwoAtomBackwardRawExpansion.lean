module

public import Boltzmann.Molecule.Definition73TerminalRawChartIntegration

/-!
# The actual two-step backward raw-state expansion

Locked arXiv:2408.07818v3, Proposition 9.3(1),
printed pages 78--79, the finite recursive prerequisite for the local
two-contact source formula underlying (9.26).

For ANY original schedule with exactly two atoms and EVERY complete top
line tuple, unroll the EXISTING backward raw kernel twice. The last actual
reverse live step supplies the full previous live tuple to the first
actual reverse live step. The actual zero-history seed retains every
original bottom coordinate, including spectator and empty lines. The two
literal appends retain the original ordered top pairs and signed clocks,
and the existing terminal raw chart reconstructs the SAME original state.

Both actual C/O choices remain those of the original schedule. No
positivity, fullness, no-empty, terminal-top shape, source identity,
prescribed marginal, probability normalization or contact premise is used.
This is an exact two-step recursion formula, not the two-atom top carrier
chart, a new schedule theorem, a fixed-bottom disintegration, or the full
mixed-fixed cutting identity (9.26).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TwoAtomBackwardRawExpansion

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixBase BackwardPrefixSuccessor BackwardPrefixJoint
open RegularJointBackwardAssembly TerminalFixedTopRawSurface TerminalRawChartIntegration
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The SAME arbitrary measurable nonnegative original-state test, at
EVERY original top tuple. The first reversed step is conditioned on the
full previous live tuple drawn by the last reversed step, not on a new
independent phase configuration. All signed clocks and original lines
remain in the displayed existing terminal-chart decoder. -/
theorem lintegral_backwardRegularStateKernel_two
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (two : M.atomCount = 2) (epsilon : ℝ)
    (top : Definition73LinePhaseConfiguration d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let first : Fin M.atomCount := ⟨0, by omega⟩
    let last : Fin M.atomCount := ⟨1, by omega⟩
    (∫⁻ state, Q state ∂backwardRegularStateKernel schedule hpath presentations epsilon top) =
      ∫⁻ lastStep, ∫⁻ firstStep,
        Q (terminalRawChart schedule hpath presentations last two.symm
          (definition73GrowingHistoryAppend 1
            (definition73GrowingHistoryAppend 0
              (backwardZeroHistory hpath firstStep.2,
                (actualTopOutputPair schedule presentations first lastStep.2, firstStep.1)),
              (actualTopOutputPair schedule presentations last top, lastStep.1))))
          ∂actualReverseLiveKernel schedule hpath presentations first epsilon lastStep.2
          ∂actualReverseLiveKernel schedule hpath presentations last epsilon top := by
  let first : Fin M.atomCount := ⟨0, by omega⟩
  let last : Fin M.atomCount := ⟨1, by omega⟩
  let decode : Definition73GrowingHistoryPrefix d M 2 →
      Definition73AllEdgeRealAssociatedVariables d M :=
    terminalRawChart schedule hpath presentations last two.symm
  have decode_measurable : Measurable decode :=
    (terminalRawChart schedule hpath presentations last two.symm).measurable
  let previous := backwardPrefixKernel (d := d)
    schedule hpath presentations epsilon 1 (by omega)
  letI : IsSFiniteKernel previous :=
    isSFiniteKernel_backwardPrefixKernel schedule hpath presentations epsilon 1 (by omega)
  letI : IsSFiniteKernel (backwardPrefixZero (d := d) hpath) :=
    isSFiniteKernel_backwardPrefixZero hpath
  have last_test_measurable : Measurable
      (fun pair : Definition73LinePhaseConfiguration d M ×
        Definition73GrowingHistoryPrefix d M 2 => Q (decode pair.2)) :=
    hQ.comp (decode_measurable.comp measurable_snd)
  calc
    _ = ∫⁻ history, Q (decode history)
        ∂backwardPrefixKernel schedule hpath presentations epsilon 2 (by omega) top :=
      lintegral_backwardRegularStateKernel_terminalRawChart
        schedule hpath presentations last two.symm epsilon top hQ
    _ = ∫⁻ lastStep, ∫⁻ past,
        Q (decode (definition73GrowingHistoryAppend 1
          (past, (actualTopOutputPair schedule presentations last top, lastStep.1))))
          ∂previous lastStep.2
          ∂actualReverseLiveKernel schedule hpath presentations last epsilon top := by
      rw [backwardPrefixKernel_succ]
      exact lintegral_backwardPrefixSuccessor
        schedule hpath presentations last epsilon previous top
        (Q := fun pair => Q (decode pair.2)) last_test_measurable
    _ = _ := by
      apply lintegral_congr
      intro lastStep
      have first_test_measurable : Measurable
          (fun pair : Definition73LinePhaseConfiguration d M ×
            Definition73GrowingHistoryPrefix d M 1 =>
              Q (decode (definition73GrowingHistoryAppend 1
                (pair.2,
                  (actualTopOutputPair schedule presentations last top, lastStep.1))))) :=
        hQ.comp (decode_measurable.comp
          ((measurable_definition73GrowingHistoryAppend (d := d) (M := M) 1).comp
            (measurable_snd.prodMk measurable_const)))
      change (∫⁻ past,
          Q (decode (definition73GrowingHistoryAppend 1
            (past, (actualTopOutputPair schedule presentations last top, lastStep.1))))
            ∂backwardPrefixKernel schedule hpath presentations epsilon 1 (by omega)
              lastStep.2) = _
      rw [backwardPrefixKernel_succ, backwardPrefixKernel_zero]
      have first_expansion := lintegral_backwardPrefixSuccessor
        schedule hpath presentations first epsilon (backwardPrefixZero hpath) lastStep.2
        (Q := fun pair => Q (decode (definition73GrowingHistoryAppend 1
          (pair.2, (actualTopOutputPair schedule presentations last top, lastStep.1)))))
        first_test_measurable
      letI : StandardBorelSpace (PhasePoint d) := inferInstance
      letI : StandardBorelSpace (Definition73LocalPhaseTimeOutput d) :=
        StandardBorelSpace.prod
      letI : StandardBorelSpace (Definition73BottomEndPhaseConfiguration d M) :=
        StandardBorelSpace.pi_countable
      letI : StandardBorelSpace (Fin 0 → Definition73LocalPhaseTimeOutput d) :=
        StandardBorelSpace.pi_countable
      haveI : MeasurableSingletonClass (Definition73GrowingHistoryPrefix d M 0) := inferInstance
      simpa only [first, backwardPrefixZero, Kernel.deterministic_apply, lintegral_dirac]
        using first_expansion

end

end Boltzmann.Molecule.TwoAtomBackwardRawExpansion
