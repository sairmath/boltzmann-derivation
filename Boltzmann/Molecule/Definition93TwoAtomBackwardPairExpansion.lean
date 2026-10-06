module

public import Boltzmann.Molecule.Definition93TwoAtomBackwardRawExpansion
public import Boltzmann.Molecule.Definition93ActualReverseLivePairIntegral

/-!
# The actual two-step backward source in native ordered-pair coordinates

Locked arXiv:2408.07818v3, Definition 7.3,
Remark 7.7 and Proposition 9.3(1), printed pages 78--79: the local native
pair expansion needed before the original mixed-fixed identification.

Unroll the EXISTING two-atom backward raw kernel, and apply its actual
one-step native pair formula twice. Each original scheduled kind chooses
its existing C reverse-contact or O unchanged-clock regular law. The first
kernel sees the full previous line tuple obtained by the literal last
update, not an independently chosen or aligned input. The displayed
terminal chart retains the SAME original test, both signed clocks, both
original ordered top pairs, and the original zero-history bottom seed.
Every spectator and empty line remains in that full seed.

This holds at every supplied complete original top tuple, for arbitrary
real epsilon and natural dimension, without atom-kind, contact, no-empty,
positivity, normalization, source-law or alignment premises. It is not an
original-top pair-volume chart or the mixed-fixed cut identity (9.26).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TwoAtomBackwardPairExpansion

open Classical MeasureTheory ProbabilityTheory
open BackwardPrefixBase BackwardPrefixSuccessor
open RegularJointBackwardAssembly TerminalFixedTopRawSurface
open TwoAtomBackwardRawExpansion ActualReverseLivePairIntegral CollisionJointReversal
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- The SAME full original raw-state test under the two actual native
ordered-pair laws. The literal line updates retain all original coordinates
and determine the next input before the original terminal decoder is used. -/
theorem lintegral_backwardRegularStateKernel_two_pair
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (two : M.atomCount = 2) (epsilon : ℝ)
    (top : Definition73LinePhaseConfiguration d M)
    {Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞} (hQ : Measurable Q) :
    let first : Fin M.atomCount := ⟨0, by omega⟩
    let last : Fin M.atomCount := ⟨1, by omega⟩
    let firstOwners := actualBottomOwnerPair schedule presentations first
    let lastOwners := actualBottomOwnerPair schedule presentations last
    let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
        (ℝ × (PhasePoint d × PhasePoint d)) :=
      fun kind => match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)
    (∫⁻ state, Q state ∂backwardRegularStateKernel schedule hpath presentations epsilon top) =
      ∫⁻ lastStep : ℝ × (PhasePoint d × PhasePoint d),
        let previous := Function.update (Function.update top lastOwners.1 lastStep.2.1)
          lastOwners.2 lastStep.2.2
        ∫⁻ firstStep : ℝ × (PhasePoint d × PhasePoint d),
          Q (terminalRawChart schedule hpath presentations last two.symm
            (definition73GrowingHistoryAppend 1
              (definition73GrowingHistoryAppend 0
                (backwardZeroHistory hpath
                  (Function.update (Function.update previous firstOwners.1 firstStep.2.1)
                    firstOwners.2 firstStep.2.2),
                  (actualTopOutputPair schedule presentations first previous, firstStep.1)),
                (actualTopOutputPair schedule presentations last top, lastStep.1))))
          ∂backward (M.atomKind (schedule.atomAt first))
            (actualTopOutputPair schedule presentations first previous)
        ∂backward (M.atomKind (schedule.atomAt last))
          (actualTopOutputPair schedule presentations last top) := by
  let first : Fin M.atomCount := ⟨0, by omega⟩
  let last : Fin M.atomCount := ⟨1, by omega⟩
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  let decode : Definition73GrowingHistoryPrefix d M 2 →
      Definition73AllEdgeRealAssociatedVariables d M :=
    terminalRawChart schedule hpath presentations last two.symm
  let test : (ℝ × Definition73LinePhaseConfiguration d M) ×
      (ℝ × Definition73LinePhaseConfiguration d M) → ℝ≥0∞ := fun pair =>
    Q (decode (definition73GrowingHistoryAppend 1
      (definition73GrowingHistoryAppend 0
        (backwardZeroHistory hpath pair.2.2,
          (actualTopOutputPair schedule presentations first pair.1.2, pair.2.1)),
        (actualTopOutputPair schedule presentations last top, pair.1.1))))
  have decode_measurable : Measurable decode :=
    (terminalRawChart schedule hpath presentations last two.symm).measurable
  have test_measurable : Measurable test :=
    hQ.comp (decode_measurable.comp
      ((measurable_definition73GrowingHistoryAppend (d := d) (M := M) 1).comp
        (((measurable_definition73GrowingHistoryAppend (d := d) (M := M) 0).comp
          (((measurable_backwardZeroHistory (d := d) hpath).comp
              (measurable_snd.comp measurable_snd)).prodMk
            (((measurable_actualTopOutputPair (d := d) schedule presentations first).comp
                (measurable_snd.comp measurable_fst)).prodMk
              (measurable_fst.comp measurable_snd)))).prodMk
          (measurable_const.prodMk (measurable_fst.comp measurable_fst)))))
  let firstKernel : Kernel (Definition73LinePhaseConfiguration d M)
      (ℝ × Definition73LinePhaseConfiguration d M) :=
    actualReverseLiveKernel schedule hpath presentations first epsilon
  letI : IsSFiniteKernel firstKernel :=
    isSFiniteKernel_actualReverseLiveKernel schedule hpath presentations first epsilon
  let conditional : Kernel (ℝ × Definition73LinePhaseConfiguration d M)
      (ℝ × Definition73LinePhaseConfiguration d M) :=
    firstKernel.comap Prod.snd measurable_snd
  letI : IsSFiniteKernel conditional := by
    dsimp only [conditional]
    infer_instance
  let H : (ℝ × Definition73LinePhaseConfiguration d M) → ℝ≥0∞ := fun lastStep =>
    ∫⁻ firstStep, test (lastStep, firstStep) ∂conditional lastStep
  have H_measurable : Measurable H :=
    test_measurable.lintegral_kernel_prod_right' (κ := conditional)
  change (∫⁻ state, Q state
      ∂backwardRegularStateKernel schedule hpath presentations epsilon top) =
    ∫⁻ lastStep : ℝ × (PhasePoint d × PhasePoint d),
      let previous := Function.update (Function.update top lastOwners.1 lastStep.2.1)
        lastOwners.2 lastStep.2.2
      ∫⁻ firstStep : ℝ × (PhasePoint d × PhasePoint d),
        test ((lastStep.1, previous),
          (firstStep.1,
            Function.update (Function.update previous firstOwners.1 firstStep.2.1)
              firstOwners.2 firstStep.2.2))
        ∂backward (M.atomKind (schedule.atomAt first))
          (actualTopOutputPair schedule presentations first previous)
      ∂backward (M.atomKind (schedule.atomAt last))
        (actualTopOutputPair schedule presentations last top)
  calc
    _ = ∫⁻ lastStep, H lastStep
        ∂actualReverseLiveKernel schedule hpath presentations last epsilon top := by
      simpa only [H, test, decode, conditional, firstKernel, Kernel.comap_apply] using
        lintegral_backwardRegularStateKernel_two schedule hpath presentations two epsilon top hQ
    _ = ∫⁻ lastStep : ℝ × (PhasePoint d × PhasePoint d),
        H (lastStep.1,
          Function.update (Function.update top lastOwners.1 lastStep.2.1)
            lastOwners.2 lastStep.2.2)
        ∂backward (M.atomKind (schedule.atomAt last))
          (actualTopOutputPair schedule presentations last top) :=
      lintegral_actualReverseLiveKernel_pair
        schedule hpath presentations last epsilon top H_measurable
    _ = _ := by
      apply lintegral_congr
      intro lastStep
      let previous := Function.update (Function.update top lastOwners.1 lastStep.2.1)
        lastOwners.2 lastStep.2.2
      have first_test_measurable : Measurable
          (fun firstStep : ℝ × Definition73LinePhaseConfiguration d M =>
            test ((lastStep.1, previous), firstStep)) :=
        test_measurable.comp (measurable_prodMk_left (x := (lastStep.1, previous)))
      change (∫⁻ firstStep, test ((lastStep.1, previous), firstStep)
        ∂actualReverseLiveKernel schedule hpath presentations first epsilon previous) = _
      exact lintegral_actualReverseLiveKernel_pair
        schedule hpath presentations first epsilon previous first_test_measurable

end

end Boltzmann.Molecule.TwoAtomBackwardPairExpansion
