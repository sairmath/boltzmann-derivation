module

public import Boltzmann.Molecule.ActualTerminalNativeRealPairing
public import Boltzmann.Molecule.FiniteRealUpdateIntegral
public import Boltzmann.Molecule.ActualTerminalOrderedJointPairing

/-!
# Actual finite terminal native partial-law integration

The actual free-before-fixed terminal enumeration retains every component,
including empty edges. Each native law is the independently defined chain
and earlier-root copy product at the CURRENT complete family. The real
continuation is not factored and all signed clocks stay inside their block.
The original fixed tuple remains unchanged and is integrated outermost.

This substitutes the native partial laws in the existing ordered source
pairing. The actual canonical profile consumer supplies measurability and
the existing original joint L1. The list substitution itself needs no L1;
only its final product/ordered comparison uses genuine Fubini. No source,
copied-anchor, normalization or kernel premise is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualTerminalNativeOrderedPairing

open Classical MeasureTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder
open ActualTerminalAtomPartition ActualTerminalOwnedChain ActualTerminalRootGrouping
open ActualTerminalNativeVectorLaw ActualTerminalOrderedSource
open ActualTerminalNativeRootRecovery ActualTerminalNativeRealPairing

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} (tree : CutTree data wf) (d : ℕ)

private abbrev Blocks := ∀ terminal : TerminalComponent tree, TerminalBlock tree d terminal
private abbrev Fixed := Definition73FixedPhaseConfiguration d data.incidence

private instance phaseVolume_sigmaFinite : SigmaFinite (volume : Measure (PhasePoint d)) := by
  change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
  infer_instance

private instance phasePi_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → PhasePoint d)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance realPi_sigmaFinite (I : Type*) [Fintype I] :
    SigmaFinite (volume : Measure (I → ℝ)) := by
  rw [volume_pi]
  exact Measure.pi.sigmaFinite _

private instance terminal_sigmaFinite (terminal : TerminalComponent tree) :
    SigmaFinite (terminalMeasure tree d terminal) := by
  unfold terminalMeasure terminalPhaseMeasure
  infer_instance

/-- Direct real integration against each actual terminal STAR vector law
and full local clocks, recovering only that coordinate for the continuation. -/
def nativeUpdates : List (TerminalComponent tree) →
    (Fixed (data := data) d × Blocks tree d → ℝ) →
    Fixed (data := data) d × Blocks tree d → ℝ
  | [], Q, input => Q input
  | terminal :: rest, Q, input =>
      ∫ native, nativeUpdates rest Q
        (input.1, Function.update input.2 terminal
          (rootRecover tree terminal d native.1, native.2))
        ∂(vectorMeasure tree terminal d
            (fun edgeClass => (input.2 (classOwner tree edgeClass.val)).1.2
              ⟨edgeClass.val, rfl⟩)).prod
          (volume : Measure (Definition73RealAtomTimes (terminalData tree terminal).incidence))

/-- Finite substitution derives continuation measurability from the
independent-root representation; native laws are never declared independent. -/
theorem nativeUpdates_eq_rootUpdates
    (order : List (TerminalComponent tree))
    (Q : Fixed (data := data) d × Blocks tree d → ℝ) (hQ : Measurable Q)
    (input : Fixed (data := data) d × Blocks tree d) :
    nativeUpdates tree d order Q input =
      FiniteRealUpdateIntegral.orderedUpdateIntegral
        (terminalMeasure tree d) order Q input := by
  induction order generalizing input with
  | nil => rfl
  | cons terminal rest ih =>
      have continuation := FiniteRealUpdateIntegral.measurable_orderedUpdateIntegral
        (terminalMeasure tree d) rest hQ
      change (∫ native : Definition73RealAssociatedVariables d (terminalData tree terminal).incidence,
        nativeUpdates tree d rest Q
        (input.1, Function.update input.2 terminal
          (rootRecover tree terminal d native.1, native.2)) ∂_) = _
      calc
        _ = ∫ native : Definition73RealAssociatedVariables d (terminalData tree terminal).incidence,
            FiniteRealUpdateIntegral.orderedUpdateIntegral
              (terminalMeasure tree d) rest Q
              (input.1, Function.update input.2 terminal
                (rootRecover tree terminal d native.1, native.2)) ∂_ := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun native => ih _
        _ = ∫ block, FiniteRealUpdateIntegral.orderedUpdateIntegral
              (terminalMeasure tree d) rest Q
              (input.1, Function.update input.2 terminal block)
              ∂terminalMeasure tree d terminal :=
            (integral_update_native tree terminal d input.2
              (fun blocks => FiniteRealUpdateIntegral.orderedUpdateIntegral
                (terminalMeasure tree d) rest Q (input.1, blocks))
              (continuation.comp (measurable_const.prodMk measurable_id))).symm
        _ = _ := rfl

/-- Complete actual terminal enumeration, with all original fixed phases
outermost. Every initial block is overwritten; its value is not sampled. -/
def nativeOrderedIntegral
    (Q : ActualTerminalOrderedJointPairing.OriginalInput tree d → ℝ) : ℝ :=
  ∫ fixed : Fixed (data := data) d,
    nativeUpdates tree d (List.ofFn (terminalEquivFin tree).symm)
      (fun input => Q (ActualTerminalOrderedJointPairing.sourceReader tree d input))
      (fixed, fun _ => ((fun _ => 0, fun _ => 0), fun _ => 0))

/-- The actual native partial-law word is exactly the existing ordered
joint pairing, for the SAME measurable, genuinely joint-integrable test. -/
theorem nativeOrderedIntegral_eq_orderedIntegral
    (Q : ActualTerminalOrderedJointPairing.OriginalInput tree d → ℝ)
    (hQ : Measurable Q)
    (hL1 : Integrable Q (ActualTerminalOrderedJointPairing.sourceMeasure tree d)) :
    nativeOrderedIntegral tree d Q =
      ActualTerminalOrderedJointPairing.orderedIntegral tree d Q := by
  have measurableTest := hQ.comp
    (ActualTerminalOrderedJointPairing.measurePreserving_sourceReader tree d).measurable
  have nativeL1 := ActualTerminalOrderedJointPairing.integrable_sourceReader_comp
    tree d hL1
  calc
    _ = ∫ fixed : Fixed (data := data) d, ∫ blocks : Blocks tree d,
        Q (ActualTerminalOrderedJointPairing.sourceReader tree d (fixed, blocks))
          ∂Measure.pi (terminalMeasure tree d) := by
      unfold nativeOrderedIntegral
      apply integral_congr_ae
      filter_upwards [nativeL1.prod_right_ae] with fixed hFixed
      refine (nativeUpdates_eq_rootUpdates tree d _ _ measurableTest _).trans ?_
      refine (FiniteRealUpdateIntegral.orderedUpdateIntegral_eq_finIterated
        (terminalEquivFin tree) (terminalMeasure tree d) _ fixed _).trans ?_
      let chart := MeasurableEquiv.piCongrLeft
        (TerminalBlock tree d) (terminalEquivFin tree).symm
      have preserving := measurePreserving_piCongrLeft
        (terminalMeasure tree d) (terminalEquivFin tree).symm
      have finite := FiniteRealUpdateIntegral.integral_pi_eq_finIterated
        (fun i => terminalMeasure tree d ((terminalEquivFin tree).symm i))
        (fun values => Q
          (ActualTerminalOrderedJointPairing.sourceReader tree d (fixed, chart values)))
        (preserving.integrable_comp_of_integrable hFixed)
      exact finite.symm.trans (preserving.integral_comp chart.measurableEmbedding
        (fun blocks => Q
          (ActualTerminalOrderedJointPairing.sourceReader tree d (fixed, blocks))))
    _ = ∫ input, Q (ActualTerminalOrderedJointPairing.sourceReader tree d input)
        ∂ActualTerminalOrderedJointPairing.nativeInputMeasure tree d :=
      (integral_prod _ nativeL1).symm
    _ = ∫ original, Q original
        ∂ActualTerminalOrderedJointPairing.sourceMeasure tree d :=
      ActualTerminalOrderedJointPairing.integral_sourceReader tree d hL1
    _ = ActualTerminalOrderedJointPairing.orderedIntegral tree d Q :=
      (ActualTerminalOrderedJointPairing.orderedIntegral_eq_original tree d hL1).symm

end
end Boltzmann.Molecule.ActualTerminalNativeOrderedPairing
