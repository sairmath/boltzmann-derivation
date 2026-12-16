module

public import Boltzmann.Molecule.ActualTerminalPresentationLift
public import Boltzmann.Molecule.ActualTerminalOAngularReadback
public import Boltzmann.Molecule.Definition73RegularConstructionChoiceIndependence

/-!
# An actual terminal's chosen native orientation under the original source

The terminal presentation is lifted through the SAME actual cutting tree.
The existing raw construction-choice theorem changes only its auxiliary
ordered presentation, not the original joint source measure or observable.
The already-proved actual O angular identity then applies without another
surface calculation. Both native phase pairs read the supplied presentation;
the complete original state and signed time remain in the SAME test.

The lifted family is chosen before the test. In particular the native fixed
slot supplied by the actual whole-{3} geometry can be slot0 here even when
it was slot1 in the initial auxiliary family. No orientation, source law,
independence or fixed-fiber assumption is added. This serves the actual
one-fixed bottom/top native-kernel insertion, not full terminal composition.
Ignored draft, uncompiled; ROOT owns compilation and promotion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualAnchoredOAngularSource

open Classical MeasureTheory ProbabilityTheory
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualCutTreeRegularContact ActualTerminalLocalLaws ActualTerminalPresentationLift
open ActualTerminalOAngularReadback RegularJointBackwardAssembly IntermediateRegularSource
open BackwardPrefixJoint BackwardPrefixSuccessor BackwardPrefixFutureJoint
open GrowingHistorySuffixFactorization GrowingHistorySuffixRetention FixedTopLiveLineSurface
open RawIncidence.Definition73AtomBranchPresentation
open scoped ENNReal InnerProductSpace ProbabilityTheory

noncomputable section

variable {data : MoleculeData} {wf : data.WellFormed} {d : ℕ}
  (tree : CutTree data wf)
  (schedule : data.incidence.Definition73AtomLinearization)
  (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
  (terminal : TerminalComponent tree)
  (atom : (terminalData tree terminal).incidence.Atom)

local notation "State" => Definition73AllEdgeRealAssociatedVariables d data.incidence
local notation "Pair" => PhasePoint d × PhasePoint d
local notation "original" => terminalAtomSigmaEquiv tree (Sigma.mk terminal atom)
local notation "index" => schedule.indexOf original
local notation "count" => Fin.val index
local notation "start" => (count + 1)
local notation "hstart" => Nat.succ_le_of_lt (Fin.isLt index)
local notation "remaining" => (data.incidence.atomCount - start)
local notation "Past" => Definition73GrowingHistoryPrefix d data.incidence count
local notation "Future" => Definition73GrowingHistoryPrefix d data.incidence (start + remaining)

/-- Orient the actual terminal at its native fixed end BEFORE choosing W.
The SAME original scheduled source equals the full past/future angular
formula in that genuine orientation, including every original coordinate.
No equality of source measures or terminal presentations is a hypothesis. -/
theorem exists_lintegral_terminal_observation_eq_anchored_O_angular
    (p : (terminalData tree terminal).incidence.Definition73AtomBranchPresentation atom)
    (kind : (terminalData tree terminal).incidence.atomKind atom = .O)
    (hd : 0 < d) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ chosen : data.incidence.Definition73AtomBranchPresentationFamily,
      Direct (terminalPresentations tree chosen terminal atom) p ∧
      let owners := actualBottomOwnerPair schedule chosen index
      let distinct := actualBottomOwnerPair_distinct schedule wf.linePathWellFormed chosen index
      let D := MeasurableEquiv.trans
        (terminalSuffixHistoryEquiv (d := d) (M := data.incidence) start hstart)
        (terminalStateMeasurableEquiv schedule wf.linePathWellFormed chosen)
      ∀ (W : State × (Pair × (Pair × ℝ)) → ℝ≥0∞), Measurable W →
        (∫⁻ source : State,
          let native := terminalState tree d
            (definition73RestrictFixedPhase d data.incidence source.1)
            (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal
          W (source, (p.incomingPhasePair native.1,
            (p.outgoingPhasePair native.1, native.2 atom)))
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon) =
          ∫⁻ spectators : Spectators d (Prod.snd owners) (Prod.fst owners),
            ∫⁻ anchor : PhasePoint d, ∫⁻ velocity : Velocity d,
              ENNReal.ofReal (epsilon ^ (d - 1)) *
                ∫⁻ time : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
                  let partner : PhasePoint d :=
                    (anchor.1 + time • (anchor.2 - velocity) -
                      epsilon • (omega : Velocity d), velocity)
                  ENNReal.ofReal (-min (⟪anchor.2 - velocity, (omega : Velocity d)⟫_ℝ) 0) *
                    ∫⁻ past : Past,
                      let history := definition73GrowingHistoryAppend count
                        (past, ((anchor, partner), time))
                      ∫⁻ future : Future,
                        W (D future, ((anchor, partner), ((anchor, partner), time)))
                        ∂growingHistorySuffixKernel schedule wf.linePathWellFormed chosen epsilon
                          start remaining (by have := Fin.isLt index; omega) history
                      ∂backwardPrefixKernel schedule wf.linePathWellFormed chosen epsilon count
                        (Nat.le_of_lt (Fin.isLt index))
                        (topState (Prod.snd owners) (Prod.fst owners) (Ne.symm distinct)
                          anchor spectators partner)
                  ∂HardSphere.collisionSphereMeasure d := by
  obtain ⟨chosen, direct⟩ :=
    exists_terminal_presentation_lift tree presentations terminal atom p
  refine ⟨chosen, direct, ?_⟩
  dsimp only
  intro W hW
  have sameSource := schedule.definition73ScheduledRegularJointMeasure_eq_of_choices
    (d := d) schedule wf.linePathWellFormed presentations chosen epsilon
  rw [sameSource]
  have actual := lintegral_terminal_observation_eq_O_angular tree schedule chosen
    terminal atom kind hd hepsilon hW
  calc
    _ = ∫⁻ source : State,
        let native := terminalState tree d
          (definition73RestrictFixedPhase d data.incidence source.1)
          (definition73RestrictStarPhase d data.incidence source.1, source.2) terminal
        let inherited := terminalPresentations tree chosen terminal atom
        W (source, (inherited.incomingPhasePair native.1,
          (inherited.outgoingPhasePair native.1, native.2 atom)))
        ∂schedule.definition73ScheduledRegularJointMeasure chosen epsilon := by
      apply lintegral_congr
      intro source
      dsimp only
      rw [incomingPhasePair_eq_of_direct direct, outgoingPhasePair_eq_of_direct direct]
    _ = _ := actual

end

end Boltzmann.Molecule.ActualAnchoredOAngularSource
