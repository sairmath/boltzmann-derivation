module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeafKinds
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateWord
public import Boltzmann.Estimates.Section14SingleAtomLeafFactoryFar
public import Boltzmann.Molecule.Section14RecordedFreeReference

/-!
# The near step of the tally sided spine (node B5, statement)

Locked arXiv:2408.07818v3, Definition 9.4(3a) ((9.46)), Proposition 9.1(2)
((9.10)--(9.15)), Section 14.3 Point 5 and (14.30).

`TallyNearStatement` is the near gain at the level of the ordered integral of
the tally sided spine (a single step of `ordered_word_le`): for two free
references of one recorded block on distinct maximal ov-segments, one of their
creators (a `{3}` step) carries a near event — read on the creator's current
state and on earlier terminals only — which holds on the regular-contact
support of the near case "the two reference ends are within `ε^{1-υ}`", and
whose localized leaf factor costs at most
`ε^υ |log ε|^{(d+1) max 0 Cv + 4}` at EVERY input of the other terminals.

It is the sided-spine form of `section14_reference_near_terminal` with the
single-atom near-event factories of node B5r.

Only the statement; the proof is a separate obligation.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualTerminalBoundaryCausality Section14SelectedNativeIntegration Section14FixedTopCutStepLaw
open MixedFixedRootCompositionTopFixed
open Boltzmann.HardSphere
open scoped ENNReal

noncomputable section

/-- **The near step of a tally spine.** -/
def TallyNearStatement : Prop :=
  ∀ {data : MoleculeData} (wf : data.WellFormed) (tally : data.incidence.proposition1217Tally)
    (start : tally.start = Finset.univ)
    (peel : ∀ entry ∈ tally.steps, data.incidence.Section14FixedTopPeelStep entry.1 entry.2),
    (∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) →
    FixedEndsAreTop data → data.incidence.IsRegular →
    (∀ entry ∈ tally.steps, data.incidence.PieceIsTwo entry.1 entry.2 ∨
      data.incidence.PieceIsThree entry.1 entry.2 ∨ data.incidence.PieceIsThirtyThreeA entry.1 entry.2) →
    ∀ {n : ℕ} (blocks : Fin n → data.incidence.proposition1217Run),
      tally.steps = (List.ofFn fun i => (blocks i).steps).flatten →
    ∀ (index : Fin n) (first second : RawIncidence.Section14FreeReference data.incidence (blocks index).steps),
      ¬ data.incidence.SameMaximalOvSegment (data.incidence.portEdge first.port)
        (data.incidence.portEdge second.port) →
    ∃ creator : data.incidence.Atom,
      (creator = first.creator ∨ creator = second.creator) ∧
      (ThreeLeaf (sidedSpine_of_tally tally start peel wf).2
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 creator) →
      ∀ {d : ℕ}, 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
      ∃ near : Definition73FixedPhaseConfiguration d data.incidence →
          Inputs (sidedSpine_of_tally tally start peel wf).1 d → Prop,
        (∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
            (x : Inputs (sidedSpine_of_tally tally start peel wf).1 d)
            (t : TerminalComponent (sidedSpine_of_tally tally start peel wf).1)
            (y : Definition73AllEdgeRealAssociatedVariables d
              (terminalData (sidedSpine_of_tally tally start peel wf).1 t).incidence),
          terminalEquivFin (sidedSpine_of_tally tally start peel wf).1
              (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 creator) <
            terminalEquivFin (sidedSpine_of_tally tally start peel wf).1 t →
          (near fixed (update (sidedSpine_of_tally tally start peel wf).1 d x t y) ↔ near fixed x)) ∧
        (∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
            (x : Inputs (sidedSpine_of_tally tally start peel wf).1 d),
          MeasurableSet {y : Definition73AllEdgeRealAssociatedVariables d
              (terminalData (sidedSpine_of_tally tally start peel wf).1
                (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 creator)).incidence |
            near fixed (update (sidedSpine_of_tally tally start peel wf).1 d x
              (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 creator) y)}) ∧
        (∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
            (x : Inputs (sidedSpine_of_tally tally start peel wf).1 d)
            (family : data.incidence.Definition73AtomBranchPresentationFamily),
          (∀ atom, originalState (sidedSpine_of_tally tally start peel wf).1 d fixed x ∈
            (family atom).definition73RegularContactStateSet epsilon) →
          dist ((originalState (sidedSpine_of_tally tally start peel wf).1 d fixed x).1
              (data.incidence.portEdge first.port)).1
            ((originalState (sidedSpine_of_tally tally start peel wf).1 d fixed x).1
              (data.incidence.portEdge second.port)).1 ≤ RawIncidence.nearThreshold d epsilon →
          near fixed x) ∧
        ∀ (tau : PositiveLayerWidth), epsilon < Real.exp (-1) →
          epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d tau)
            (ActualOCompositeWeakEventGain.thresholdCoefficient d tau))) →
        ∀ {beta : ℝ}, 0 ≤ beta → ∀ (Cv speed : ℝ), speed ≤ |Real.log epsilon| ^ Cv →
        ∀ (family : (terminalData (sidedSpine_of_tally tally start peel wf).1
              (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 creator)).incidence.Definition73AtomBranchPresentationFamily)
          (centers : (terminalData (sidedSpine_of_tally tally start peel wf).1
              (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 creator)).incidence.Edge → Position d)
          (radius : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (x : Inputs (sidedSpine_of_tally tally start peel wf).1 d),
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (terminalData (sidedSpine_of_tally tally start peel wf).1
                (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 creator)).incidence epsilon) *
            (∫⁻ y, localFactor (sidedSpine_of_tally tally start peel wf).1 d fixed
                (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 creator)
                (section14LeafFactor _ family tau epsilon beta centers radius speed)
                (update (sidedSpine_of_tally tally start peel wf).1 d x
                  (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 creator) y) *
              ({x' | near fixed x'} : Set (Inputs (sidedSpine_of_tally tally start peel wf).1 d)).indicator 1
                (update (sidedSpine_of_tally tally start peel wf).1 d x
                  (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 creator) y)
              ∂sidedSpineTerminalKernel (sidedSpine_of_tally tally start peel wf).2 d epsilon
                (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 creator)
                (terminalFixedParameters (sidedSpine_of_tally tally start peel wf).1 d fixed x
                  (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 creator))) ≤
            ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
              |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4)))

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
