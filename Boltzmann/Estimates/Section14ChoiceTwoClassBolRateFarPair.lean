module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateLeafKinds
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateWord
public import Boltzmann.Estimates.Section14SingleAtomLeafFactoryFar

/-!
# The far pair step of the tally sided spine (node B5, statement)

Locked arXiv:2408.07818v3, Definition 9.4(3b) ((9.47)), Proposition 9.3(1)
((9.22), (9.25)--(9.29)), Section 14.3 Point 5 and (14.30).

`TallyFarPairStatement` is the far `{33A}` gain at the level of the ordered
integral of the tally sided spine (the `pairBound` of `ordered_word_le`): for a
`{33A}` step with peel order `[first, second]`, a `ThreeLeaf` then a `TwoLeaf`,
whose two fixed ports are far apart in the reassembled original state, the
two consecutive normalized steps of the localized leaf factors (read on the
terminals' current states) cost at most
`ε^υ |log ε|^{(d+1) max 0 Cv + 4}` at EVERY input of the other terminals.

It is the tree-level instantiation of `section14_far_thirtyThreeA_pair_bound`
and `section14_far_thirtyThreeA_pinned_pair_bound` (node B5r): the boundary of
the second leaf copies the bond of the first leaf and the second's own fixed
end, and an O fixed end is never serial with the bond.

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

/-- **The far pair step of a tally spine.** For each dimension `d ≥ 2` and
radius `ε > 0` there is a far condition on the inputs, unchanged by replacing
the first terminal of the pair or any later one, implied on the regular-contact
support by the near/far case "far" of the pair's two fixed ports, under which
the two consecutive normalized steps of the localized leaf factors cost at
most `ε^υ |log ε|^{(d+1) max 0 Cv + 4}`. -/
def TallyFarPairStatement : Prop :=
  ∀ {data : MoleculeData} (wf : data.WellFormed) (tally : data.incidence.proposition1217Tally)
    (start : tally.start = Finset.univ)
    (peel : ∀ entry ∈ tally.steps, data.incidence.Section14FixedTopPeelStep entry.1 entry.2),
    (∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) →
    FixedEndsAreTop data → data.incidence.IsRegular →
    ∀ entry ∈ tally.steps, data.incidence.PieceIsThirtyThreeA entry.1 entry.2 →
    ∀ (first second : data.incidence.Atom) (firstFixed secondFixed : data.incidence.Port),
      stepAtoms data.incidence entry.1 entry.2 = [first, second] →
      data.incidence.portAtom firstFixed = first →
      data.incidence.portForm entry.1 firstFixed = .nonemptyEnd .fixed →
      data.incidence.portAtom secondFixed = second →
      data.incidence.portForm entry.1 secondFixed = .nonemptyEnd .fixed →
      ThreeLeaf (sidedSpine_of_tally tally start peel wf).2
        (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first) →
      TwoLeaf (sidedSpine_of_tally tally start peel wf).2
        (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second) →
    ∀ {d : ℕ}, 2 ≤ d → ∀ (epsilon : ℝ), 0 < epsilon →
    ∃ far : Definition73FixedPhaseConfiguration d data.incidence →
        Inputs (sidedSpine_of_tally tally start peel wf).1 d → Prop,
      (∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (x : Inputs (sidedSpine_of_tally tally start peel wf).1 d)
          (t : TerminalComponent (sidedSpine_of_tally tally start peel wf).1)
          (y : Definition73AllEdgeRealAssociatedVariables d
            (terminalData (sidedSpine_of_tally tally start peel wf).1 t).incidence),
        terminalEquivFin (sidedSpine_of_tally tally start peel wf).1
            (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first) ≤
          terminalEquivFin (sidedSpine_of_tally tally start peel wf).1 t →
        (far fixed (update (sidedSpine_of_tally tally start peel wf).1 d x t y) ↔ far fixed x)) ∧
      (∀ (fixed : Definition73FixedPhaseConfiguration d data.incidence)
          (x : Inputs (sidedSpine_of_tally tally start peel wf).1 d)
          (family : data.incidence.Definition73AtomBranchPresentationFamily),
        (∀ atom, originalState (sidedSpine_of_tally tally start peel wf).1 d fixed x ∈
          (family atom).definition73RegularContactStateSet epsilon) →
        RawIncidence.nearThreshold d epsilon <
          dist ((originalState (sidedSpine_of_tally tally start peel wf).1 d fixed x).1
              (data.incidence.portEdge firstFixed)).1
            ((originalState (sidedSpine_of_tally tally start peel wf).1 d fixed x).1
              (data.incidence.portEdge secondFixed)).1 →
        far fixed x) ∧
      ∀ (tau : PositiveLayerWidth) {T : ℝ},
        epsilon ≤ Section92ActualThirtyThreeATubeVolume.tubeThreshold d T →
        max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ) ≤ T →
      ∀ {beta : ℝ}, 0 ≤ beta → ∀ (Cv speed : ℝ), speed ≤ |Real.log epsilon| ^ Cv →
      ∀ (firstFamily : (terminalData (sidedSpine_of_tally tally start peel wf).1
            (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first)).incidence.Definition73AtomBranchPresentationFamily)
        (firstCenters : (terminalData (sidedSpine_of_tally tally start peel wf).1
            (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first)).incidence.Edge → Position d)
        (secondFamily : (terminalData (sidedSpine_of_tally tally start peel wf).1
            (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second)).incidence.Definition73AtomBranchPresentationFamily)
        (secondCenters : (terminalData (sidedSpine_of_tally tally start peel wf).1
            (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second)).incidence.Edge → Position d)
        (radius : ℝ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (x : Inputs (sidedSpine_of_tally tally start peel wf).1 d),
        far fixed x →
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (terminalData (sidedSpine_of_tally tally start peel wf).1
              (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first)).incidence epsilon) *
          (∫⁻ y, localFactor (sidedSpine_of_tally tally start peel wf).1 d fixed
              (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first)
              (section14LeafFactor _ firstFamily tau epsilon beta firstCenters radius speed)
              (update (sidedSpine_of_tally tally start peel wf).1 d x
                (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first) y) *
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor d
                (terminalData (sidedSpine_of_tally tally start peel wf).1
                  (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second)).incidence epsilon) *
              ∫⁻ y', localFactor (sidedSpine_of_tally tally start peel wf).1 d fixed
                  (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second)
                  (section14LeafFactor _ secondFamily tau epsilon beta secondCenters radius speed)
                  (update (sidedSpine_of_tally tally start peel wf).1 d
                    (update (sidedSpine_of_tally tally start peel wf).1 d x
                      (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first) y)
                    (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second) y')
                ∂sidedSpineTerminalKernel (sidedSpine_of_tally tally start peel wf).2 d epsilon
                  (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second)
                  (terminalFixedParameters (sidedSpine_of_tally tally start peel wf).1 d fixed
                    (update (sidedSpine_of_tally tally start peel wf).1 d x
                      (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first) y)
                    (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second)))
            ∂sidedSpineTerminalKernel (sidedSpine_of_tally tally start peel wf).2 d epsilon
              (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first)
              (terminalFixedParameters (sidedSpine_of_tally tally start peel wf).1 d fixed x
                (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first))) ≤
          ENNReal.ofReal (epsilon ^ initialLinkUpsilon d *
            |Real.log epsilon| ^ (((d : ℝ) + 1) * max 0 Cv + 4))

/-- **The copied boundary of a `{33A}` step of a tally spine.** For a `{33A}`
step with peel order `[first, second]` and fixed ports `firstFixed`,
`secondFixed`: the first leaf has a fixed end `fixedEnd` and a bond end
`bondEdge` (never serial with the fixed end at an O-atom), the second leaf has
two distinct fixed ends `copyEdge` and `ownEdge`, and at every fixed tuple and
input family the first leaf's fixed end reads the original state at
`firstFixed`, while after replacing the first terminal by any `y` the second
leaf's `copyEdge` reads the bond of `y` and its `ownEdge` reads the original
state at `secondFixed` (unchanged by the replacement). -/
def TallyPairBoundaryStatement : Prop :=
  ∀ {data : MoleculeData} (wf : data.WellFormed) (tally : data.incidence.proposition1217Tally)
    (start : tally.start = Finset.univ)
    (peel : ∀ entry ∈ tally.steps, data.incidence.Section14FixedTopPeelStep entry.1 entry.2),
    (∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) →
    FixedEndsAreTop data → data.incidence.IsRegular →
    ∀ entry ∈ tally.steps, data.incidence.PieceIsThirtyThreeA entry.1 entry.2 →
    ∀ (first second : data.incidence.Atom) (firstFixed secondFixed : data.incidence.Port),
      stepAtoms data.incidence entry.1 entry.2 = [first, second] →
      data.incidence.portAtom firstFixed = first →
      data.incidence.portForm entry.1 firstFixed = .nonemptyEnd .fixed →
      data.incidence.portAtom secondFixed = second →
      data.incidence.portForm entry.1 secondFixed = .nonemptyEnd .fixed →
    ∃ (fixedEnd bondEdge : (terminalData (sidedSpine_of_tally tally start peel wf).1
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first)).incidence.Edge)
      (copyEdge ownEdge : (terminalData (sidedSpine_of_tally tally start peel wf).1
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second)).incidence.Edge)
      (fixedEndMem : fixedEnd ∈ (terminalData (sidedSpine_of_tally tally start peel wf).1
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first)).incidence.fixedEndEdges)
      (copyMem : copyEdge ∈ (terminalData (sidedSpine_of_tally tally start peel wf).1
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second)).incidence.fixedEndEdges)
      (ownMem : ownEdge ∈ (terminalData (sidedSpine_of_tally tally start peel wf).1
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second)).incidence.fixedEndEdges),
      bondEdge ≠ fixedEnd ∧ copyEdge ≠ ownEdge ∧
      (∀ atom, (terminalData (sidedSpine_of_tally tally start peel wf).1
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first)).incidence.atomKind atom = .O →
        (terminalData (sidedSpine_of_tally tally start peel wf).1
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first)).incidence.lineOfEdge bondEdge ≠
        (terminalData (sidedSpine_of_tally tally start peel wf).1
          (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first)).incidence.lineOfEdge fixedEnd) ∧
      ∀ (d : ℕ) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
        (x : Inputs (sidedSpine_of_tally tally start peel wf).1 d),
        terminalFixedParameters (sidedSpine_of_tally tally start peel wf).1 d fixed x
            (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first) ⟨fixedEnd, fixedEndMem⟩ =
          (originalState (sidedSpine_of_tally tally start peel wf).1 d fixed x).1
            (data.incidence.portEdge firstFixed) ∧
        ∀ y : Definition73AllEdgeRealAssociatedVariables d (terminalData (sidedSpine_of_tally tally start peel wf).1
            (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first)).incidence,
          terminalFixedParameters (sidedSpine_of_tally tally start peel wf).1 d fixed
              (update (sidedSpine_of_tally tally start peel wf).1 d x
                (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first) y)
              (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second) ⟨copyEdge, copyMem⟩ =
            y.1 bondEdge ∧
          terminalFixedParameters (sidedSpine_of_tally tally start peel wf).1 d fixed
              (update (sidedSpine_of_tally tally start peel wf).1 d x
                (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 first) y)
              (terminalOfOriginalAtom (sidedSpine_of_tally tally start peel wf).1 second) ⟨ownEdge, ownMem⟩ =
            (originalState (sidedSpine_of_tally tally start peel wf).1 d fixed x).1
              (data.incidence.portEdge secondFixed)

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
