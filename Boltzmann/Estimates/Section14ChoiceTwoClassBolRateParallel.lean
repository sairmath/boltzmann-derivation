module

public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateBranchGeneric
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateDomination
public import Boltzmann.Estimates.Section14ChoiceTwoClassBolRateAssembly
public import Boltzmann.Estimates.Section14SingleAtomLeafFactoryFar
public import Boltzmann.Molecule.ActualProjectedClockDomain

/-!
# Three frozen sub-statements of the per-piece (14.28) assembly (node B5)

Locked arXiv:2408.07818v3, Section 14.3 Points 1--5 and (14.28), Proposition 9.8.

Statement-only definitions, to be proved by helpers in parallel with the
assembly `section14PieceBound_of_spine`:

* `TallyOmittedCountStatement`: the clocks omitted from the projected domain in
  a branch (the terminals that are not retained `{3}` leaves) number at most
  `nonThreeAtoms + |I|`;
* `BranchDominationStatement`: at every reassembled state, the output-weighted
  branch test is dominated by `B` times the product of the branch factors
  `genericE` (localized leaf factors with the inherited presentations and the
  copied centers, times the gain indicators, assumed to be `1` on the branch
  region) and the projected clock test of the ORIGINAL layers of `M`;
* `PieceRateNumericsStatement`: the sum over the `2^|I|` branches of the
  per-branch bound, with the clock budget at the width `T/L`, fits `pieceRate`,
  with the constants chosen in the binder order of `Section14PieceBoundStatement`
  and with the leaf thresholds (near-event and tube) implied by the threshold.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section14ChoiceTwoClassBolRate

open Classical MeasureTheory Kinetic
open Boltzmann.Molecule ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualTerminalAtomPartition
open ActualTerminalBoundaryCausality ActualTerminalLocalLaws Section14SelectedNativeIntegration
open Section14FixedTopCutStepLaw RawIncidence MixedFixedRootCompositionTopFixed
open scoped ENNReal

noncomputable section

/-! ## Item 3: the omitted clocks -/

/-- **The omitted clocks of a branch.** For a gain package on a regular molecule
without empty edges whose fixed ends are top ends, and ANY map `g` from the gain
blocks to the terminals of the tally spine, the terminals outside
`genericThree spine g` (the `{3}` leaves that are not in the image of `g`)
number at most `nonThreeAtoms pkg + |I|`. -/
def TallyOmittedCountStatement : Prop :=
  ∀ {data : MoleculeData} (wf : data.WellFormed),
    (∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd) →
    FixedEndsAreTop data → data.incidence.IsRegular →
    ∀ {d : ℕ} {epsilon : ℝ} {support : Set (Definition94Variables d data.incidence)} {I : Type} [Fintype I]
      (pkg : Section14GainPackage data epsilon support I)
      (g : I → TerminalComponent (sidedSpine_of_tally pkg.tally pkg.start pkg.peel wf).1),
      (Finset.univ \ genericThree (sidedSpine_of_tally pkg.tally pkg.start pkg.peel wf).2 g).card ≤
        nonThreeAtoms pkg + Fintype.card I

/-! ## Item 2: the branch domination -/

section Domination

variable (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line : M.data.incidence.Line,
    HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
      HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
  (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)

/-- The tally spine of a package on the regularized molecule. -/
abbrev regTallySpine {epsilon : ℝ} {d : ℕ} {support : Set (Definition94Variables d
      (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence)} {I : Type} [Fintype I]
    (pkg : Section14GainPackage (M.section14RegularizedData uniqueRoot connected hasAtom noLinks) epsilon support I) :
    Σ tree : CutTree (M.section14RegularizedData uniqueRoot connected hasAtom noLinks)
      (M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer), SidedSpine tree :=
  sidedSpine_of_tally pkg.tally pkg.start pkg.peel
    (M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer)

/-- The localized leaf factor of a terminal of a cut tree of the regularized
molecule: the inherited presentations of `M`, the centers of the original
root-boundary edges, a common radius and speed cap. -/
def regLeaf (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (tree : CutTree (M.section14RegularizedData uniqueRoot connected hasAtom noLinks)
      (M.section14RegularizedData_wellFormed uniqueRoot connected hasAtom noLinks singleLayer))
    {d : ℕ} (tau : PositiveLayerWidth) (epsilon beta : ℝ)
    (centers : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Edge → Position d)
    (radius speed : ℝ) (t : TerminalComponent tree) :
    Definition73AllEdgeRealAssociatedVariables d (terminalData tree t).incidence → ℝ≥0∞ :=
  HardSphere.section14LeafFactor (terminalData tree t)
    (terminalPresentations tree (Section14RootSegment.presentations
      (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom)
      (fun atom => M.section14RootBoundaryPresentationEquiv uniqueRoot connected hasAtom atom (presentations atom))) t)
    tau epsilon beta
    (fun edge => centers (Section14RootSegment.originalEdge (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom)
      ((Section14RootSegment.edgeNaming (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom)).symm
        (ActualTerminalAllEdgeOrigin.terminalOriginalEdge tree t edge))))
    radius speed

end Domination

/-- **The branch domination.** At every reassembled state with the constant root
tuple `freeTransport (-query) phase`, the output-weighted branch test is at most
`B` times the product, over the word steps, of the branch factors `genericE`
(the localized leaf factor `regLeaf` read on the current state, times the gain
indicator `ind i` at the gain terminal `g i`, the indicators being `1` on the
branch region) and the projected clock test of the ORIGINAL layers of `M` at
`tau`, omitting the terminals outside `genericThree`. -/
def BranchDominationStatement : Prop :=
  ∀ (M : LabeledMolecule) (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
    (connected : ∀ line : M.data.incidence.Line,
      HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
        HardSphere.definition57ExactComponentOfLine M line)
    (hasAtom : Nonempty M.data.incidence.Atom) (noLinks : M.data.incidence.linkCount = 0)
    (singleLayer : M.data.layers.bounds.ellLo = M.data.layers.bounds.ellHi)
    (presentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    {d L : ℕ}, 0 < L → ∀ {beta : ℝ}, 0 ≤ beta → ∀ {ell : ℕ}, 1 ≤ ell → ell - 1 ≤ L →
    ∀ (V : Finset (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Edge),
      V ⊆ (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.bottomEndEdges →
    ∀ (q : Definition73AllEdgeRealAssociatedVariables d
        (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence → ℝ≥0∞),
      (∀ state, q state ≤ ∏ edge : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.BottomEnd,
        ENNReal.ofReal (Real.exp (-(if edge.1 ∈ V then
            Boltzmann.layerBeta L beta (ell - 1) - (beta / (100000 * (L : ℝ))) / 2
          else beta - (beta / (100000 * (L : ℝ))) / 2) * ‖(state.1 edge.1).2‖ ^ 2))) →
    ∀ {B speed : ℝ}, 1 ≤ B →
      (∀ v : M.data.incidence.Edge → Velocity d,
        (∀ edge, ‖v edge‖ ≤ speed) →
        (∀ atom : M.data.incidence.Atom,
          ‖v ((presentations atom).bottomEdgeAtSlot 0)‖ ^ 2 +
              ‖v ((presentations atom).bottomEdgeAtSlot 1)‖ ^ 2 =
            ‖v ((presentations atom).topEdgeAtSlot 0)‖ ^ 2 +
              ‖v ((presentations atom).topEdgeAtSlot 1)‖ ^ 2) →
        (∀ atom : M.data.incidence.Atom, M.data.incidence.atomKind atom = .O → ∀ slot : Fin 2,
          v ((presentations atom).bottomEdgeAtSlot slot) = v ((presentations atom).topEdgeAtSlot slot)) →
        (∏ atom : M.data.incidence.Atom,
          (1 + ‖v ((presentations atom).bottomEdgeAtSlot 0) - v ((presentations atom).bottomEdgeAtSlot 1)‖)) ≤
          B * Real.exp ((beta / (100000 * (L : ℝ))) *
            ∑ edge ∈ M.data.incidence.bottomEndEdges, ‖v edge‖ ^ 2)) →
    ∀ (tau : PositiveLayerWidth) {epsilon : ℝ}, 0 < epsilon →
      (∀ state, q state ≠ 0 →
        state.2 ∈ definition73RealAssociatedTimeDomain
          (M.section14RootBoundary uniqueRoot connected hasAtom).data.layers tau ∧
        ∀ edge, ‖(state.1 edge).2‖ ≤ speed) →
    ∀ (centers : (M.section14RootBoundary uniqueRoot connected hasAtom).data.incidence.Edge → Position d)
      (radius : ℝ),
      (∀ state, q state ≠ 0 → ∀ edge, ‖(state.1 edge).1 - centers edge‖ ≤ radius) →
    ∀ {I : Type} [Fintype I]
      (pkg : Section14GainPackage (M.section14RegularizedData uniqueRoot connected hasAtom noLinks) epsilon
        (copiedContactSupport M uniqueRoot connected hasAtom noLinks presentations (d := d) epsilon) I)
      (qCase : (I → Fin 2) → Definition73AllEdgeRealAssociatedVariables d
        (M.section14RegularizedData uniqueRoot connected hasAtom noLinks).incidence → ℝ≥0∞)
      (branch : I → Fin 2),
      (∀ state, qCase branch state ≤
        q (Section14RootSegment.stateRecover (M.section14RootSegmentFixedTop uniqueRoot connected hasAtom) state)) →
      (∀ state, qCase branch state ≠ 0 → state ∈ pkg.caseRegion branch) →
    ∀ (blocks : List (WordBlock (TerminalComponent (regTallySpine M uniqueRoot connected hasAtom noLinks
        singleLayer pkg).1))),
      wordSteps blocks = ActualTerminalExecutionOrder.terminalExecutionOrder
        (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).1 →
    ∀ (g : I → TerminalComponent (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).1)
      (ind : I → Inputs (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).1 d → ℝ≥0∞)
      (phase : Boltzmann.PhasePoint d) (query : ℝ),
      (∀ i (x : Inputs (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).1 d),
        originalState (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).1 d
          (fun _ => freeTransport (-query) phase) x ∈ pkg.caseRegion branch → ind i x = 1) →
    ∀ (x : Inputs (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).1 d),
      maxwellianWeight (Boltzmann.layerBeta L beta ell) phase *
          qCase branch (originalState (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).1 d
            (fun _ => freeTransport (-query) phase) x) ≤
        ENNReal.ofReal B *
          (((wordSteps blocks).map (fun t => genericE (fun _ => freeTransport (-query) phase) g ind
              (regLeaf M uniqueRoot connected hasAtom noLinks singleLayer presentations
                (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).1 tau epsilon beta centers
                radius speed) t x)).prod *
            clockMask (originalAtomEquiv (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).1
                (tally_terminal_one _ pkg.tally pkg.start pkg.peel
                  (M.section14RegularizedData_noEmpty uniqueRoot connected hasAtom noLinks)))
              (Finset.univ \ genericThree (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).2 g)
              (ActualProjectedClockDomain.projectedDomain M.data.layers tau
                ((Finset.univ \ genericThree (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).2 g).image
                  (originalAtomEquiv (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).1
                    (tally_terminal_one _ pkg.tally pkg.start pkg.peel
                      (M.section14RegularizedData_noEmpty uniqueRoot connected hasAtom noLinks)))))
              (wordClock (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).1 d
                (soleAtom (regTallySpine M uniqueRoot connected hasAtom noLinks singleLayer pkg).1
                  (tally_terminal_one _ pkg.tally pkg.start pkg.peel
                    (M.section14RegularizedData_noEmpty uniqueRoot connected hasAtom noLinks))) x))

/-! ## Item 4: the numerics -/

/-- **The per-piece numerics.** There are constants `C > 0`, `c` chosen before
the layer bound `L1`, and a log power `K L` and a threshold `epsilon1 L` chosen
after `L`, such that under the threshold the leaf thresholds hold at the width
`T/L` (`ε < e^{-1}`, the C/O near-event thresholds, the tube threshold), and
the sum over the `2^{card}` branches of `gain^{card} * max(1,mass)^n` times the
Proposition 9.8 clock budget at the width `T/L` (with `nonThree + card`
omitted clocks) is at most `pieceRate`, for every exact-`T` atom count `n`,
every `rho, card, nonThree ≤ budget` and every speed cap `S ≥ 1`. -/
def PieceRateNumericsStatement (d Gamma : ℕ) (T beta : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ c : ℕ, ∃ L1 : ℕ, 1 ≤ L1 ∧ ∃ K : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 ≤ K L) ∧
  ∃ epsilon1 : {L : ℕ // L1 ≤ L} → ℝ, (∀ L, 0 < epsilon1 L) ∧
    ∀ (L : {L : ℕ // L1 ≤ L}) (p : Proposition325Parameters),
      p.DimensionCompatible d → p.L = L.1 → p.Gamma = Gamma → p.epsilon ≤ epsilon1 L →
      (L.1 : ℝ) * (p.tau.1 : ℝ) ≤ T →
    ∀ (width : PositiveLayerWidth), (width.1 : ℝ) = T / (L.1 : ℝ) →
      (p.epsilon < Real.exp (-1) ∧
        p.epsilon ≤ Real.exp (-(max (ActualCompositeWeakEventGain.thresholdCoefficient d width)
          (ActualOCompositeWeakEventGain.thresholdCoefficient d width))) ∧
        p.epsilon ≤ Section92ActualThirtyThreeATubeVolume.tubeThreshold d T) ∧
      ∀ (ell : ℕ) (positive : 1 ≤ ell) (bounded : ell ≤ p.L) (n : ℕ),
        n ≤ (p.tParameters ⟨ell, Finset.mem_Icc.mpr ⟨positive, bounded⟩⟩).exactTAtomBound + 1 →
      ∀ (rho card nonThree budget : ℕ), rho ≤ budget → card ≤ budget → nonThree ≤ budget →
      ∀ (S : ℝ), 1 ≤ S →
        (2 : ℝ≥0∞) ^ card *
            (ENNReal.ofReal (p.epsilon ^ initialLinkUpsilon d *
              |Real.log p.epsilon| ^ (((d : ℝ) + 1) * max 0 (Real.log S / Real.log |Real.log p.epsilon|) + 4)) ^ card *
            (max 1 (collisionLocalizationMass (beta / 8) d) ^ n *
            ENNReal.ofReal ((1 + 2 * S) ^ rho *
              (Real.exp (32 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
                (1 + 8 * (Gamma : ℝ))) ^ 3)) ^ rho *
              (Real.exp (64 * ((4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
                  (1 + 8 * (Gamma : ℝ))) ^ 3) *
                (4 + ActualAncestorWeightSummability.ancestorWeightConstant) *
                Real.sqrt (100000 * T / beta) * Real.sqrt (T / (L.1 : ℝ))) ^ n *
              (max (max 1 ((T / (L.1 : ℝ))⁻¹)) (n : ℝ)) ^ ((1 + 1) * ((nonThree + card : ℕ) : ℝ))))) ≤
          ENNReal.ofReal (pieceRate d C (K L) p.epsilon (T / (L.1 : ℝ)) c budget n card S)

end

end Boltzmann.Estimates.Section14ChoiceTwoClassBolRate
