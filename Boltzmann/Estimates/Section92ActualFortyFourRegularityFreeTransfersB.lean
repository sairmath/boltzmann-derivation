module

public import Boltzmann.Estimates.Section92ActualIsolatedGoodFortyFourRegularityFree
public import Boltzmann.Estimates.Section92ActualLinkUniformInputsB
public import Boltzmann.Estimates.Section92ActualLinkWeightedTerminalB

/-!
# The good `{44}` node and terminal transfers of the B fold, without regularity

Locked arXiv:2408.07818v3: Definition 9.4(3d) (printed p. 83), Proposition
9.3(3), (9.24)--(9.25) (printed pp. 78--79/83), the fold (9.74)--(9.80) with the
local bounds (9.78) (printed pp. 88--89).

`Section92ActualIsolatedEventTransfersB.FortyFourShapeB` carries the two
`RegularAfterFixing` fields of the selected free ends, which are not clauses
of Definition 9.4(3d) and fail for an irregular weak-good `{44}`. This module
states the shape certificate WITHOUT them (`FortyFourShapeRFB`) and proves the
same node and terminal transfers from it, through the regularity-free event
mass `Section92ActualIsolatedGoodFortyFourRegularityFree`:

* `actual_prefix_isolated_good_fortyFour_transferRFB`: the node transfer with
  cost `ε^υ |log ε|^K` (`K = goodFortyFourLogExponent`), the (9.49) near
  support given on the piece reading of the two selected ports;
* `uniform_isolated_good_fortyFour_transferRFB`: its uniform (every
  measurable weight `H ≤ 1`) form;
* `terminal_good_fortyFour_transferRFB`, `weighted_terminal_good_fortyFour_transferRFB`:
  the terminal transfers of a first `{44}`.

The costs, events, thresholds and boxes are exactly those of the regular
transfers. No support statement, goodness classification or rate is proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualFortyFourRegularityFreeTransfersB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2
open Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualLinkWeightedFoldB Section92ActualLinkWeightedEventsB
open Section92ActualTerminalTransferB Section92ActualTerminalEmptyEndMassB
open Section92ActualTerminalEventTransferB Section92ActualLinkWeightedTerminalB
open scoped ENNReal

noncomputable section

/-! ## The certificate -/

/-- **The `{44}` shape certificate of a piece, without regularity**: the
whole `{44}` pair, its two free ports, the raw Definition 9.4 afterfix reading
(either orientation), the bond and a single molecule component. These are
exactly the fields of `FortyFourShapeB` except `firstRegular`, `lastRegular`. -/
structure FortyFourShapeRFB (B : MoleculeData) where
  pieceShape : B.incidence.PieceIsFortyFour Finset.univ Finset.univ
  F : B.incidence.Atom
  G : B.incidence.Atom
  different : F ≠ G
  wholePair : ({F, G} : Finset B.incidence.Atom) = Finset.univ
  first : B.incidence.Port
  last : B.incidence.Port
  firstOwner : B.incidence.portAtom first = F
  lastOwner : B.incidence.portAtom last = G
  firstFree : (B.incidence.pairPiece F G).IsFreePort first
  lastFree : (B.incidence.pairPiece F G).IsFreePort last
  after : B.incidence.IsThirtyThreeAAfterFixing Finset.univ F G last ∨
    B.incidence.IsThirtyThreeAAfterFixing Finset.univ G F first
  bond : B.incidence.Edge
  bondForm : B.incidence.edgeForm bond = .bond
  single : ∀ c : B.incidence.MoleculeComponent, c = B.incidence.moleculeComponentOfEdge bond

/-- The regular certificate forgets its regularity. -/
def FortyFourShapeB.toRFB {B : MoleculeData} (shape : FortyFourShapeB B) : FortyFourShapeRFB B :=
  ⟨shape.pieceShape, shape.F, shape.G, shape.different, shape.wholePair, shape.first, shape.last,
    shape.firstOwner, shape.lastOwner, shape.firstFree, shape.lastFree, shape.after, shape.bond,
    shape.bondForm, shape.single⟩

/-- **The regularity-free good-`{44}` event mass of a certified piece.** -/
theorem fortyFour_event_massRFB {d : ℕ} (hd : 2 ≤ d) {B : MoleculeData} (wf : B.WellFormed)
    (shape : FortyFourShapeRFB B) (tau : PositiveLayerWidth) {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ Real.exp (-(goodFortyFourThreshold d tau)))
    (Cx Cv : ℝ) (centers : B.incidence.Edge → Position d)
    (boundary : Definition73FixedPhaseConfiguration d B.incidence) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d B.incidence epsilon) *
        isolatedKernel B wf d epsilon boundary
          (goodFortyFourEvent B.layers tau epsilon Cx Cv centers
            (B.incidence.portEdge shape.first) (B.incidence.portEdge shape.last)) ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ goodFortyFourLogExponent d Cx Cv) :=
  Section92ActualIsolatedGoodFortyFourRegularityFree.isolated_good_fortyFour_kernel_event_mass_le
    hd B wf shape.pieceShape shape.F shape.G shape.different shape.wholePair shape.first
    shape.last shape.firstOwner shape.lastOwner shape.firstFree shape.lastFree shape.after
    shape.bond shape.bondForm shape.single tau he hsmall Cx Cv centers boundary

/-! ## The node transfers -/

section Node

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **Good `{44}` without regularity, node transfer.** At an isolated node
whose piece carries the regularity-free `{44}` certificate, with the (9.49)
near support of the two selected ports on the piece reading, the node
transfers with cost `ε^υ |log ε|^K`. -/
theorem actual_prefix_isolated_good_fortyFour_transferRFB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (fortyFour : FortyFourShapeRFB (prefixPieceB output leaf select noTwo index selection))
    (small : p.epsilon ≤ Real.exp (-(goodFortyFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (near : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv index
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection d
              parent ∈
          fortyFourNearEvent p.epsilon
            ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
              fortyFour.first)
            ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
              fortyFour.last)) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d *
        |Real.log p.epsilon| ^ goodFortyFourLogExponent d Cx Cv)) :=
  actual_prefix_isolated_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv index more selection unaffected
        nodeEq
        (fun _ => goodFortyFourEvent (prefixPieceB output leaf select noTwo index selection).layers
          input.tau p.epsilon Cx Cv
            (prefixPieceCenterB p output leaf select noTwo alpha index selection unaffected)
            ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
              fortyFour.first)
            ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
              fortyFour.last))
        (fun _ => measurableSet_goodFortyFourEvent _ _ _ _ _ _ _ _)
        (fun scalar parent nonzero =>
          ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
              highest T horizon Bq BqNonnegative solutionBound alpha Cv index
                (Or.inl (Nat.lt_of_succ_lt more)) selection unaffected Cx radiusBound scalar parent
                  nonzero,
            near scalar parent nonzero⟩)
        _ (fun _ boundary => fortyFour_event_massRFB hd
          (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
          fortyFour input.tau p.epsilon_positive small Cx Cv _ boundary)

/-- **Good `{44}` without regularity, uniformly in the weight** (the weighted
form of `actual_prefix_isolated_good_fortyFour_transferRFB`). -/
theorem uniform_isolated_good_fortyFour_transferRFB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (fortyFour : FortyFourShapeRFB (prefixPieceB output leaf select noTwo index selection))
    (small : p.epsilon ≤ Real.exp (-(goodFortyFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (near : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv index
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection d
              parent ∈
          fortyFourNearEvent p.epsilon
            ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
              fortyFour.first)
            ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
              fortyFour.last)) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d *
        |Real.log p.epsilon| ^ goodFortyFourLogExponent d Cx Cv)) := by
  intro H measurableH weightOne
  exact actual_prefix_weighted_isolated_event_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne
        index more selection unaffected nodeEq
        (fun _ => goodFortyFourEvent (prefixPieceB output leaf select noTwo index selection).layers
          input.tau p.epsilon Cx Cv
            (prefixPieceCenterB p output leaf select noTwo alpha index selection unaffected)
            ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
              fortyFour.first)
            ((prefixPieceB output leaf select noTwo index selection).incidence.portEdge
              fortyFour.last))
        (fun _ => measurableSet_goodFortyFourEvent _ _ _ _ _ _ _ _)
        (fun scalar parent nonzero => by
          have plain := actual_prefix_weighted_lift_ne_zeroB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta beta Bq q ell before highest alpha Cv index
              (Or.inl (Nat.lt_of_succ_lt more)) H weightOne scalar parent nonzero
          exact ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
              highest T horizon Bq BqNonnegative solutionBound alpha Cv index
                (Or.inl (Nat.lt_of_succ_lt more)) selection unaffected Cx radiusBound scalar parent
                  plain, near scalar parent plain⟩)
        _ (fun _ boundary => fortyFour_event_massRFB hd
          (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
          fortyFour input.tau p.epsilon_positive small Cx Cv _ boundary)

end Node

/-! ## The terminal transfers of a first `{44}` -/

section Terminal

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The terminal transfer of a first `{44}`, without regularity.** -/
theorem terminal_good_fortyFour_transferRFB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp
      (-(max (goodFortyFourThreshold d input.tau) (emptyThreshold d))))
    (fortyFour : FortyFourShapeRFB (terminalPieceB output leaf select noTwo))
    (near : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv (terminalIndexB output leaf select)
          (terminalIndexB_guard output leaf select) scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d parent ∈
          fortyFourNearEvent p.epsilon
            ((terminalPieceB output leaf select noTwo).incidence.portEdge fortyFour.first)
            ((terminalPieceB output leaf select noTwo).incidence.portEdge fortyFour.last)) :
    PrefixTerminalTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d *
          |Real.log p.epsilon| ^ goodFortyFourLogExponent d Cx Cv *
        emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) := by
  have unaffected := terminal_unaffectedB output leaf select noTwo
  have pieceWf := generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false
  have pairSmall : p.epsilon ≤ Real.exp (-(goodFortyFourThreshold d input.tau)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))
  have emptySmall : p.epsilon ≤ Real.exp (-(emptyThreshold d)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _)))
  have bound := fortyFour_event_massRFB hd pieceWf fortyFour input.tau p.epsilon_positive
    pairSmall Cx Cv
    (prefixPieceCenterB p output leaf select noTwo alpha (terminalIndexB output leaf select) ∅
      unaffected) (fun _ => 0)
  rw [isolatedKernel, Kernel.const_apply] at bound
  exact terminal_piece_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound emptySmall
      (goodFortyFourEvent (terminalPieceB output leaf select noTwo).layers input.tau p.epsilon Cx
        Cv (prefixPieceCenterB p output leaf select noTwo alpha (terminalIndexB output leaf select)
          ∅ unaffected)
        ((terminalPieceB output leaf select noTwo).incidence.portEdge fortyFour.first)
        ((terminalPieceB output leaf select noTwo).incidence.portEdge fortyFour.last))
      (measurableSet_goodFortyFourEvent _ _ _ _ _ _ _ _)
      (fun scalar parent nonzero =>
        ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
          noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
            highest T horizon Bq BqNonnegative solutionBound alpha Cv
              (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
                unaffected Cx radiusBound scalar parent nonzero,
          near scalar parent nonzero⟩)
      _ bound

/-- **The weighted terminal transfer of a first `{44}`, without regularity.** -/
theorem weighted_terminal_good_fortyFour_transferRFB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp
      (-(max (goodFortyFourThreshold d input.tau) (emptyThreshold d))))
    (fortyFour : FortyFourShapeRFB (terminalPieceB output leaf select noTwo))
    (near : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv (terminalIndexB output leaf select)
          (terminalIndexB_guard output leaf select) scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d parent ∈
          fortyFourNearEvent p.epsilon
            ((terminalPieceB output leaf select noTwo).incidence.portEdge fortyFour.first)
            ((terminalPieceB output leaf select noTwo).incidence.portEdge fortyFour.last)) :
    PrefixTerminalUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d *
          |Real.log p.epsilon| ^ goodFortyFourLogExponent d Cx Cv *
        emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) := by
  have unaffected := terminal_unaffectedB output leaf select noTwo
  have pieceWf := generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false
  have pairSmall : p.epsilon ≤ Real.exp (-(goodFortyFourThreshold d input.tau)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))
  have emptySmall : p.epsilon ≤ Real.exp (-(emptyThreshold d)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _)))
  have bound := fortyFour_event_massRFB hd pieceWf fortyFour input.tau p.epsilon_positive
    pairSmall Cx Cv
    (prefixPieceCenterB p output leaf select noTwo alpha (terminalIndexB output leaf select) ∅
      unaffected) (fun _ => 0)
  rw [isolatedKernel, Kernel.const_apply] at bound
  exact weighted_terminal_piece_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound emptySmall
      (goodFortyFourEvent (terminalPieceB output leaf select noTwo).layers input.tau p.epsilon Cx
        Cv (prefixPieceCenterB p output leaf select noTwo alpha (terminalIndexB output leaf select)
          ∅ unaffected)
        ((terminalPieceB output leaf select noTwo).incidence.portEdge fortyFour.first)
        ((terminalPieceB output leaf select noTwo).incidence.portEdge fortyFour.last))
      (measurableSet_goodFortyFourEvent _ _ _ _ _ _ _ _)
      (fun scalar parent nonzero =>
        ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
          noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
            highest T horizon Bq BqNonnegative solutionBound alpha Cv
              (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
                unaffected Cx radiusBound scalar parent nonzero,
          near scalar parent nonzero⟩)
      _ bound

end Terminal

end

end Boltzmann.Estimates.Section92ActualFortyFourRegularityFreeTransfersB
