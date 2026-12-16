module

public import Boltzmann.Estimates.Section92ActualLinkWeightedEventsB
public import Boltzmann.Estimates.Section92ActualTerminalEventTransferB

/-!
# The weighted terminal of the extended fold

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80) with the local bounds
(9.78) (printed pp. 88–89); Proposition 9.1(3)–(4), (9.6)–(9.9) (pp. 75–77);
Proposition 9.2(2)–(3), (9.16)–(9.19) (p. 77); Proposition 9.3(3)
(pp. 79–83); Definition 9.4(2a),(2b),(3d),(3e),(3f) (pp. 76, 83–84); the
remark before (9.78) (p. 89).

The weighted fold (`Section92ActualLinkWeightedFoldB`) carries, to the
terminal index `N`, the inventory of the Gaussian test `G₀` times the weight
`H` of the links consumed at nodes. Its terminal integral may still carry the
factor `T` of the links consumed at the terminal (their two ends are edges of
the terminal remainder). `PrefixTerminalWeightedTransferB … H T t`: the
inventory of `G₀ · H` at `N` with any finite constant `C` bounds the
normalized source integral of the lift of `G₀ · H · T` by `t · C`.

* `weighted_terminal_event_transferB`: a measurable event of the terminal
  remainder carrying the support of the UNWEIGHTED terminal lift, with
  normalized mass at most `m`, gives the weighted terminal transfer of cost
  `m` for every measurable weight `H ≤ 1` (and `T = 1`): the weighted lift is
  dominated by the unweighted one.
* `weighted_terminal_piece_event_transferB` and the four certificate cases
  (`weighted_terminal_box_transferB`, `weighted_terminal_good_four_pair_transferB`,
  `weighted_terminal_good_fortyFour_transferB`,
  `weighted_terminal_noAtom_transferB`): the weighted forms of the terminal
  transfers of `Section92ActualTerminalEventTransferB`, with the same costs.
* `exists_weighted_terminal_transfer_and_boundB`: the weighted form of
  `exists_terminal_transfer_and_boundB`: one cost `t` per leaf with the
  weighted terminal transfer for every weight and the terminal bound
  `TerminalBoundB`.

## Nonclaims

No terminal link (`T ≠ 1`) is consumed here: the gain of an initially linked
empty end (Proposition 9.2(3), Definition 9.4(3f)) is not produced, and the
terminal bound still asks that every good empty end be paid by an
initial-gain mark (`linkedEmptyPaid`).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkWeightedTerminalB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualOriginalPrefixTransitionReadbackB Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalPrefixJointB2 Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualTerminalTransferB Section92ActualTerminalEmptyEndMassB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualTerminalEventTransferB
open scoped ENNReal

noncomputable section

section Transfers

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A weighted terminal transfer of the actual extended prefix** with cost
`t`: the inventory of the Gaussian test times the fold weight `H` at the
terminal index `N` with any finite constant `C` bounds the normalized source
integral of the lift of the Gaussian test times `H` times the terminal factor
`T` by `t * C`. With `H = T = 1` it is `PrefixTerminalTransferB`. -/
def PrefixTerminalWeightedTransferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (H T : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞)
    (t : ℝ≥0∞) : Prop :=
  let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
  let guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 := by
    dsimp only [n]; omega
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta q ell before highest n guard
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  ∀ C : ℝ≥0∞, GaussianInventoryAtB packet.1 gamma (fun original => G original * H original) C →
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
        ∫⁻ state, packet.1.lift (fun _ original => G original * (H original * T original)) 1 state
          ∂actualSource R.data R.wf d p.epsilon ≤
      t * C

/-- **A uniform weighted terminal transfer**: the weighted terminal transfer
with terminal factor `1` for every measurable weight `H ≤ 1`. -/
def PrefixTerminalUniformTransferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (t : ℝ≥0∞) : Prop :=
  ∀ H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞, Measurable H → (∀ original, H original ≤ 1) →
    PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq gamma q ell before highest alpha Cv H (fun _ => 1) t

/-- **A terminal event mass is a uniform weighted terminal transfer.** A
measurable event of the terminal remainder carrying the support of the
UNWEIGHTED terminal lift, with normalized mass at most `m`, gives the weighted
terminal transfer of cost `m` for every measurable weight `H ≤ 1`: the
weighted lift is dominated by the unweighted one, and on the support the
inventory bounds it by its constant. -/
theorem weighted_terminal_event_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq gamma : ℝ) (gammaNonnegative : 0 ≤ gamma) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
    let guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 := by
      dsimp only [n]; omega
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n guard
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    ∀ E : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence),
      MeasurableSet E →
      (∀ state, packet.1.lift (fun _ original => G original) 1 state ≠ 0 → state ∈ E) →
      ∀ m : ℝ, ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
          actualSource R.data R.wf d p.epsilon E ≤ ENNReal.ofReal m →
        PrefixTerminalUniformTransferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq gamma q ell before highest alpha Cv
          (ENNReal.ofReal m) := by
  intro n guard R packet G E measurableE support m mass H _measurableH weightOne C inventory
  change GaussianInventoryAtB packet.1 gamma (fun original => G original * H original) C
    at inventory
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
      ∫⁻ state, packet.1.lift (fun _ original => G original * (H original * 1)) 1 state
        ∂actualSource R.data R.wf d p.epsilon ≤ _
  simp only [mul_one]
  have bounded : ∀ state,
      packet.1.lift (fun _ original => G original * H original) 1 state ≤
        E.indicator (fun _ => C) state := by
    intro state
    by_cases nonzero : packet.1.lift (fun _ original => G original * H original) 1 state = 0
    · rw [nonzero]
      exact bot_le
    · have plain : packet.1.lift (fun _ original => G original) 1 state ≠ 0 := by
        intro zero
        apply nonzero
        have dominated := packet.2.mono (fun _ original => G original * H original)
          (fun _ original => G original)
          (fun _ original => mul_le_of_le_one_right' (weightOne original)) 1 state
        exact le_antisymm (dominated.trans_eq zero) bot_le
      rw [Set.indicator_of_mem (support state plain)]
      have gaussian : ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) ≤ 1 := by
        apply ENNReal.ofReal_le_one.mpr
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gammaNonnegative)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have inverse : (ENNReal.ofReal
          (nativeUnpaidSpeedB (actualBuildPrefixSpineB output leaf select noTwo n).2 d state))⁻¹ ≤
            1 :=
        ENNReal.inv_le_one.mpr (by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
            (native_unpaid_speed_oneB (actualBuildPrefixSpineB output leaf select noTwo n).2 d
              state))
      refine (inventory.2 1 state).trans ?_
      rw [div_eq_mul_inv]
      calc
        C * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
            (ENNReal.ofReal
              (nativeUnpaidSpeedB (actualBuildPrefixSpineB output leaf select noTwo n).2 d
                state))⁻¹ ≤ C * 1 * 1 := mul_le_mul' (mul_le_mul' le_rfl gaussian) inverse
        _ = C := by rw [mul_one, mul_one]
  calc
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
        ∫⁻ state, packet.1.lift (fun _ original => G original * H original) 1 state
          ∂actualSource R.data R.wf d p.epsilon ≤
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
          ∫⁻ state, E.indicator (fun _ => C) state ∂actualSource R.data R.wf d p.epsilon :=
      mul_le_mul' le_rfl (lintegral_mono bounded)
    _ = C * (ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
          actualSource R.data R.wf d p.epsilon E) := by
      rw [lintegral_indicator_const measurableE]
      ring
    _ ≤ C * ENNReal.ofReal m := mul_le_mul' le_rfl mass
    _ = ENNReal.ofReal m * C := mul_comm _ _

/-- **The weighted terminal transfer of a piece event** (the weighted form of
`terminal_piece_event_transferB`, with the same event and cost). -/
theorem weighted_terminal_piece_event_transferB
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
    (small : p.epsilon ≤ Real.exp (-(emptyThreshold d)))
    (Epiece : Set (Definition73AllEdgeRealAssociatedVariables d
      (terminalPieceB output leaf select noTwo).incidence))
    (measurablePiece : MeasurableSet Epiece)
    (event : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv (terminalIndexB output leaf select)
          (terminalIndexB_guard output leaf select) scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ d parent ∈ Epiece)
    (m : ℝ)
    (mass : ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
      actualSource (terminalPieceB output leaf select noTwo)
        (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon Epiece ≤
        ENNReal.ofReal m) :
    PrefixTerminalUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (ENNReal.ofReal (m * emptyEndMass d p.epsilon Cx Cv ^
        RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) := by
  have dimensionPositive : 0 < d := by omega
  let R := terminalRemainderB output leaf select noTwo
  have unaffected := terminal_unaffectedB output leaf select noTwo
  let center : R.data.incidence.Edge → Position d := fun edge => latticePosition (alpha
    (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (source.molecule.data.incidence.lineOfEdge
        (actualPrefixSourceEdgeB p output leaf select noTwo (terminalIndexB output leaf select)
          edge))))
  let freeCenter : (generalCutOutputData R.data R.wf (∅ : Finset R.data.incidence.Atom)
      true).incidence.Edge → Position d :=
    fun edge => center (isolatedFreeEdgeB R.data R.wf ∅ unaffected edge)
  let E := ThirtyThreeB.leafReader R.data R.wf ∅ d ⁻¹' Epiece ∩
    ActualNativeKeptFreeReadback.freeReader R.data R.wf ∅ d ⁻¹'
      emptyBoxEvent freeCenter (|Real.log p.epsilon| ^ Cx) (|Real.log p.epsilon| ^ Cv)
  have measurableE : MeasurableSet E :=
    ((ThirtyThreeB.measurable_leafReader R.data R.wf ∅ d) measurablePiece).inter
      ((ActualNativeKeptFreeReadback.measurable_freeReader R.data R.wf ∅ d)
        (measurableSet_emptyBoxEvent freeCenter _ _))
  have support : ∀ state,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq q ell before highest alpha Cv (terminalIndexB output leaf select)
        (terminalIndexB_guard output leaf select) 1 state ≠ 0 → state ∈ E := by
    intro state nonzero
    have nonzero' : (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta q ell before highest
        (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
          (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              (fun _ _ => (1 : ℝ≥0∞)) b original) 1 state ≠ 0 := by
      simpa only [mul_one] using nonzero
    have boxed := covered_speed_gaussian_actual_prefix_position_boxB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
        highest T horizon Bq BqNonnegative solutionBound alpha Cv
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) _ 1 state
            nonzero'
    have capped := covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
        highest T horizon Bq BqNonnegative solutionBound alpha Cv
          (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) _ 1 state
            nonzero'
    refine ⟨event 1 state nonzero, ?_⟩
    intro edge
    rw [isolated_free_phaseB R.data R.wf ∅ unaffected state edge]
    exact ⟨(boxed _).trans (radiusBound _), capped _⟩
  have total := normalized_empty_selection_event_le R.data R.wf R.full d dimensionPositive
    p.epsilon_positive small Cx Cv freeCenter Epiece measurablePiece m mass
  rw [prefix_emptyEndCountB output leaf select noTwo (terminalIndexB output leaf select)
    (terminalIndexB_guard output leaf select)] at total
  exact weighted_terminal_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta Bq gamma gammaNonnegative q ell before highest alpha Cv E
      measurableE support _ total

/-- **The weighted terminal transfer of a one-atom first block on the box**
(the weighted form of `terminal_box_transferB`). -/
theorem weighted_terminal_box_transferB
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
    (small : p.epsilon ≤ Real.exp (-(max (fourThreshold d input.tau) (emptyThreshold d))))
    (one : (terminalRemainderB output leaf select noTwo).data.incidence.atomCount = 1) :
    PrefixTerminalUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (ENNReal.ofReal (p.epsilon ^ (-((d : ℝ) - 1)) *
          |Real.log p.epsilon| ^ fourLogExponent d Cx Cv *
        emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) := by
  have unaffected := terminal_unaffectedB output leaf select noTwo
  have pieceOne : (terminalPieceB output leaf select noTwo).incidence.atomCount = 1 :=
    (terminalPieceB_atomCount output leaf select noTwo).trans one
  have pieceWf := generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false
  have boxSmall : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))
  have emptySmall : p.epsilon ≤ Real.exp (-(emptyThreshold d)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _)))
  have bound := isolated_four_kernel_box_mass_le (terminalPieceB output leaf select noTwo) pieceWf
    (by omega) (canonicalSchedule pieceWf)
    (isolated_piece_isFullB _ _ (terminalRemainderB output leaf select noTwo).full ∅ unaffected)
    (canonicalFamily pieceWf) pieceOne (fixed_output_single_bottom_shapeB _ _ ∅ _ _ pieceOne)
    (terminalPieceB output leaf select noTwo).layers input.tau p.epsilon_positive boxSmall Cx Cv
    (prefixPieceCenterB p output leaf select noTwo alpha (terminalIndexB output leaf select) ∅
      unaffected) (fun _ => 0)
  rw [isolatedKernel, Kernel.const_apply] at bound
  exact weighted_terminal_piece_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound emptySmall
      (boxEvent (terminalPieceB output leaf select noTwo).layers input.tau p.epsilon Cx Cv
        (prefixPieceCenterB p output leaf select noTwo alpha (terminalIndexB output leaf select) ∅
          unaffected))
      (measurableSet_boxEvent _ _ _ _ _ _)
      (covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta tau_same beta betaPositive q ell before highest T
          horizon Bq BqNonnegative solutionBound alpha Cv (terminalIndexB output leaf select)
            (terminalIndexB_guard output leaf select) ∅ unaffected Cx radiusBound)
      _ bound

/-- **The weighted terminal transfer of a good `{4}` first block through a
pair condition** (the weighted form of `terminal_good_four_pair_transferB`). -/
theorem weighted_terminal_good_four_pair_transferB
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
    (small : p.epsilon ≤ Real.exp (-(max (goodFourThreshold d input.tau) (emptyThreshold d))))
    (four : FourShapeB (terminalPieceB output leaf select noTwo))
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : (terminalPieceB output leaf select noTwo).incidence.atomKind
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    (pairNear : (goodnessContext input output.word leaf).PositionsNear
        (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
          (terminal_unaffectedB output leaf select noTwo) (four.slot i))
        (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
          (terminal_unaffectedB output leaf select noTwo) (four.slot j)) ∨
      (goodnessContext input output.word leaf).VelocitiesNear
        (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
          (terminal_unaffectedB output leaf select noTwo) (four.slot i))
        (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
          (terminal_unaffectedB output leaf select noTwo) (four.slot j))) :
    PrefixTerminalUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (ENNReal.ofReal (p.epsilon ^ RawIncidence.upsilon d * p.epsilon ^ (-((d : ℝ) - 1)) *
          |Real.log p.epsilon| ^ goodFourLogExponent d Cx Cv *
        emptyEndMass d p.epsilon Cx Cv ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) := by
  have unaffected := terminal_unaffectedB output leaf select noTwo
  have pieceWf := generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false
  have pairSmall : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)))
  have emptySmall : p.epsilon ≤ Real.exp (-(emptyThreshold d)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _)))
  have bound := isolated_good_four_kernel_event_mass_le (terminalPieceB output leaf select noTwo)
    pieceWf hd four.schedule
    (isolated_piece_isFullB _ _ (terminalRemainderB output leaf select noTwo).full ∅ unaffected)
    four.presentations four.one
    (fixed_output_single_bottom_shapeB _ _ ∅ four.schedule four.presentations four.one) i j hij
    hlegal (terminalPieceB output leaf select noTwo).layers input.tau p.epsilon_positive pairSmall
    Cx Cv (prefixPieceCenterB p output leaf select noTwo alpha (terminalIndexB output leaf select)
      ∅ unaffected) 0 (fun _ => 0)
  rw [isolatedKernel, Kernel.const_apply] at bound
  exact weighted_terminal_piece_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound emptySmall
      (goodFourEvent (terminalPieceB output leaf select noTwo).layers input.tau p.epsilon Cx Cv
        (prefixPieceCenterB p output leaf select noTwo alpha (terminalIndexB output leaf select) ∅
          unaffected) (four.slot i) (four.slot j) 0)
      (measurableSet_goodFourEvent _ _ _ _ _ _ _ _ _)
      (fun scalar parent nonzero =>
        ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
          noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
            highest T horizon Bq BqNonnegative solutionBound alpha Cv
              (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
                unaffected Cx radiusBound scalar parent nonzero,
          covered_speed_gaussian_actual_prefix_piece_four_pair_nearB p hd two f0 finite output
            leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
              before highest T horizon Bq BqNonnegative solutionBound alpha Cv
                (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
                  unaffected (four.slot i) (four.slot j) pairNear 0 scalar parent nonzero⟩)
      _ bound

/-- **The weighted terminal transfer of a `{44}` first block** (the weighted
form of `terminal_good_fortyFour_transferB`). -/
theorem weighted_terminal_good_fortyFour_transferB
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
    (fortyFour : FortyFourShapeB (terminalPieceB output leaf select noTwo))
    (positionsNear : (goodnessContext input output.word leaf).PositionsNear
      (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
        (terminal_unaffectedB output leaf select noTwo)
        ((terminalPieceB output leaf select noTwo).incidence.portEdge fortyFour.first))
      (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
        (terminal_unaffectedB output leaf select noTwo)
        ((terminalPieceB output leaf select noTwo).incidence.portEdge fortyFour.last)))
    (velocitiesNear : (goodnessContext input output.word leaf).VelocitiesNearWeak
      (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
        (terminal_unaffectedB output leaf select noTwo)
        ((terminalPieceB output leaf select noTwo).incidence.portEdge fortyFour.first))
      (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
        (terminal_unaffectedB output leaf select noTwo)
        ((terminalPieceB output leaf select noTwo).incidence.portEdge fortyFour.last))) :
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
  have bound := isolated_good_fortyFour_kernel_event_mass_le hd
    (terminalPieceB output leaf select noTwo) pieceWf
    fortyFour.pieceShape fortyFour.F fortyFour.G fortyFour.different fortyFour.wholePair
    fortyFour.first fortyFour.last fortyFour.firstOwner fortyFour.lastOwner
    fortyFour.firstFree fortyFour.lastFree fortyFour.firstRegular fortyFour.lastRegular
    fortyFour.after fortyFour.bond fortyFour.bondForm fortyFour.single input.tau
    p.epsilon_positive pairSmall Cx Cv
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
          covered_speed_gaussian_actual_prefix_piece_fortyFour_nearB p hd two f0 finite output
            leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
              before highest T horizon Bq BqNonnegative solutionBound alpha Cv
                (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
                  unaffected _ _ positionsNear velocitiesNear scalar parent nonzero⟩)
      _ bound

/-- **The weighted terminal transfer of a remainder without atoms** (the
weighted form of `terminal_noAtom_transferB`). -/
theorem weighted_terminal_noAtom_transferB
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
    (small : p.epsilon ≤ Real.exp (-(emptyThreshold d)))
    (zero : (terminalRemainderB output leaf select noTwo).data.incidence.atomCount = 0) :
    PrefixTerminalUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (ENNReal.ofReal (1 * emptyEndMass d p.epsilon Cx Cv ^
        RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) := by
  have pieceZero : (terminalPieceB output leaf select noTwo).incidence.atomCount = 0 :=
    (terminalPieceB_atomCount output leaf select noTwo).trans zero
  haveI : IsEmpty (terminalPieceB output leaf select noTwo).incidence.Atom :=
    Fintype.card_eq_zero_iff.mp (by rw [Identity.card]; exact pieceZero)
  have pieceWf := generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf ∅ false
  haveI noEdge : IsEmpty (terminalPieceB output leaf select noTwo).incidence.Edge :=
    ⟨fun edge => fixed_output_no_emptyB (terminalRemainderB output leaf select noTwo).data
      (terminalRemainderB output leaf select noTwo).wf ∅ edge
        (emptyEnd_of_isEmpty_atom (terminalPieceB output leaf select noTwo) pieceWf edge)⟩
  have edgeZero : (terminalPieceB output leaf select noTwo).incidence.edgeCount = 0 := by
    simpa only [Identity.card] using
      (Fintype.card_eq_zero (α := (terminalPieceB output leaf select noTwo).incidence.Edge))
  have mass := normalized_actualSource_emptyBox_of_isEmpty_atom
    (terminalPieceB output leaf select noTwo) pieceWf d (by omega) p.epsilon_positive
    (fun _ => 0) 0 0
  rw [edgeZero, pow_zero] at mass
  exact weighted_terminal_piece_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound small
      (emptyBoxEvent (fun _ => 0) 0 0) (measurableSet_emptyBoxEvent _ _ _)
      (fun _ _ _ edge => isEmptyElim edge) 1 (by rw [mass, ENNReal.ofReal_one])

end Transfers

/-! ## The dispatch on the terminal certificate -/

section Dispatch

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The weighted terminal of the fold, with its (9.78) bound** (the weighted
form of `exists_terminal_transfer_and_boundB`): for a leaf with a terminal
certificate, below the terminal threshold, one cost `t` (the same at every
lattice label, choice, orientation, schedule and angle) with the uniform
weighted terminal transfer, satisfying `TerminalBoundB` for every `c₁ ≥ 1`
and every `K₁ ≥ max 0 terminalLogExponent`, provided every good empty end is
paid by an initial-gain mark. -/
theorem exists_weighted_terminal_transfer_and_boundB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (small : p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)))
    (linkedEmptyPaid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card)
    (certificate : TerminalBlockCertificateB output leaf select noTwo) :
    ∃ t : ℝ≥0∞,
      (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
        PrefixTerminalUniformTransferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq gamma q ell before highest alpha Cv t) ∧
      ∀ c₁ K₁ : ℝ, 1 ≤ c₁ → 0 ≤ K₁ → terminalLogExponent d Cx Cv ≤ K₁ →
        TerminalBoundB output leaf select c₁ K₁ t := by
  have positive := p.epsilon_positive
  have thresholdOne : 1 ≤ terminalThreshold d input.tau :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have logOne : 1 ≤ |Real.log p.epsilon| :=
    thresholdOne.trans (le_abs_log_of_le_exp positive small)
  have epsilonOne : p.epsilon ≤ 1 :=
    small.trans (Real.exp_le_one_iff.mpr (by linarith))
  have emptyThresholdLe : emptyThreshold d ≤ terminalThreshold d input.tau :=
    (le_max_right _ _).trans (le_max_right _ _)
  have pairThresholdLe : goodFourThreshold d input.tau ≤ terminalThreshold d input.tau :=
    le_max_left _ _
  have fortyFourThresholdLe : goodFortyFourThreshold d input.tau ≤
      terminalThreshold d input.tau :=
    (le_max_left _ _).trans (le_max_right _ _)
  have smallOf : ∀ {threshold : ℝ}, threshold ≤ terminalThreshold d input.tau →
      p.epsilon ≤ Real.exp (-(max threshold (emptyThreshold d))) := fun le =>
    small.trans (Real.exp_le_exp.mpr (neg_le_neg (max_le le emptyThresholdLe)))
  have emptySmall : p.epsilon ≤ Real.exp (-(emptyThreshold d)) :=
    small.trans (Real.exp_le_exp.mpr (neg_le_neg emptyThresholdLe))
  have farNonnegative : 0 ≤ p.epsilon ^ RawIncidence.upsilon d := Real.rpow_nonneg positive.le _
  have badNonnegative : 0 ≤ p.epsilon ^ (-((d : ℝ) - 1)) := Real.rpow_nonneg positive.le _
  have logNonnegative : ∀ K : ℝ, 0 ≤ |Real.log p.epsilon| ^ K := fun K =>
    Real.rpow_nonneg (abs_nonneg _) K
  have emptyExponent : ∀ K₁ : ℝ, terminalLogExponent d Cx Cv ≤ K₁ →
      emptyEndLogExponent d Cx Cv ≤ K₁ := fun _ exponent =>
    ((le_max_right _ _).trans (le_max_right _ _)).trans exponent
  cases certificate with
  | box X lookup four paid one =>
      refine ⟨_, fun alpha choices orientations schedule theta =>
        weighted_terminal_box_transferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
            before highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound
              (smallOf ((fourThreshold_le_goodFourThreshold d input.tau).trans pairThresholdLe))
                one, fun c₁ K₁ one_le_c₁ _ exponent => ?_⟩
      exact terminal_bound_of_blockB output leaf select positive epsilonOne logOne c₁ K₁ one_le_c₁
        Cx Cv (emptyExponent K₁ exponent) linkedEmptyPaid _
        (mul_nonneg badNonnegative (logNonnegative _))
        (terminal_box_blockB output leaf select lookup four paid positive epsilonOne logOne c₁ K₁
          one_le_c₁ Cx Cv (((le_max_left _ _).trans (le_max_left _ _)).trans exponent))
  | pair X lookup four shape i j hij hlegal pairNear =>
      refine ⟨_, fun alpha choices orientations schedule theta =>
        weighted_terminal_good_four_pair_transferB p hd two f0 finite output leaf select noTwo
          choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q
            ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound
              (smallOf pairThresholdLe) shape i j hij hlegal pairNear,
        fun c₁ K₁ one_le_c₁ _ exponent => ?_⟩
      exact terminal_bound_of_blockB output leaf select positive epsilonOne logOne c₁ K₁ one_le_c₁
        Cx Cv (emptyExponent K₁ exponent) linkedEmptyPaid _
        (mul_nonneg (mul_nonneg farNonnegative badNonnegative) (logNonnegative _))
        (terminal_pair_blockB output leaf select lookup four positive epsilonOne logOne c₁ K₁
          one_le_c₁ Cx Cv (((le_max_right _ _).trans (le_max_left _ _)).trans exponent))
  | noAtom empty =>
      obtain ⟨blockOne, weightOne⟩ := terminal_noAtom_ledger output leaf select empty
      refine ⟨_, fun alpha choices orientations schedule theta =>
        weighted_terminal_noAtom_transferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
            before highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound
              emptySmall (terminal_noAtom_atomCount output leaf select noTwo empty),
        fun c₁ K₁ one_le_c₁ K₁Nonnegative exponent => ?_⟩
      refine terminal_bound_of_blockB output leaf select positive epsilonOne logOne c₁ K₁
        one_le_c₁ Cx Cv (emptyExponent K₁ exponent) linkedEmptyPaid 1 zero_le_one ?_
      rw [blockOne, weightOne, one_mul, mul_one]
      exact one_le_mul_of_one_le_of_one_le one_le_c₁ (Real.one_le_rpow logOne K₁Nonnegative)
  | fortyFour X lookup ff shape positionsNear velocitiesNear =>
      refine ⟨_, fun alpha choices orientations schedule theta =>
        weighted_terminal_good_fortyFour_transferB p hd two f0 finite output leaf select noTwo
          choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q
            ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound
              (smallOf fortyFourThresholdLe) shape positionsNear velocitiesNear,
        fun c₁ K₁ one_le_c₁ _ exponent => ?_⟩
      exact terminal_bound_of_blockB output leaf select positive epsilonOne logOne c₁ K₁ one_le_c₁
        Cx Cv (emptyExponent K₁ exponent) linkedEmptyPaid _
        (mul_nonneg farNonnegative (logNonnegative _))
        (terminal_fortyFour_blockB output leaf select lookup ff positive epsilonOne logOne c₁ K₁
          one_le_c₁ Cx Cv (((le_max_left _ _).trans (le_max_right _ _)).trans exponent))

end Dispatch

end

end Boltzmann.Estimates.Section92ActualLinkWeightedTerminalB
