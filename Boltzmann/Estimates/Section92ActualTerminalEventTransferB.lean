module

public import Boltzmann.Estimates.Section92ActualPerLeafRateB
public import Boltzmann.Estimates.Section92ActualIsolatedEventTransfersB
public import Boltzmann.Estimates.Section92ActualTerminalEmptyEndMassB

/-!
# The terminal event transfer of the extended fold

Locked arXiv:2408.07818v3: the fold (9.74)–(9.80) with the local bounds
(9.78) (printed pp. 88–89); Proposition 9.1(3)–(4), (9.6)–(9.9)
(pp. 75–77); Proposition 9.2(2), (9.16)–(9.17) (p. 77); Proposition 9.3(3)
(pp. 79–83); Definition 9.4(2a),(2b),(3d),(3e),(3f) (pp. 76, 83–84); the
normalization (7.6) (p. 65).

`Section92ActualTerminalTransferB` reduces the terminal of the fold to an
event of the terminal remainder `R_N` (`terminal_event_transferB`), and its
literal box cost loses the collision constraint of the first block, i.e. a
factor `ε^{-(d-1)}` against (9.78). This module produces terminal transfers
that KEEP the constraint, and checks the terminal bound of
`sector_constant_le_nineEightyOneB`.

## The terminal event

`R_N` is cut along the selection of no atom
(`Section92ActualTerminalEmptyEndMassB`): the fixed output
`terminalPieceB` carries every atom of `R_N` (the first block of the plan)
with its collision constraints, measured by its OWN actual source; the free
output carries exactly the empty ends of the leaf target. The event is "the
piece reading lies in `E_piece`, every empty edge lies in its logarithmic
phase box". Its normalized mass is `m · (ε^{-(d-1)} |log ε|^{d(Cx+Cv)+1})^#ee`
when the normalized piece mass of `E_piece` is at most `m`
(`terminal_piece_event_transferB`; the empty boxes are read on the support
from the position box and the velocity cap of the fold, through the
unaffected cut).

* `terminal_box_transferB`: a one-atom piece and the box event of the bad
  `{4}` pilot, `m = ε^{-(d-1)} |log ε|^K` (Proposition 9.1(3)).
* `terminal_good_four_pair_transferB`: the (9.16) pair event,
  `m = ε^υ ε^{-(d-1)} |log ε|^K` (Proposition 9.2(2)).
* `terminal_good_fortyFour_transferB`: the (9.49) event, `m = ε^υ |log ε|^K`
  (Proposition 9.3(3)).
* `terminal_noAtom_transferB`: a remainder without atoms (an empty plan),
  `m = 1`.

## The terminal bound

`terminal_bound_of_blockB` checks the hypothesis `terminalBound` of
`sector_constant_le_nineEightyOneB` (`TerminalBoundB`) for the cost
`ofReal (m · (ε^{-(d-1)} |log ε|^{d(Cx+Cv)+1})^#ee)` from one block
inequality `w_N · m ≤ c₁ |log ε|^K₁ · f_N` and the once-gain ledger of the
empty ends. The block inequality is checked per case when the first run
component `X` (index `0`) is a `{4}` or a `{44}` (`terminal_block_eq_of_isolated`:
its isolated block is the block at the terminal index): the box event for
a `{4}` that is not good or carries an initial-gain mark (the mark pays
`ε^υ` through `prefixGainWeightB`), the pair event for any `{4}`, the (9.49)
event for a `{44}`; an empty plan carries factor and weight `1`
(`terminal_noAtom_ledger`). `exists_terminal_transfer_and_boundB` dispatches
on the certificate `TerminalBlockCertificateB` and produces one cost `t` with
the terminal transfer (at every label, choice, orientation, schedule and
angle) and `TerminalBoundB` for every `c₁ ≥ 1`, `K₁ ≥ max 0 terminalLogExponent`.
`exists_terminal_costs_per_leafB` states it for all leaves of an output in
the literal form of the two terminal hypotheses of
`exists_actual_word_981_capped_per_leafB`.

## Premises left open, and the readers that would derive them

* `one` (`R_N` has one atom), `FourShapeB`/`FortyFourShapeB` of the
  terminal piece, and the slot/port pair conditions at its target edges:
  the frame invariant of the reversed build (`BuildFrameB.walk_drop` and the
  `image` field in `Section92ActualWordBuildPrefixB`, both private) would
  give that the atoms of `R_N` are those of the first plan block, and a port
  reader of the first component would identify Definition 9.4's ports with
  the piece slots; neither is public.
* `linkedEmptyPaid`: every good empty end is paid by an initial-gain mark
  (`goodEmptyCount ≤ #onEmpty`; `linkedEmptyPaid_of_marked` derives it from
  "every initially linked empty end is marked"). An initially linked unmarked empty end
  (Definition 9.4(3f)) gains `ε^υ` only through the initial-link factor
  (9.18) (Proposition 9.2(3)), which the fold's test does not expose. The
  same holds for a `{4}` that is good only through an initial link: no
  certificate covers it.
* `radiusBound`: the prefix box radius at the cap is at most `|log ε|^Cx`.
  `originalLineTubeRadius_le_log_power_of_atomCount` derives it with
  `Cx = Cv + Cm + 1` from a line atom count at most `|log ε|^Cm` and
  `√d + 3H ≤ |log ε|`.

## Nonclaims

No node transfer, no (9.54) count, no Proposition 9.7 and no rate. The
(3e)/(3f) initial-link gains are not produced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualTerminalEventTransferB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualIsolatedGoodEventMass Section92ActualIsolatedEventTransfersB
open Section92ActualTerminalTransferB Section92ActualTerminalEmptyEndMassB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open scoped ENNReal

noncomputable section

/-! ## The terminal remainder and its piece -/

section TerminalPiece

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The terminal index `N = length - 1` of the extended plan. -/
abbrev terminalIndexB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) : ℕ :=
  (refinePlanB select (outputMolecule output.word leaf)).length - 1

theorem terminalIndexB_guard (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) :
    terminalIndexB output leaf select <
        (refinePlanB select (outputMolecule output.word leaf)).length ∨
      terminalIndexB output leaf select = 0 := by
  unfold terminalIndexB
  omega

/-- The terminal remainder `R_N`. -/
abbrev terminalRemainderB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    FreeRemainder (output.word.target leaf.1) :=
  actualBuildPrefixFreeRemainderB output leaf select noTwo (terminalIndexB output leaf select)

/-- **The terminal piece**: the fixed output of the cut of `R_N` selecting
no atom. It carries every atom of `R_N` and every edge that is not an empty
end, with the collision constraints of its atoms. -/
abbrev terminalPieceB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    MoleculeData :=
  prefixPieceB output leaf select noTwo (terminalIndexB output leaf select) ∅

/-- The cut of `R_N` selecting no atom is unaffected. -/
theorem terminal_unaffectedB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (terminalRemainderB output leaf select noTwo).wf.linePathWellFormed ∅) :=
  empty_selection_unaffected (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf

/-- The terminal piece has the atoms of `R_N`. -/
theorem terminalPieceB_atomCount (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    (terminalPieceB output leaf select noTwo).incidence.atomCount =
      (terminalRemainderB output leaf select noTwo).data.incidence.atomCount :=
  empty_selection_fixed_atomCount (terminalRemainderB output leaf select noTwo).data
    (terminalRemainderB output leaf select noTwo).wf

end TerminalPiece

/-! ## The prefix box radius from a line atom count -/

/-- **The prefix box radius from a line atom count.** If the line carries at
most `|log ε|^Cm` atoms, `|log ε| ≥ 1`, `Cv, Cm ≥ 0` and
`√d + 3H ≤ |log ε|` (`H` the original clock horizon, fixed before `ε`), the
radius `originalLineTubeRadius` at the cap `|log ε|^Cv` is at most
`|log ε|^(Cv + Cm + 1)`. This discharges `radiusBound` with
`Cx = Cv + Cm + 1`. -/
theorem originalLineTubeRadius_le_log_power_of_atomCount (d : ℕ) (data : MoleculeData)
    (hpath : data.incidence.LinePathWellFormed) (tau : PositiveLayerWidth)
    {epsilon Cv Cm : ℝ} (CvNonnegative : 0 ≤ Cv) (CmNonnegative : 0 ≤ Cm)
    (logOne : 1 ≤ |Real.log epsilon|) (line : data.incidence.Line)
    (count : (ActualOriginalClockHorizon.originalLineAtomCount hpath line : ℝ) ≤
      |Real.log epsilon| ^ Cm)
    (small : Real.sqrt (d : ℝ) + 3 * ActualOriginalClockHorizon.originalClockHorizon data tau ≤
      |Real.log epsilon|) :
    ActualOriginalClockHorizon.originalLineTubeRadius d data hpath tau
        (|Real.log epsilon| ^ Cv) line ≤ |Real.log epsilon| ^ (Cv + Cm + 1) := by
  set L := |Real.log epsilon| with LDef
  have positiveL : 0 < L := zero_lt_one.trans_le logOne
  have horizonNonnegative : 0 ≤ ActualOriginalClockHorizon.originalClockHorizon data tau := by
    unfold ActualOriginalClockHorizon.originalClockHorizon
    positivity
  set H := ActualOriginalClockHorizon.originalClockHorizon data tau with HDef
  set N := (ActualOriginalClockHorizon.originalLineAtomCount hpath line : ℝ) with NDef
  have powerV : 1 ≤ L ^ Cv := Real.one_le_rpow logOne CvNonnegative
  have powerM : 1 ≤ L ^ Cm := Real.one_le_rpow logOne CmNonnegative
  have sqrtNonnegative : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  have product : L ^ (Cv + Cm) = L ^ Cv * L ^ Cm := Real.rpow_add positiveL Cv Cm
  have productOne : 1 ≤ L ^ (Cv + Cm) := by
    rw [product]
    nlinarith
  unfold ActualOriginalClockHorizon.originalLineTubeRadius
  rw [← HDef, ← NDef, Real.rpow_add_one positiveL.ne', product]
  have countTerm : 2 * L ^ Cv * (N * H) ≤ 2 * L ^ Cv * (L ^ Cm * H) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right count horizonNonnegative
  have sqrtTerm : Real.sqrt (d : ℝ) ≤ Real.sqrt (d : ℝ) * (L ^ Cv * L ^ Cm) := by
    rw [← product]
    nlinarith
  have horizonTerm : H * L ^ Cv ≤ H * (L ^ Cv * L ^ Cm) := by
    apply mul_le_mul_of_nonneg_left _ horizonNonnegative
    nlinarith
  have scaled := mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ L ^ Cv * L ^ Cm)
  nlinarith

/-! ## The terminal transfer of a piece event -/

section Transfers

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The terminal transfer of a piece event.** On the support of the
terminal lift, let the reading of the terminal piece lie in a measurable
event `E_piece` whose normalized mass under the piece's OWN actual source is
at most `m`. The empty ends of the leaf target are read on the support in
their logarithmic phase boxes (the position box of the fold, at radius at
most `|log ε|^Cx`, and the velocity cap). The terminal transfers with cost
`m · (ε^{-(d-1)} |log ε|^{d(Cx+Cv)+1}) ^ #ee`: the piece keeps its collision
constraints and each empty end costs its (9.8). -/
theorem terminal_piece_event_transferB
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
    PrefixTerminalTransferB p hd two f0 finite output leaf select noTwo choices orientations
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
  exact terminal_event_transferB p hd two f0 finite output leaf select noTwo choices orientations
    schedule theta beta Bq gamma gammaNonnegative q ell before highest alpha Cv E measurableE
      support _ total

/-- **The terminal transfer of a one-atom first block on the box** (the bad
`{4}` pilot, Proposition 9.1(3)): with `R_N` of one atom, the piece reading
lies in the box event on the support, of normalized mass at most
`ε^{-(d-1)} |log ε|^K`; the cost is that times the empty-end masses. -/
theorem terminal_box_transferB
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
    PrefixTerminalTransferB p hd two f0 finite output leaf select noTwo choices orientations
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
  exact terminal_piece_event_transferB p hd two f0 finite output leaf select noTwo choices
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

/-- **The terminal transfer of a good `{4}` first block through a pair
condition** (Definition 9.4(3e), Proposition 9.2(2)): the piece reading lies
on the support in the (9.16) pair event of two legal slots, derived from
`PositionsNear` or `VelocitiesNear` at their target edges; the normalized
piece mass is at most `ε^υ ε^{-(d-1)} |log ε|^K`. -/
theorem terminal_good_four_pair_transferB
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
    PrefixTerminalTransferB p hd two f0 finite output leaf select noTwo choices orientations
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
  exact terminal_piece_event_transferB p hd two f0 finite output leaf select noTwo choices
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

/-- **The terminal transfer of a `{44}` first block** (Definition 9.4(3d),
Proposition 9.3(3)): the piece reading lies on the support in the (9.49)
event of its two free ports, derived from `PositionsNear` and
`VelocitiesNearWeak` at their target edges; the normalized piece mass is at
most `ε^υ |log ε|^K`. -/
theorem terminal_good_fortyFour_transferB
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
          covered_speed_gaussian_actual_prefix_piece_fortyFour_nearB p hd two f0 finite output
            leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
              before highest T horizon Bq BqNonnegative solutionBound alpha Cv
                (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select) ∅
                  unaffected _ _ positionsNear velocitiesNear scalar parent nonzero⟩)
      _ bound

/-- **The terminal transfer of a remainder without atoms** (an empty plan):
the terminal piece has neither atoms nor edges, its normalized mass is one,
and the cost is the empty-end masses alone. -/
theorem terminal_noAtom_transferB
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
    PrefixTerminalTransferB p hd two f0 finite output leaf select noTwo choices orientations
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
  exact terminal_piece_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound small
      (emptyBoxEvent (fun _ => 0) 0 0) (measurableSet_emptyBoxEvent _ _ _)
      (fun _ _ _ edge => isEmptyElim edge) 1 (by rw [mass, ENNReal.ofReal_one])

end Transfers

/-! ## The first block of the plan and the terminal bound -/

section Ledger

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

private theorem singleton_atom_eq {M : RawIncidence} {X : M.CutComponent} {n m : M.Atom}
    (hn : X.atoms = {n}) (hm : X.atoms = {m}) : n = m := by
  have member : n ∈ X.atoms := by rw [hn]; exact Finset.mem_singleton_self n
  rw [hm] at member
  exact Finset.mem_singleton.mp member

private theorem not_isTwo_of_isFour {M : RawIncidence} {X : M.CutComponent} (four : X.IsFour) :
    ¬ X.IsTwo := by
  rintro ⟨n, hn, twoAt⟩
  obtain ⟨m, hm, degree⟩ := four
  have same := singleton_atom_eq hn hm
  subst same
  have twoDegree := twoAt.1
  omega

private theorem not_isThree_of_isFour {M : RawIncidence} {X : M.CutComponent} (four : X.IsFour) :
    ¬ X.IsThree := by
  rintro ⟨n, hn, threeDegree⟩
  obtain ⟨m, hm, degree⟩ := four
  have same := singleton_atom_eq hn hm
  subst same
  omega

private theorem not_singleton_of_pair {M : RawIncidence} {X : M.CutComponent} {n m k : M.Atom}
    (different : m ≠ k) (pair : X.atoms = {m, k}) : X.atoms ≠ {n} := by
  intro single
  have card : X.atoms.card = 2 := by rw [pair, Finset.card_pair different]
  rw [single, Finset.card_singleton] at card
  norm_num at card

private theorem not_isTwo_of_isFortyFour {M : RawIncidence} {X : M.CutComponent}
    (ff : X.IsFortyFour) : ¬ X.IsTwo := by
  rintro ⟨n, hn, -⟩
  obtain ⟨m, k, different, pair, -⟩ := ff
  exact not_singleton_of_pair different pair hn

private theorem not_isThree_of_isFortyFour {M : RawIncidence} {X : M.CutComponent}
    (ff : X.IsFortyFour) : ¬ X.IsThree := by
  rintro ⟨n, hn, -⟩
  obtain ⟨m, k, different, pair, -⟩ := ff
  exact not_singleton_of_pair different pair hn

/-- **The plan of a leaf whose first run component is a `{4}` or a `{44}`
starts with the isolated block of that component**, of source index `0`. -/
theorem refinePlanB_eq_cons_of_isolated (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X)
    (isolated : X.IsFour ∨ X.IsFortyFour) :
    ∃ rest, refinePlanB select (outputMolecule output.word leaf) =
      (⟨X.atoms, .isolated, false, 0⟩ : BlockB (output.word.target leaf.1).incidence) :: rest := by
  have notTwo : ¬ X.IsTwo := isolated.elim not_isTwo_of_isFour not_isTwo_of_isFortyFour
  have notThree : ¬ X.IsThree := isolated.elim not_isThree_of_isFour not_isThree_of_isFortyFour
  have component : refineComponentB (select 0) 0 X =
      [(⟨X.atoms, .isolated, false, 0⟩ : BlockB (output.word.target leaf.1).incidence)] := by
    unfold refineComponentB
    rw [ite_eq_right notTwo, ite_eq_right notThree, ite_eq_left isolated]
  cases molecule : outputMolecule output.word leaf with
  | nil =>
      rw [molecule] at lookup
      simp at lookup
  | cons Y rest =>
      rw [molecule] at lookup
      have same : Y = X := by simpa using lookup
      subst same
      refine ⟨refinePlanFromB select (0 + 1) rest, ?_⟩
      simp only [refinePlanB, refinePlanFromB]
      rw [component]
      rfl

/-- **The block at the terminal index is the isolated block of the first
run component** when that component is a `{4}` or a `{44}`. -/
theorem terminal_block_eq_of_isolated (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X)
    (isolated : X.IsFour ∨ X.IsFortyFour) :
    (refinePlanB select (outputMolecule output.word leaf)).reverse[
        terminalIndexB output leaf select]? =
      some (⟨X.atoms, .isolated, false, 0⟩ : BlockB (output.word.target leaf.1).incidence) := by
  obtain ⟨rest, plan⟩ := refinePlanB_eq_cons_of_isolated output leaf select lookup isolated
  unfold terminalIndexB
  rw [plan, List.reverse_cons, List.length_cons, Nat.add_sub_cancel]
  have last : (rest.reverse ++
      [(⟨X.atoms, .isolated, false, 0⟩ : BlockB (output.word.target leaf.1).incidence)])[
        rest.reverse.length]? =
      some (⟨X.atoms, .isolated, false, 0⟩ : BlockB (output.word.target leaf.1).incidence) :=
    List.getElem?_concat_length
  rwa [List.length_reverse] at last

/-- The (9.78) factor at the terminal index for a first `{4}`. -/
theorem terminal_blockFactor_of_four (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (four : X.IsFour) :
    prefixBlockFactorB output leaf select (terminalIndexB output leaf select) =
      (if InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take 0) X
        then epsilon ^ RawIncidence.upsilon d else 1) * epsilon ^ (-((d : ℝ) - 1)) := by
  unfold prefixBlockFactorB
  rw [terminal_block_eq_of_isolated output leaf select lookup (Or.inl four), Option.elim_some]
  exact isolated_block_factorB_of_four output leaf
    (B := ⟨X.atoms, .isolated, false, 0⟩) lookup four rfl

/-- The (9.78) factor at the terminal index for a first `{44}`: `ε^υ` (a
classified `{44}` is good). -/
theorem terminal_blockFactor_of_fortyFour (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (ff : X.IsFortyFour) :
    prefixBlockFactorB output leaf select (terminalIndexB output leaf select) =
      epsilon ^ RawIncidence.upsilon d := by
  unfold prefixBlockFactorB
  rw [terminal_block_eq_of_isolated output leaf select lookup (Or.inr ff), Option.elim_some]
  exact isolated_block_factorB_of_fortyFour_classified output leaf
    (B := ⟨X.atoms, .isolated, false, 0⟩) lookup ff rfl

/-- The initial-gain weight at the terminal index: the weight of the marks
at the atoms of the first run component. -/
theorem terminal_gainWeight_of_isolated (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X)
    (isolated : X.IsFour ∨ X.IsFortyFour) :
    prefixGainWeightB output leaf select (terminalIndexB output leaf select) =
      InitialGainAllocation.weight d epsilon
        (InitialGainAllocation.onAtoms (inheritedGain output.word leaf) X.atoms) := by
  unfold prefixGainWeightB
  rw [terminal_block_eq_of_isolated output leaf select lookup isolated, Option.elim_some]
  show (if TagB.isolated = TagB.two then 1 else componentGainWeightCore output leaf 0) = _
  rw [ite_eq_right (by decide)]
  unfold componentGainWeightCore
  rw [lookup, Option.elim_some]

/-- **A marked first `{4}` pays `ε^υ` through its weight**: an initial-gain
mark at its atom makes the terminal weight at most `ε^υ`. -/
theorem terminal_gainWeight_le_of_gain (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X)
    (isolated : X.IsFour ∨ X.IsFortyFour)
    (marked : InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) :
    prefixGainWeightB output leaf select (terminalIndexB output leaf select) ≤
      epsilon ^ RawIncidence.upsilon d := by
  rw [terminal_gainWeight_of_isolated output leaf select lookup isolated]
  have nonempty := (InitialGainAllocation.hasGainAt_iff_nonempty _ _).mp marked
  have far : initialLinkFarFactor d epsilon = epsilon ^ RawIncidence.upsilon d := rfl
  unfold InitialGainAllocation.weight
  rw [far]
  exact pow_le_of_le_one (Real.rpow_nonneg positive.le _)
    (Real.rpow_le_one positive.le small (RawIncidence.upsilon_pos d).le)
    (Finset.card_ne_zero.mpr nonempty)

/-- **The once-gain ledger of the empty ends.** If every good empty end is
paid by an initial-gain mark (`linkedEmptyPaid`), the empty-end weight times
the empty-end masses is at most `(c₁ |log ε|^K₁)^#ee` times the empty-end
factors `ε^{-(d-1)·#ee} ε^{υ·#good ee}` of (9.79). -/
theorem terminal_empty_ledgerB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) (logOne : 1 ≤ |Real.log epsilon|)
    (c₁ K₁ : ℝ) (one_le_c₁ : 1 ≤ c₁) (Cx Cv : ℝ)
    (exponent : emptyEndLogExponent d Cx Cv ≤ K₁)
    (linkedEmptyPaid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card) :
    emptyGainWeightCore output leaf * emptyEndMass d epsilon Cx Cv ^
        RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence ≤
      (c₁ * |Real.log epsilon| ^ K₁) ^
          RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
        ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, emptyEndFactorCore output leaf e := by
  rw [emptyEndFactorCore_prod output leaf positive]
  set L := |Real.log epsilon| with LDef
  set ee := RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence
    with eeDef
  have positiveL : 0 < L := zero_lt_one.trans_le logOne
  have far : emptyGainWeightCore output leaf = (epsilon ^ RawIncidence.upsilon d) ^
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card := rfl
  have badPower : epsilon ^ (-((d : ℝ) - 1) * (ee : ℝ)) = (epsilon ^ (-((d : ℝ) - 1))) ^ ee :=
    Real.rpow_mul_natCast positive.le _ _
  have goodPower : epsilon ^ (RawIncidence.upsilon d * (goodEmptyCount input output.word leaf : ℝ)) =
      (epsilon ^ RawIncidence.upsilon d) ^ goodEmptyCount input output.word leaf :=
    Real.rpow_mul_natCast positive.le _ _
  rw [far, badPower, goodPower]
  unfold emptyEndMass
  rw [← LDef, mul_pow]
  have farNonnegative : 0 ≤ epsilon ^ RawIncidence.upsilon d := Real.rpow_nonneg positive.le _
  have farOne : epsilon ^ RawIncidence.upsilon d ≤ 1 :=
    Real.rpow_le_one positive.le small (RawIncidence.upsilon_pos d).le
  have farLe : (epsilon ^ RawIncidence.upsilon d) ^
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card ≤
      (epsilon ^ RawIncidence.upsilon d) ^ goodEmptyCount input output.word leaf :=
    pow_le_pow_of_le_one farNonnegative farOne linkedEmptyPaid
  have logLe : L ^ emptyEndLogExponent d Cx Cv ≤ c₁ * L ^ K₁ :=
    (Real.rpow_le_rpow_of_exponent_le logOne exponent).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg positiveL.le _) one_le_c₁)
  have logPowerLe : (L ^ emptyEndLogExponent d Cx Cv) ^ ee ≤ (c₁ * L ^ K₁) ^ ee :=
    pow_le_pow_left₀ (Real.rpow_nonneg positiveL.le _) logLe ee
  have badNonnegative : 0 ≤ (epsilon ^ (-((d : ℝ) - 1))) ^ ee :=
    pow_nonneg (Real.rpow_nonneg positive.le _) ee
  calc
    (epsilon ^ RawIncidence.upsilon d) ^
          (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card *
        ((epsilon ^ (-((d : ℝ) - 1))) ^ ee * (L ^ emptyEndLogExponent d Cx Cv) ^ ee) =
        (epsilon ^ (-((d : ℝ) - 1))) ^ ee *
          ((epsilon ^ RawIncidence.upsilon d) ^
              (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card *
            (L ^ emptyEndLogExponent d Cx Cv) ^ ee) := by ring
    _ ≤ (epsilon ^ (-((d : ℝ) - 1))) ^ ee *
          ((epsilon ^ RawIncidence.upsilon d) ^ goodEmptyCount input output.word leaf *
            (c₁ * L ^ K₁) ^ ee) :=
      mul_le_mul_of_nonneg_left (mul_le_mul farLe logPowerLe
        (pow_nonneg (Real.rpow_nonneg positiveL.le _) ee)
        (pow_nonneg farNonnegative _)) badNonnegative
    _ = (c₁ * L ^ K₁) ^ ee * ((epsilon ^ (-((d : ℝ) - 1))) ^ ee *
          (epsilon ^ RawIncidence.upsilon d) ^ goodEmptyCount input output.word leaf) := by ring

/-- **`linkedEmptyPaid` from marks**: if every initially linked empty end of
the leaf target (Definition 9.4(3f)) carries an initial-gain mark, every good
empty end is paid by a mark, i.e. `goodEmptyCount ≤ #onEmpty`. -/
theorem linkedEmptyPaid_of_marked (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (marked : ∀ e, (goodnessContext input output.word leaf).IsGoodEmptyEnd e →
      InitialGainGoodness.HasGainEdge (inheritedGain output.word leaf) e) :
    goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card := by
  unfold goodEmptyCount
  calc
    ((output.word.target leaf.1).incidence.edgeFinset.filter fun edge =>
          InitialGainGoodness.Component.IsGoodEmptyEnd (inheritedGain output.word leaf)
            (goodnessContext input output.word leaf) edge).card ≤
        ((InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).image
          Subtype.val).card := by
      apply Finset.card_le_card
      intro e member
      have good := (Finset.mem_filter.mp member).2
      have pair : (output.word.target leaf.1).incidence.edgeForm e = .emptyEnd ∧
          InitialGainGoodness.HasGainEdge (inheritedGain output.word leaf) e := by
        rcases good with linked | paid
        · exact ⟨linked.1, marked e linked⟩
        · exact paid
      obtain ⟨bottom, inEnds, same⟩ := pair.2
      refine Finset.mem_image.mpr ⟨bottom, (InitialGainAllocation.mem_onEmpty _ bottom).mpr
        ⟨inEnds, ?_⟩, same⟩
      rw [same]
      exact pair.1
    _ ≤ (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card :=
      Finset.card_image_le

private theorem ofReal_terminal_le {wN We mB E fN P a : ℝ} (n : ℕ) (hwN : 0 ≤ wN)
    (hWe : 0 ≤ We) (hmB : 0 ≤ mB) (hE : 0 ≤ E) (ha : 0 ≤ a)
    (block : wN * mB ≤ a * fN) (empty : We * E ^ n ≤ a ^ n * P) :
    ENNReal.ofReal (wN * We) * ENNReal.ofReal (mB * E ^ n) ≤
      ENNReal.ofReal (a ^ (1 + n)) * ENNReal.ofReal (fN * P) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg hwN hWe), ← ENNReal.ofReal_mul (pow_nonneg ha _)]
  apply ENNReal.ofReal_le_ofReal
  have blockNonnegative : 0 ≤ wN * mB := mul_nonneg hwN hmB
  have emptyNonnegative : 0 ≤ We * E ^ n := mul_nonneg hWe (pow_nonneg hE n)
  calc
    wN * We * (mB * E ^ n) = (wN * mB) * (We * E ^ n) := by ring
    _ ≤ (a * fN) * (a ^ n * P) :=
      mul_le_mul block empty emptyNonnegative (blockNonnegative.trans block)
    _ = a ^ (1 + n) * (fN * P) := by ring

/-- **The terminal bound of `sector_constant_le_nineEightyOneB`** (its
hypothesis `terminalBound`), for a selection `select`. -/
abbrev TerminalBoundB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (c₁ K₁ : ℝ) (t : ℝ≥0∞) : Prop :=
  ENNReal.ofReal (prefixGainWeightB output leaf select (terminalIndexB output leaf select) *
      emptyGainWeightCore output leaf) * t ≤
    ENNReal.ofReal ((c₁ * |Real.log epsilon| ^ K₁) ^
      (1 + RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) *
    ENNReal.ofReal (prefixBlockFactorB output leaf select (terminalIndexB output leaf select) *
      ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset, emptyEndFactorCore output leaf e)

/-- **The terminal bound from one block inequality.** A terminal cost
`m · (ε^{-(d-1)} |log ε|^{d(Cx+Cv)+1})^#ee` satisfies `TerminalBoundB` when
the block inequality `w_N · m ≤ c₁ |log ε|^K₁ · f_N` holds at the terminal
index and every good empty end is paid by an initial-gain mark. -/
theorem terminal_bound_of_blockB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (logOne : 1 ≤ |Real.log epsilon|) (c₁ K₁ : ℝ) (one_le_c₁ : 1 ≤ c₁) (Cx Cv : ℝ)
    (exponent : emptyEndLogExponent d Cx Cv ≤ K₁)
    (linkedEmptyPaid : goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card)
    (m : ℝ) (mNonnegative : 0 ≤ m)
    (block : prefixGainWeightB output leaf select (terminalIndexB output leaf select) * m ≤
      (c₁ * |Real.log epsilon| ^ K₁) *
        prefixBlockFactorB output leaf select (terminalIndexB output leaf select)) :
    TerminalBoundB output leaf select c₁ K₁ (ENNReal.ofReal (m * emptyEndMass d epsilon Cx Cv ^
      RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) :=
  ofReal_terminal_le _ (prefixGainWeightB_nonneg output leaf select positive _)
    (emptyGainWeightCore_nonneg output leaf positive) mNonnegative
    (emptyEndMass_nonneg d positive Cx Cv)
    (mul_nonneg (zero_le_one.trans one_le_c₁)
      (Real.rpow_nonneg (zero_le_one.trans logOne) _)) block
    (terminal_empty_ledgerB output leaf positive small logOne c₁ K₁ one_le_c₁ Cx Cv exponent
      linkedEmptyPaid)

/-- **The block inequality of the box event**: a first `{4}` that is not
good, or carries an initial-gain mark (which pays `ε^υ` through the weight),
with the box mass `ε^{-(d-1)} |log ε|^K`. -/
theorem terminal_box_blockB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (four : X.IsFour)
    (paid : ¬ InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take 0) X ∨
      InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) (logOne : 1 ≤ |Real.log epsilon|)
    (c₁ K₁ : ℝ) (one_le_c₁ : 1 ≤ c₁) (Cx Cv : ℝ) (exponent : fourLogExponent d Cx Cv ≤ K₁) :
    prefixGainWeightB output leaf select (terminalIndexB output leaf select) *
        (epsilon ^ (-((d : ℝ) - 1)) * |Real.log epsilon| ^ fourLogExponent d Cx Cv) ≤
      (c₁ * |Real.log epsilon| ^ K₁) *
        prefixBlockFactorB output leaf select (terminalIndexB output leaf select) := by
  set L := |Real.log epsilon| with LDef
  have logLe : L ^ fourLogExponent d Cx Cv ≤ c₁ * L ^ K₁ :=
    (Real.rpow_le_rpow_of_exponent_le logOne exponent).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans logOne) _) one_le_c₁)
  have badNonnegative : 0 ≤ epsilon ^ (-((d : ℝ) - 1)) := Real.rpow_nonneg positive.le _
  have massLe : epsilon ^ (-((d : ℝ) - 1)) * L ^ fourLogExponent d Cx Cv ≤
      epsilon ^ (-((d : ℝ) - 1)) * (c₁ * L ^ K₁) :=
    mul_le_mul_of_nonneg_left logLe badNonnegative
  have massNonnegative : 0 ≤ epsilon ^ (-((d : ℝ) - 1)) * L ^ fourLogExponent d Cx Cv :=
    mul_nonneg badNonnegative (Real.rpow_nonneg (zero_le_one.trans logOne) _)
  rw [terminal_blockFactor_of_four output leaf select lookup four]
  rcases paid with notGood | marked
  · rw [ite_eq_right notGood, one_mul]
    have weightOne := prefixGainWeightB_le_one output leaf select positive small
      (terminalIndexB output leaf select)
    calc
      prefixGainWeightB output leaf select (terminalIndexB output leaf select) *
          (epsilon ^ (-((d : ℝ) - 1)) * L ^ fourLogExponent d Cx Cv) ≤
          1 * (epsilon ^ (-((d : ℝ) - 1)) * (c₁ * L ^ K₁)) :=
        mul_le_mul weightOne massLe massNonnegative zero_le_one
      _ = (c₁ * L ^ K₁) * epsilon ^ (-((d : ℝ) - 1)) := by ring
  · have good : InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
        (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take 0) X :=
      InitialGainGoodness.Component.good_four_of_gain _ _ four marked
    rw [ite_eq_left good]
    have weightFar := terminal_gainWeight_le_of_gain output leaf select lookup (Or.inl four) marked
      positive small
    calc
      prefixGainWeightB output leaf select (terminalIndexB output leaf select) *
          (epsilon ^ (-((d : ℝ) - 1)) * L ^ fourLogExponent d Cx Cv) ≤
          epsilon ^ RawIncidence.upsilon d * (epsilon ^ (-((d : ℝ) - 1)) * (c₁ * L ^ K₁)) :=
        mul_le_mul weightFar massLe massNonnegative (Real.rpow_nonneg positive.le _)
      _ = (c₁ * L ^ K₁) * (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1))) := by
        ring

/-- **The block inequality of the (9.16) pair event** for any first `{4}`:
its factor is at least `ε^υ ε^{-(d-1)}`. -/
theorem terminal_pair_blockB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (four : X.IsFour)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) (logOne : 1 ≤ |Real.log epsilon|)
    (c₁ K₁ : ℝ) (one_le_c₁ : 1 ≤ c₁) (Cx Cv : ℝ) (exponent : goodFourLogExponent d Cx Cv ≤ K₁) :
    prefixGainWeightB output leaf select (terminalIndexB output leaf select) *
        (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) *
          |Real.log epsilon| ^ goodFourLogExponent d Cx Cv) ≤
      (c₁ * |Real.log epsilon| ^ K₁) *
        prefixBlockFactorB output leaf select (terminalIndexB output leaf select) := by
  set L := |Real.log epsilon| with LDef
  have logLe : L ^ goodFourLogExponent d Cx Cv ≤ c₁ * L ^ K₁ :=
    (Real.rpow_le_rpow_of_exponent_le logOne exponent).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans logOne) _) one_le_c₁)
  have badNonnegative : 0 ≤ epsilon ^ (-((d : ℝ) - 1)) := Real.rpow_nonneg positive.le _
  have farNonnegative : 0 ≤ epsilon ^ RawIncidence.upsilon d := Real.rpow_nonneg positive.le _
  have factorLower : epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) ≤
      prefixBlockFactorB output leaf select (terminalIndexB output leaf select) := by
    rw [terminal_blockFactor_of_four output leaf select lookup four]
    apply mul_le_mul_of_nonneg_right _ badNonnegative
    split_ifs
    · exact le_rfl
    · exact Real.rpow_le_one positive.le small (RawIncidence.upsilon_pos d).le
  have weightOne := prefixGainWeightB_le_one output leaf select positive small
    (terminalIndexB output leaf select)
  have massNonnegative : 0 ≤ epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) *
      L ^ goodFourLogExponent d Cx Cv :=
    mul_nonneg (mul_nonneg farNonnegative badNonnegative)
      (Real.rpow_nonneg (zero_le_one.trans logOne) _)
  have productNonnegative : 0 ≤ c₁ * L ^ K₁ :=
    mul_nonneg (zero_le_one.trans one_le_c₁) (Real.rpow_nonneg (zero_le_one.trans logOne) _)
  calc
    prefixGainWeightB output leaf select (terminalIndexB output leaf select) *
        (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) *
          L ^ goodFourLogExponent d Cx Cv) ≤
        1 * (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1)) * (c₁ * L ^ K₁)) :=
      mul_le_mul weightOne (mul_le_mul_of_nonneg_left logLe (mul_nonneg farNonnegative
        badNonnegative)) massNonnegative zero_le_one
    _ = (c₁ * L ^ K₁) * (epsilon ^ RawIncidence.upsilon d * epsilon ^ (-((d : ℝ) - 1))) := by
      ring
    _ ≤ (c₁ * L ^ K₁) * prefixBlockFactorB output leaf select (terminalIndexB output leaf select) :=
      mul_le_mul_of_nonneg_left factorLower productNonnegative

/-- **The block inequality of the (9.49) event** for a first `{44}`, whose
factor is `ε^υ`. -/
theorem terminal_fortyFour_blockB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    {X : (output.word.target leaf.1).incidence.CutComponent}
    (lookup : (outputMolecule output.word leaf)[0]? = some X) (ff : X.IsFortyFour)
    (positive : 0 < epsilon) (small : epsilon ≤ 1) (logOne : 1 ≤ |Real.log epsilon|)
    (c₁ K₁ : ℝ) (one_le_c₁ : 1 ≤ c₁) (Cx Cv : ℝ)
    (exponent : goodFortyFourLogExponent d Cx Cv ≤ K₁) :
    prefixGainWeightB output leaf select (terminalIndexB output leaf select) *
        (epsilon ^ RawIncidence.upsilon d * |Real.log epsilon| ^ goodFortyFourLogExponent d Cx Cv) ≤
      (c₁ * |Real.log epsilon| ^ K₁) *
        prefixBlockFactorB output leaf select (terminalIndexB output leaf select) := by
  set L := |Real.log epsilon| with LDef
  have logLe : L ^ goodFortyFourLogExponent d Cx Cv ≤ c₁ * L ^ K₁ :=
    (Real.rpow_le_rpow_of_exponent_le logOne exponent).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans logOne) _) one_le_c₁)
  have farNonnegative : 0 ≤ epsilon ^ RawIncidence.upsilon d := Real.rpow_nonneg positive.le _
  have weightOne := prefixGainWeightB_le_one output leaf select positive small
    (terminalIndexB output leaf select)
  have massNonnegative : 0 ≤ epsilon ^ RawIncidence.upsilon d *
      L ^ goodFortyFourLogExponent d Cx Cv :=
    mul_nonneg farNonnegative (Real.rpow_nonneg (zero_le_one.trans logOne) _)
  rw [terminal_blockFactor_of_fortyFour output leaf select lookup ff]
  calc
    prefixGainWeightB output leaf select (terminalIndexB output leaf select) *
        (epsilon ^ RawIncidence.upsilon d * L ^ goodFortyFourLogExponent d Cx Cv) ≤
        1 * (epsilon ^ RawIncidence.upsilon d * (c₁ * L ^ K₁)) :=
      mul_le_mul weightOne (mul_le_mul_of_nonneg_left logLe farNonnegative) massNonnegative
        zero_le_one
    _ = (c₁ * L ^ K₁) * epsilon ^ RawIncidence.upsilon d := by ring

/-- **An empty plan**: the terminal index carries the factor `1` and the
weight `1`. -/
theorem terminal_noAtom_ledger (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (empty : outputMolecule output.word leaf = []) :
    prefixBlockFactorB output leaf select (terminalIndexB output leaf select) = 1 ∧
      prefixGainWeightB output leaf select (terminalIndexB output leaf select) = 1 := by
  have planNil : refinePlanB select (outputMolecule output.word leaf) = [] := by
    rw [empty]
    rfl
  unfold prefixBlockFactorB prefixGainWeightB terminalIndexB
  rw [planNil]
  exact ⟨rfl, rfl⟩

/-- **An empty plan leaves a terminal remainder without atoms**: the
terminal index is `0`, the remainder is the leaf target, and the once-gain
ledger (`GainPaidOnce`) covers its atoms by the (empty) run output. -/
theorem terminal_noAtom_atomCount (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (empty : outputMolecule output.word leaf = []) :
    (terminalRemainderB output leaf select noTwo).data.incidence.atomCount = 0 := by
  have planNil : refinePlanB select (outputMolecule output.word leaf) = [] := by
    rw [empty]
    rfl
  have indexZero : terminalIndexB output leaf select = 0 := by
    unfold terminalIndexB
    rw [planNil]
    rfl
  have cover := (output.paidOnce leaf).2.1
  rw [empty, List.foldl_nil] at cover
  haveI : IsEmpty (output.word.target leaf.1).incidence.Atom :=
    ⟨fun atom => Finset.notMem_empty atom (by rw [cover]; exact Finset.mem_univ atom)⟩
  have targetZero : (output.word.target leaf.1).incidence.atomCount = 0 := by
    simpa only [Identity.card] using
      (Fintype.card_eq_zero (α := (output.word.target leaf.1).incidence.Atom))
  unfold terminalRemainderB
  rw [indexZero]
  exact targetZero

/-- **The terminal certificate of a leaf**: the first run component and the
shape data of the terminal piece that the terminal event mass reads, one
constructor per event. -/
inductive TerminalBlockCertificateB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) : Prop
  /-- A first `{4}` read by the box event: not good, or good through an
  initial-gain mark at its atom; `R_N` has one atom. -/
  | box (X : (output.word.target leaf.1).incidence.CutComponent)
      (lookup : (outputMolecule output.word leaf)[0]? = some X) (four : X.IsFour)
      (paid : ¬ InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf) ((outputMolecule output.word leaf).take 0) X ∨
        InitialGainGoodness.HasGainAt (inheritedGain output.word leaf) X.atoms)
      (one : (terminalRemainderB output leaf select noTwo).data.incidence.atomCount = 1)
  /-- A first `{4}` read by the (9.16) pair event of two legal slots of the
  terminal piece, with a position or velocity pair condition at their target
  edges. -/
  | pair (X : (output.word.target leaf.1).incidence.CutComponent)
      (lookup : (outputMolecule output.word leaf)[0]? = some X) (four : X.IsFour)
      (shape : FourShapeB (terminalPieceB output leaf select noTwo))
      (i j : Fin 4) (hij : i ≠ j)
      (hlegal : (terminalPieceB output leaf select noTwo).incidence.atomKind
          (shape.schedule.atomAt (Fin.cast shape.one.symm (0 : Fin 1))) = .O →
        ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3})
      (pairNear : (goodnessContext input output.word leaf).PositionsNear
          (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
            (terminal_unaffectedB output leaf select noTwo) (shape.slot i))
          (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
            (terminal_unaffectedB output leaf select noTwo) (shape.slot j)) ∨
        (goodnessContext input output.word leaf).VelocitiesNear
          (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
            (terminal_unaffectedB output leaf select noTwo) (shape.slot i))
          (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
            (terminal_unaffectedB output leaf select noTwo) (shape.slot j)))
  /-- An empty run output (a leaf without atoms): the terminal remainder
  carries only the empty ends. -/
  | noAtom (empty : outputMolecule output.word leaf = [])
  /-- A first `{44}` read by the (9.49) event of the two free ports of the
  terminal piece. -/
  | fortyFour (X : (output.word.target leaf.1).incidence.CutComponent)
      (lookup : (outputMolecule output.word leaf)[0]? = some X) (ff : X.IsFortyFour)
      (shape : FortyFourShapeB (terminalPieceB output leaf select noTwo))
      (positionsNear : (goodnessContext input output.word leaf).PositionsNear
        (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
          (terminal_unaffectedB output leaf select noTwo)
          ((terminalPieceB output leaf select noTwo).incidence.portEdge shape.first))
        (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
          (terminal_unaffectedB output leaf select noTwo)
          ((terminalPieceB output leaf select noTwo).incidence.portEdge shape.last)))
      (velocitiesNear : (goodnessContext input output.word leaf).VelocitiesNearWeak
        (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
          (terminal_unaffectedB output leaf select noTwo)
          ((terminalPieceB output leaf select noTwo).incidence.portEdge shape.first))
        (prefixPieceTargetEdgeB output leaf select noTwo (terminalIndexB output leaf select) ∅
          (terminal_unaffectedB output leaf select noTwo)
          ((terminalPieceB output leaf select noTwo).incidence.portEdge shape.last)))

end Ledger

/-! ## The dispatch -/

/-- The threshold of the terminal events, fixed by `d` and `tau`. -/
def terminalThreshold (d : ℕ) (tau : PositiveLayerWidth) : ℝ :=
  max (goodFourThreshold d tau) (max (goodFortyFourThreshold d tau) (emptyThreshold d))

/-- The logarithmic exponent of the terminal events. -/
def terminalLogExponent (d : ℕ) (Cx Cv : ℝ) : ℝ :=
  max (max (fourLogExponent d Cx Cv) (goodFourLogExponent d Cx Cv))
    (max (goodFortyFourLogExponent d Cx Cv) (emptyEndLogExponent d Cx Cv))

section Dispatch

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The terminal of the fold, with its (9.78) bound.** For a leaf with a
terminal certificate (a first `{4}` read by the box or the (9.16) pair
event, a first `{44}` read by the (9.49) event, or an empty run output),
below the terminal threshold, there is one cost `t`, the same at every
lattice label, choice, orientation, schedule and angle, such that the
terminal transfers with cost `t`, and `t` satisfies the terminal bound of
`sector_constant_le_nineEightyOneB` for every `c₁ ≥ 1` and every
`K₁ ≥ max 0 terminalLogExponent`, provided every good empty end is paid by
an initial-gain mark (`linkedEmptyPaid`). -/
theorem exists_terminal_transfer_and_boundB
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
        PrefixTerminalTransferB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq gamma q ell before highest alpha Cv t) ∧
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
        terminal_box_transferB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before highest T
            horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound
              (smallOf ((fourThreshold_le_goodFourThreshold d input.tau).trans pairThresholdLe))
                one, fun c₁ K₁ one_le_c₁ _ exponent => ?_⟩
      exact terminal_bound_of_blockB output leaf select positive epsilonOne logOne c₁ K₁ one_le_c₁
        Cx Cv (emptyExponent K₁ exponent) linkedEmptyPaid _
        (mul_nonneg badNonnegative (logNonnegative _))
        (terminal_box_blockB output leaf select lookup four paid positive epsilonOne logOne c₁ K₁
          one_le_c₁ Cx Cv (((le_max_left _ _).trans (le_max_left _ _)).trans exponent))
  | pair X lookup four shape i j hij hlegal pairNear =>
      refine ⟨_, fun alpha choices orientations schedule theta =>
        terminal_good_four_pair_transferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
            before highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound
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
        terminal_noAtom_transferB p hd two f0 finite output leaf select noTwo choices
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
        terminal_good_fortyFour_transferB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
            before highest T horizon Bq BqNonnegative solutionBound alpha Cv Cx radiusBound
              (smallOf fortyFourThresholdLe) shape positionsNear velocitiesNear,
        fun c₁ K₁ one_le_c₁ _ exponent => ?_⟩
      exact terminal_bound_of_blockB output leaf select positive epsilonOne logOne c₁ K₁ one_le_c₁
        Cx Cv (emptyExponent K₁ exponent) linkedEmptyPaid _
        (mul_nonneg farNonnegative (logNonnegative _))
        (terminal_fortyFour_blockB output leaf select lookup ff positive epsilonOne logOne c₁ K₁
          one_le_c₁ Cx Cv (((le_max_left _ _).trans (le_max_right _ _)).trans exponent))

/-- **The terminal costs of all leaves of an output**, in the literal form
of the two terminal hypotheses of `exists_actual_word_981_capped_per_leafB`
(Definition 9.4 selection `normalThreeSelectCore`): one cost per leaf, the
terminal transfer at every label, choice, orientation, schedule and angle,
and the terminal bound for every `c₁ ≥ 1` and `K₁ ≥ max 0 terminalLogExponent`.
The premises per leaf are a terminal certificate and `linkedEmptyPaid`. -/
theorem exists_terminal_costs_per_leafB
    (output : PerLeafCore constants input)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gammaFold : ℝ) (gammaFoldNonnegative : 0 ≤ gammaFold)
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
    (linkedEmptyPaid : ∀ leaf : Leaf output.word, goodEmptyCount input output.word leaf ≤
      (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)).card)
    (certificate : ∀ leaf : Leaf output.word,
      TerminalBlockCertificateB output leaf (normalThreeSelectCore output leaf) noTwo) :
    ∃ t : Leaf output.word → ℝ≥0∞,
      (∀ (leaf : Leaf output.word)
        (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf
          (normalThreeSelectCore output leaf) noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf
          (normalThreeSelectCore output leaf) noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf
          (normalThreeSelectCore output leaf) noTwo).2 d),
        Section92ActualTerminalTransferB.PrefixTerminalTransferB p hd two f0 finite
          output leaf (normalThreeSelectCore output leaf) noTwo choices orientations schedule
          theta beta Bq gammaFold q ell before highest alpha Cv (t leaf)) ∧
      ∀ c₁ K₁ : ℝ, 1 ≤ c₁ → 0 ≤ K₁ → terminalLogExponent d Cx Cv ≤ K₁ →
        ∀ leaf : Leaf output.word,
          ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf)
              ((refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1) *
              emptyGainWeightCore output leaf) * t leaf ≤
            ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁) ^
              (1 + RawIncidence.GoodnessContext.emptyEndCount
                (output.word.target leaf.1).incidence)) *
            ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf)
                ((refinePlanB (normalThreeSelectCore output leaf)
                  (outputMolecule output.word leaf)).length - 1) *
              ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
                emptyEndFactorCore output leaf e) := by
  choose t transfer bound using fun leaf : Leaf output.word =>
    exists_terminal_transfer_and_boundB p hd two f0 finite output leaf
      (normalThreeSelectCore output leaf) noTwo tau_same beta betaPositive gammaFold
      gammaFoldNonnegative q ell before highest T horizon Bq BqNonnegative solutionBound Cv Cx
      radiusBound small (linkedEmptyPaid leaf) (certificate leaf)
  exact ⟨t, transfer, fun c₁ K₁ one_le_c₁ K₁Nonnegative exponent leaf =>
    bound leaf c₁ K₁ one_le_c₁ K₁Nonnegative exponent⟩

end Dispatch

end

end Boltzmann.Estimates.Section92ActualTerminalEventTransferB
