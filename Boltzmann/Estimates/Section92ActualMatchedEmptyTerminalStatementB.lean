module

public import Boltzmann.Estimates.Section92ActualLinkLedgerTransfersB
public import Boltzmann.Estimates.Section92ActualEmptyEndCutEquivarianceB
public import Boltzmann.Estimates.Section92ActualOBornEmptyEnds

/-!
# The terminal integration of the matched empty ends at witness choices: statement

Locked arXiv:2408.07818v3: Proposition 9.2(3) (p. 77), the fold (9.74)–(9.80)
with the local bounds (9.78)–(9.79) (printed pp. 88–89), Definition 9.4(2b)
(p. 83) and the initial-link factor (3.9) (p. 33).

`MatchedEmptyTerminalB` (`Section92ActualLinkLedgerTransfersB`) asks the
terminal integration of the matched empty ends for EVERY weight `H ≤ 1`; that
is too strong (a weight localizing an empty end near its link partner shrinks
the inventory constant, not the integral). The deficit ledger input at witness
choices (`Section92ActualLinkWitnessDeficitB.LedgerDeficitWitnessTransfersInputW`)
uses it only at the actual fold weight at the terminal index, the ledger
weight `(ledgerAssignmentB …).weight N` (the factors of the node links, none of
which has an atom-free empty end), and only at choices satisfying the literal
incoming-pair readback `IncomingWitnessB`. This module states that weakening,
and the per-leaf hypotheses under which it is to be proved.

## Statements

* `MatchedEmptyTerminalAtB`: the body of `MatchedEmptyTerminalB` at one lattice
  label, choice, orientation, schedule, angle and weight `H`
  (`matchedEmptyTerminalB_iff_at`).
* `MatchedEmptyTerminalBW`: `MatchedEmptyTerminalAtB` at incoming-witness
  choices with `H` the ledger weight at the terminal index.
* `CellEmptyInvariantB`: the leaf cell is invariant under the substitution of
  every empty-end coordinate of the source (`substSetB`).
* `graftB`, `symmSourceB`, `cellEmptyInvariantB_of_symmSource`: the cell
  invariance in the form supplied by the cell symmetrization (the source
  empty-end coordinates grafted from a donor) implies `CellEmptyInvariantB`.
* `MatchedEmptyTerminalWTargetB`: the theorem to be proved: at a leaf whose
  trace splices no empty end (`ODeletionPrefix.SplicesNoEmptyEnd`) and whose
  cell is empty-end invariant, below the terminal threshold, at the Definition
  9.4 selection, `MatchedEmptyTerminalBW` holds for every `γ ≥ 0` and `Cx ≥ 0`
  with the radius bound.

## Nonclaims

`MatchedEmptyTerminalWTargetB` is not proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalStatementB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open RawIncidence RawIncidence.CutComponent
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB IncomingWitnessB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualEventFoldB Section92ActualEventTransfersB
open Section92ActualOriginalPrefixTransitionReadbackB Section92ActualCanonicalNodeStepsB
open Section92ActualPrefixBlockReaderB Section92ActualEventDispatchB
open Section92ActualTerminalTransferB Section92ActualTerminalEmptyEndMassB
open Section92ActualTerminalEventTransferB Section92ActualTerminalFourCertificateB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB
open Section92ActualLinkWeightedTerminalB Section92ActualLinkAssignmentB
open Section92ActualLinkDispatchB Section92ActualLinkTerminalLinksB
open Section92ActualLinkUniformInputsB Section92ActualLinkTerminalReadingB
open Section92ActualLinkTerminalFourB Section92ActualLinkReadOnceB Section92ActualLinkInputsB
open Section92ActualLinkEmptyLedgerB Section92ActualLinkEmptyMatchingB
open Section92ActualLinkActualLedgerB Section92ActualLinkDeficitInputB
open Section92ActualLinkLedgerTransfersB Section92ActualEmptyEndCutEquivarianceB
open Boltzmann.HardSphere.Section5ActualAE.Topological.Section5ActualMeasurableLayerApproximation
open scoped ENNReal BigOperators

noncomputable section

/-! ## The terminal integration at one choice and one weight -/

section Statement

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The terminal integration of the matched empty ends at one choice and one
weight** (the body of `MatchedEmptyTerminalB`): for every measurable weight `ψ`
of the terminal piece of normalized mass at most `m` and every constant `C` of
the Gaussian inventory of `G · H` at the terminal index, the terminal integral
of `ψ` (read on the terminal piece) times the lift of `G · H` times the factors
of the matched links is at most `m · emptyEndMass ^ #ee · (2 ε^υ) ^ #matched · C`. -/
def MatchedEmptyTerminalAtB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (Cv Cx : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) : Prop :=
  ∀ (ψ : Definition73AllEdgeRealAssociatedVariables d
      (terminalPieceB output leaf select noTwo).incidence → ℝ≥0∞),
    Measurable ψ → ∀ m : ℝ, 0 ≤ m →
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (terminalPieceB output leaf select noTwo).incidence p.epsilon) *
      ∫⁻ piece, ψ piece ∂actualSource (terminalPieceB output leaf select noTwo)
        (generalCutOutputData_wellFormed (terminalRemainderB output leaf select noTwo).data
          (terminalRemainderB output leaf select noTwo).wf ∅ false) d p.epsilon ≤
      ENNReal.ofReal m →
    ∀ C : ℝ≥0∞, GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output
        leaf select noTwo choices orientations schedule theta beta q ell before highest
        (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1 gamma
        (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
          select noTwo choices orientations schedule theta beta Bq alpha Cv original *
            H original) C →
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (terminalRemainderB output leaf select noTwo).data.incidence p.epsilon) *
        ∫⁻ state, ψ (ThirtyThreeB.leafReader (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf ∅ d state) *
          (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
            orientations schedule theta beta q ell before highest
            (terminalIndexB output leaf select) (terminalIndexB_guard output leaf select)).1.lift
            (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
              leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
                (H original * ∏ l ∈ matchedLinksB output leaf, linkFactorB output leaf l original))
            1 state
          ∂actualSource (terminalRemainderB output leaf select noTwo).data
            (terminalRemainderB output leaf select noTwo).wf d p.epsilon ≤
        ENNReal.ofReal (m * emptyEndMass d p.epsilon Cx Cv ^
            RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence *
          (2 * RawIncidence.farThreshold d p.epsilon) ^ (matchedLinksB output leaf).card) * C

/-- `MatchedEmptyTerminalB` is `MatchedEmptyTerminalAtB` at every choice and
every weight `H ≤ 1`. -/
theorem matchedEmptyTerminalB_iff_at (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (Cv Cx : ℝ) :
    MatchedEmptyTerminalB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell before
        highest Cv Cx ↔
      ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
        (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
          ℝ≥0∞), (∀ original, H original ≤ 1) →
        MatchedEmptyTerminalAtB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell
          before highest Cv Cx alpha choices orientations schedule theta H :=
  Iff.rfl

/-- **The terminal integration of the matched empty ends at witness choices**
(the W terminal input): `MatchedEmptyTerminalAtB` at every lattice label, at
choices and orientations satisfying `IncomingWitnessB`, at every schedule and
angle, with `H` the ledger weight at the terminal index (the weight of the
fold of `LedgerDeficitWitnessTransfersInputW` with the ledger assignment). -/
def MatchedEmptyTerminalBW (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (Cv Cx : ℝ) : Prop :=
  ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
    IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
    ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      MatchedEmptyTerminalAtB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell
        before highest Cv Cx alpha choices orientations schedule theta
        ((ledgerAssignmentB output leaf select).weight
          ((refinePlanB select (outputMolecule output.word leaf)).length - 1))

/-- `MatchedEmptyTerminalB` implies its witness variant. -/
theorem matchedEmptyTerminalBW_of_matchedEmptyTerminalB (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (Cv Cx : ℝ)
    (positive : 0 < p.epsilon) (small : p.epsilon ≤ 1)
    (matched : MatchedEmptyTerminalB p hd two f0 finite output leaf select noTwo beta Bq gamma q ell
      before highest Cv Cx) :
    MatchedEmptyTerminalBW p hd two f0 finite output leaf select noTwo beta Bq gamma q ell before
      highest Cv Cx :=
  fun alpha choices orientations _ schedule theta =>
    matched alpha choices orientations schedule theta _
      (fun original => (ledgerAssignmentB output leaf select).weight_le_one positive small _
        original)

end Statement

/-! ## The empty-end invariance of the leaf cells -/

section Cells

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The leaf cell is empty-end invariant**: substituting every empty-end
coordinate of the source does not change membership in the (all-edge) leaf
cell. -/
def CellEmptyInvariantB (output : PerLeafCore constants input) (leaf : Leaf output.word) :
    Prop :=
  ∀ (ζ : source.molecule.data.incidence.Edge → PhasePoint d)
    (original : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence),
    substSetB source.molecule.data.incidence
        (fun e => source.molecule.data.incidence.edgeForm e = .emptyEnd) original ζ ∈
        allEdgeCellCore output leaf ↔
      original ∈ allEdgeCellCore output leaf

/-- Graft the coordinates of the edges of `P` from `donor` (the shape of the
cell symmetrization's graft). -/
def graftB (M : RawIncidence) (P : Set M.Edge)
    (donor z : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (fun e => if e ∈ P then donor.1 e else z.1 e, z.2)

/-- The source state with its empty-end coordinates grafted from `donor`, in
the coordinates of the real associated variables. -/
def symmSourceB (hfull : source.molecule.data.IsFull)
    (donor : Definition73RealAssociatedVariables d source.molecule.data.incidence) :
    Definition73RealAssociatedVariables d source.molecule.data.incidence →
      Definition73RealAssociatedVariables d source.molecule.data.incidence := fun s =>
  (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull).symm
    (graftB source.molecule.data.incidence
      {e | source.molecule.data.incidence.edgeForm e = .emptyEnd}
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull donor)
      (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull s))

/-- **The grafted form of the cell invariance gives `CellEmptyInvariantB`.** -/
theorem cellEmptyInvariantB_of_symmSource (output : PerLeafCore constants input)
    (leaf : Leaf output.word)
    (symm : ∀ w s, symmSourceB input.full w s ∈ originalCell input output.word leaf ↔
      s ∈ originalCell input output.word leaf) :
    CellEmptyInvariantB output leaf := by
  intro ζ original
  let Φ := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) input.full
  have graft : substSetB source.molecule.data.incidence
      (fun e => source.molecule.data.incidence.edgeForm e = .emptyEnd) original ζ =
      graftB source.molecule.data.incidence
        {e | source.molecule.data.incidence.edgeForm e = .emptyEnd}
        (Φ (Φ.symm (ζ, original.2))) (Φ (Φ.symm original)) := by
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply]
    refine Prod.ext (funext fun e => ?_) rfl
    by_cases empty : source.molecule.data.incidence.edgeForm e = .emptyEnd
    · simp only [graftB, Set.mem_ofPred_eq, empty, ite_true]
    · simp only [graftB, Set.mem_ofPred_eq, empty, ite_false]
  have read := symm (Φ.symm (ζ, original.2)) (Φ.symm original)
  change Φ.symm (substSetB source.molecule.data.incidence
      (fun e => source.molecule.data.incidence.edgeForm e = .emptyEnd) original ζ) ∈
      originalCell input output.word leaf ↔ Φ.symm original ∈ originalCell input output.word leaf
  rw [graft]
  exact read

end Cells

/-! ## The terminal theorem to be proved -/

section Target

/-- **The terminal theorem at witness choices, to be proved.** For every
actual source on the relaxed-link chart with the physical width and density,
every output core and leaf whose trace splices no empty end (no O-born empty
end) and whose cell is empty-end invariant, at the Definition 9.4 selection,
for the solution data, every `γ ≥ 0`, `Cv ≥ 1` and `Cx ≥ 0` with the radius
bound, below the terminal threshold: `MatchedEmptyTerminalBW`. -/
def MatchedEmptyTerminalWTargetB (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∀ (p : Proposition325Parameters), p.scaleDimension = d →
    (p.tau.1 : ℝ) ≤ 1 → (p.Gamma : ℝ) + 2 ≤ |Real.log p.epsilon| →
  ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
    (source : InitialGainMolecule) (constants : Constants)
    (input : QualifiedSourceInput source .regular d p.epsilon),
    input.tau = p.tau → input.fA = actualMeasurableLayerApproximation p hd two f0 finite →
  ∀ (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
    (output.word.trace leaf.1).SplicesNoEmptyEnd → CellEmptyInvariantB output leaf →
  ∀ (beta : ℝ), 0 < beta → ∀ (Bq : ℝ), 0 ≤ Bq →
  ∀ (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (T : ℝ),
    (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
    (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
  ∀ (gamma : ℝ), 0 ≤ gamma → ∀ (Cv : ℝ), 1 ≤ Cv → ∀ (Cx : ℝ), 0 ≤ Cx →
    (∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) →
    p.epsilon ≤ Real.exp (-(terminalThreshold d input.tau)) →
    MatchedEmptyTerminalBW p hd two f0 finite output leaf (normalThreeSelectCore output leaf) noTwo
      beta Bq gamma q ell before highest Cv Cx

end Target

end

end Boltzmann.Estimates.Section92ActualMatchedEmptyTerminalStatementB
