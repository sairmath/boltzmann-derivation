module

public import Boltzmann.Estimates.Section92ActualLinkWitnessDeficitB
public import Boltzmann.Estimates.Section92ActualNinePointTwoDeficitAssembly
public import Boltzmann.Estimates.Section92Eq954InputsB

/-!
# The deficit chain of Section 9.2 at incoming-witness choices

Locked arXiv:2408.07818v3: the payment (9.67)–(9.71), the outer integral and the
fold (9.72)–(9.80), the per-leaf (9.81) and the paragraph after it (printed
pp. 88–90), the (9.54) counts (pp. 85–86), Definition 9.4(3f) (p. 84), the
initial-link factor (3.9) (p. 33) and Definition 7.1 (p. 62).

At a selected O node of the extended fold, `choices.1` is an arbitrary old free
edge, the anchor of the deleted atom. The (9.75) assembly applies the per-leaf
sector bound only at the geometry of `wordReorderGraphB`, whose choices satisfy
the literal incoming-pair readback `IncomingWitnessB`: in
`Section92ActualLinkWeighted975AssemblyB.exists_actual_word_975_capped_assembly_of_weighted_sectorB`
the sector bound of a leaf is passed to the weighted outer integral, which is
applied only at `geometry leaf`, `orientations leaf`, `incoming leaf` of
`wordReorderGraphB`; inside the outer integral the sector bound is applied only at
the choices and orientations of its conclusion, which carry `IncomingWitnessB`.
So every per-leaf sector and transfer hypothesis of the chain may be required at
witness choices only. This module copies the chain with that weakening (names
suffixed `W`; the private helpers of the originals are copied verbatim).

## What is proved

* `actual_word_end_radius_outer_of_weighted_sector_boundW`,
  `exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorW`: the
  weighted outer integral (`Section92ActualLinkWeightedOuterB`) from a sector
  bound at witness choices.
* `exists_actual_word_975_capped_assembly_of_weighted_sectorW`: the (9.75) capped
  assembly (`Section92ActualLinkWeighted975AssemblyB`) from per-leaf sector bounds
  at witness choices.
* `actual_word_sector_le_weighted_terminal_costW`,
  `wordPairing_multiLink_weighted_le_terminal_costW`: the weighted terminal sector
  and the sector bound of a multi-link assignment, at witness choices, from node
  and terminal transfers at witness choices.
* `exists_actual_word_981_capped_per_leaf_of_sectorW`,
  `exists_actual_word_981_capped_per_leaf_ledgerW`,
  `exists_actual_word_981_capped_per_leaf_ledger_canonicalW`: the per-leaf (9.81)
  bounds (`Section92ActualLinkEmptyLedgerB`, `Section92ActualLinkDeficitInputB`)
  with their sector, node and terminal transfer hypotheses at witness choices.
* `ledgerDeficitWitnessTransfersInputW_of_ledgerDeficit`: the deficit ledger input
  implies its witness variant `LedgerDeficitWitnessTransfersInputW`.
* `cappedLeafSumDeficitInput_of_ledgerDeficitWitnessTransfersW`: the witness
  variant supplies `CappedLeafSumDeficitInput` (the head is choice-free and
  unchanged).
* `ninePointTwoPerLeafInputsBoundedDeficit_of_ledgerDeficitWitnessTransfersW`,
  `theoremOneClassicalExplicitRateStatement_of_ledgerDeficitWitnessTransfersW`:
  the named inputs with deficits and Theorem 1 from the witness variant and the two
  other named producers, the (9.54) counts being proved (`Section92Eq954InputsB`).

## Nonclaims

No node or terminal transfer is produced, at witness choices or otherwise, and
neither of the two other named producers of Theorem 1 is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkWitnessDeficit2B

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open scoped ENNReal BigOperators

noncomputable section

/-! ## The outer integral at incoming-witness choices -/

section OuterW

open BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB ChoicesB OrientationsB AnglesB
  IncomingWitnessB selectedAngleMeasureB)
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNormalThreeAngularChart
open Section92ActualWordBuildPrefixB Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalPrefixJointB2 Section92ActualCanonicalCThreeNativeEventB
open Section92ActualSelectedAtomsB Section92ActualWordPairingB Section92ActualWordReadbackB
open MixedFixedRootCompositionReorderWordB
open Section92ActualCoveredWordOuterIntegralB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedPaymentB

/-! ## The reference constants and the full-speed producer -/

-- copy of the private referenceConstant in Section92ActualCoveredWordSpeedGaussianB
private def referenceConstant (Gamma : ℕ) : ℝ :=
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * (Gamma : ℝ))
  Real.exp (64 * A ^ 3) * c

-- copy of the private referenceLogExponent in Section92ActualCoveredWordSpeedGaussianB
private def referenceLogExponent (d layers : ℕ) (Cv : ℝ) : ℝ :=
  let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
  max (max 0 Cv + 2) (K + 1)

-- copy of the private referenceEpsilon in Section92ActualCoveredWordSpeedGaussianB
private def referenceEpsilon (layers Gamma : ℕ) (Delta : PositiveLayerWidth) : ℝ :=
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * (Gamma : ℝ))
  Real.exp (-max ((Gamma : ℝ) + 2)
    (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
      (Delta.1 : ℝ)⁻¹)))

section Producer

variable {d : ℕ} (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family}
  {input : QualifiedSourceInput source family d p.epsilon}

-- copy of the private genuine_full_speed_and_clocks in Section92ActualCoveredWordSpeedGaussianB
private theorem genuine_full_speed_and_clocks
    (dimension : 2 ≤ d) (dimensionEq : p.scaleDimension = d) (Delta : PositiveLayerWidth)
    (Cv gamma : ℝ)
    (small : p.epsilon ≤ referenceEpsilon p.L p.Gamma Delta)
    (gammaLower : |Real.log p.epsilon|⁻¹ ≤ gamma) (gammaUpper : gamma ≤ 1)
    (capLayer : PositiveCumulantLayerIndex p.L)
    (member : source.ExactIsFRepresentative (p.fParameters capLayer) ∨
      source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence,
        (∀ atom, raw ∈
          (input.presentations atom).definition73RegularContactStateSet p.epsilon) →
        (∀ edge, ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) →
        (∏ atom : source.molecule.data.incidence.Atom,
          atomOriginalSpeedB input.presentations raw atom) ≤
          B * Real.exp (gamma * ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
            ‖(raw.1 edge).2‖ ^ 2)) ∧
      ∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
        ∀ omitted : Finset source.molecule.data.incidence.Atom,
          ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
            source.molecule.data.layers tau omitted) ≤
            ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * referenceConstant p.Gamma * (Delta.1 : ℝ)) ^
              source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                (referenceLogExponent d p.L Cv *
                  ((source.definition71Rho : ℝ) + (omitted.card : ℝ)))) := by
  have factory := Section92ErrorProposition98.naturalFamily_fixedWidth_common_prefactor
    d p.L p.Gamma dimension Delta Cv
  dsimp only at factory
  obtain ⟨_constantOne, _exponentNonnegative, _epsilonPositive, prefactors⟩ := factory
  obtain ⟨B, bOne, velocities, referenceClocks⟩ := prefactors p dimensionEq rfl rfl
    small capLayer source member input.presentations gamma gammaLower gammaUpper
  refine ⟨B, bOne, ?_, ?_⟩
  · intro raw regular cutoff
    apply velocities (fun edge => (raw.1 edge).2) cutoff
    · intro atom
      exact ActualRegularLocalEnergy.local_energy_eq_of_regularContact
        (input.presentations atom) p.epsilon raw (regular atom)
    · intro atom kind slot
      have copies : (input.presentations atom).outgoingPhasePair raw.1 =
          (input.presentations atom).incomingPhasePair raw.1 := by
        simpa only [kind, definition73SerialOutput] using (regular atom).2.2
      fin_cases slot
      · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.1.2) copies).symm
      · exact (congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2.2) copies).symm
  · intro tau widthBound omitted
    exact (mul_le_mul' le_rfl
      (Section92OriginalPlusDeltaPayment.original_projected_clock_volume_le_reference
        source.molecule.data.layers tau Delta widthBound omitted)).trans (referenceClocks omitted)

end Producer

/-! ## The weighted end-radius test -/

section Outer

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

-- copy of the private originalEndRadiusSector in Section92ActualCoveredWordOuterIntegralB
private def originalEndRadiusSector
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge}

-- copy of the private measurableSet_originalEndRadiusSector in
-- Section92ActualCoveredWordOuterIntegralB
private theorem measurableSet_originalEndRadiusSector
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    MeasurableSet (originalEndRadiusSector (d := d) X) := by
  unfold originalEndRadiusSector
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  apply measurableSet_le _ measurable_const
  fun_prop

-- copy of the private radiusSectorTestB in Section92ActualCoveredWordOuterIntegralB
private def radiusSectorTestB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    ℝ≥0∞ :=
  if obs.2 ∈ originalEndRadiusSector X then
    Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
      p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha Cv obs
  else 0

-- copy of the private weightedRadiusTestB in Section92ActualLinkWeightedOuterB
/-- The end-radius masked link-weighted test. -/
private def weightedRadiusTestB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (weight : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    ℝ≥0∞ :=
  if obs.2 ∈ originalEndRadiusSector X then
    weight obs.2 * Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
      p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha Cv obs
  else 0

-- copy of the private measurable_weightedRadiusTestB in Section92ActualLinkWeightedOuterB
private theorem measurable_weightedRadiusTestB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (weight : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (measurableWeight : Measurable weight)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (weightedRadiusTestB p hd two f0 finite output leaf select noTwo choices
      orientations theta beta Bq alpha Cv weight X) := by
  have tests := Section92ActualCoveredWordSpeedGaussianB.measurable_sector_testsB
    p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha Cv
      q ell before highest
  exact ((measurableWeight.comp measurable_snd).mul tests.2).ite
    ((measurableSet_originalEndRadiusSector X).preimage measurable_snd) measurable_const

-- copy of the private measurable_weightedRadiusTest_jointB in Section92ActualLinkWeightedOuterB
private theorem measurable_weightedRadiusTest_jointB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (weight : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (measurableWeight : Measurable weight)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      weightedRadiusTestB p hd two f0 finite output leaf select noTwo choices orientations
        point.1 beta Bq alpha Cv weight X point.2) := by
  have base := Section92ActualCoveredWordSpeedGaussianB.measurable_sector_speed_gaussian_jointB
    p hd two f0 finite output leaf select noTwo choices orientations beta Bq alpha Cv
      q ell before highest
  exact ((measurableWeight.comp measurable_snd.snd).mul base).ite
    ((measurableSet_originalEndRadiusSector X).preimage measurable_snd.snd) measurable_const

-- copy of the private weighted_radius_pairing_leB in Section92ActualLinkWeightedOuterB
/-- The weighted radius pairing is at most the unweighted radius pairing (the
weight is at most one) and at most the weighted unmasked pairing. -/
private theorem weighted_radius_pairing_leB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (weight : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (measurableWeight : Measurable weight) (weightOne : ∀ raw, weight raw ≤ 1)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
        (weightedRadiusTestB p hd two f0 finite output leaf select noTwo choices orientations
          theta beta Bq alpha Cv weight X) ≤
      wordPairingB output leaf select noTwo choices schedule input.presentations theta
        (radiusSectorTestB p hd two f0 finite output leaf select noTwo choices orientations
          theta beta Bq alpha Cv X) ∧
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
        (weightedRadiusTestB p hd two f0 finite output leaf select noTwo choices orientations
          theta beta Bq alpha Cv weight X) ≤
      wordPairingB output leaf select noTwo choices schedule input.presentations theta
        (fun obs => weight obs.2 *
          Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
            p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
              Cv obs) := by
  have tests := Section92ActualCoveredWordSpeedGaussianB.measurable_sector_testsB
    p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha Cv
      q ell before highest
  have weightedMeasurable := measurable_weightedRadiusTestB p hd two f0 finite output leaf select
    noTwo choices orientations theta beta Bq alpha Cv weight measurableWeight X q ell before highest
  have radiusMeasurable : Measurable (radiusSectorTestB p hd two f0 finite output leaf select
      noTwo choices orientations theta beta Bq alpha Cv X) :=
    tests.2.ite ((measurableSet_originalEndRadiusSector X).preimage measurable_snd)
      measurable_const
  refine ⟨wordPairing_monoB output leaf select noTwo choices schedule input.presentations theta
    weightedMeasurable radiusMeasurable (fun obs => ?_),
    wordPairing_monoB output leaf select noTwo choices schedule input.presentations theta
      weightedMeasurable ((measurableWeight.comp measurable_snd).mul tests.2) (fun obs => ?_)⟩
  · unfold weightedRadiusTestB radiusSectorTestB
    split_ifs
    · exact mul_le_of_le_one_left' (weightOne obs.2)
    · exact le_rfl
  · unfold weightedRadiusTestB
    split_ifs
    · exact le_rfl
    · exact bot_le

-- copy of the private radius_pairing_le_sectorB in Section92ActualCoveredWordOuterIntegralB
private theorem radius_pairing_le_sectorB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
      (radiusSectorTestB p hd two f0 finite output leaf select noTwo choices orientations
        theta beta Bq alpha Cv X) ≤
      wordPairingB output leaf select noTwo choices schedule input.presentations theta
        (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
          p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
            Cv) := by
  have tests := Section92ActualCoveredWordSpeedGaussianB.measurable_sector_testsB
    p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha Cv
      q ell before highest
  have radiusMeasurable : Measurable (radiusSectorTestB p hd two f0 finite output leaf select
      noTwo choices orientations theta beta Bq alpha Cv X) :=
    tests.2.ite ((measurableSet_originalEndRadiusSector X).preimage measurable_snd)
      measurable_const
  refine wordPairing_monoB output leaf select noTwo choices schedule input.presentations theta
    radiusMeasurable tests.2 (fun obs => ?_)
  unfold radiusSectorTestB
  split_ifs
  · exact le_rfl
  · exact bot_le

-- copy of the private radius_pairing_zero_of_test_zeroB in Section92ActualCoveredWordOuterIntegralB
private theorem radius_pairing_zero_of_test_zeroB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (test : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence → ℝ≥0∞) (zero : test = fun _ => 0) :
    wordPairingB output leaf select noTwo choices schedule input.presentations theta test =
      0 := by
  rw [zero]
  have result := wordPairing_const_mulB output leaf select noTwo choices schedule
    input.presentations theta (0 : ℝ≥0∞) (by simp) (W := fun _ => 1) measurable_const
  simpa only [zero_mul] using result

-- copy of the private radius_pairing_zero_outside_YB in Section92ActualCoveredWordOuterIntegralB
private theorem radius_pairing_zero_outside_YB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (omega : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
      CollisionNormal d)
    (time : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) → ℝ)
    (velocity : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
      Velocity d)
    (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (name : Fin d × ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) ≃
      Fin (d * (selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card))
    (Y : Set (EuclideanSpace ℝ
      (Fin (d * (selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card))))
    (includes : ∀ (raw : Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence),
      (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d
        ((terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), raw) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations →
      (∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge) →
      (∀ edge, ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) →
      WithLp.toLp 2 (fun i => velocity (name.symm i).2 (name.symm i).1) ∈ Y)
    (outside : WithLp.toLp 2
      (fun i => velocity (name.symm i).2 (name.symm i).1) ∉ Y) :
    let theta := (terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
      (radiusSectorTestB p hd two f0 finite output leaf select noTwo choices orientations
        theta beta Bq alpha Cv X) = 0 := by
  intro theta
  apply radius_pairing_zero_of_test_zeroB
  funext obs
  unfold radiusSectorTestB
  split_ifs with endBound
  · unfold Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
    split_ifs with paid
    · exact False.elim (outside (includes obs.2 paid.1 endBound paid.2.1.2))
    · rfl
  · rfl

-- copy of the private measurePreserving_wordPartnerCoordinatesB in
-- Section92ActualCoveredWordOuterIntegralB
private theorem measurePreserving_wordPartnerCoordinatesB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (name : Fin d × ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) ≃
      Fin (d * (selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card)) :
    MeasurePreserving
      (fun velocity : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
          Velocity d =>
        WithLp.toLp 2 (fun i => velocity (name.symm i).2 (name.symm i).1)) volume volume := by
  let I := ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2)
  let scalarName : I × Fin d ≃
      Fin (d * (selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card) :=
    (Equiv.prodComm I (Fin d)).trans name
  have scalarize : MeasurePreserving
      (fun velocity : I → Velocity d => fun terminal => WithLp.ofLp (velocity terminal))
      volume volume :=
    volume_preserving_pi (fun _ : I => PiLp.volume_preserving_ofLp (Fin d))
  have flatten :=
    (ActualMixedClockPartnerVolume.volume_preserving_finite_uncurry I (Fin d)).comp scalarize
  have permute := volume_measurePreserving_piCongrLeft
    (fun _ : Fin (d *
      (selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card) => ℝ)
      scalarName
  have assembled := (PiLp.volume_preserving_toLp
    (Fin (d * (selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card))).comp
      (permute.comp flatten)
  convert! assembled using 1
  funext velocity
  apply congrArg (WithLp.toLp 2)
  funext i
  simp [Function.comp_def, scalarName, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft, Equiv.piCongrLeft']
  rfl

/-- **The outer integral of a link-weighted word-sector bound at incoming-witness
choices, at one lattice label.** The statement of
`Section92ActualLinkWeightedOuterB.actual_word_end_radius_outer_of_weighted_sector_boundB`
with its sector bound `bound` required only at choices and orientations satisfying
`IncomingWitnessB`: the selected-angle integral of the end-radius masked word pairing
of `weight · sectorSpeedGaussianTestB` (any measurable weight at most one) at witness
choices is at most the weighted sector constant `C` times the SAME original radius
product, projected-clock volume and sphere mass. The proof is the published one: the
bound is applied only at the choices and orientations of the conclusion. -/
theorem actual_word_end_radius_outer_of_weighted_sector_boundW
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (beta Bq : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (large : 3 ≤ |Real.log p.epsilon|)
    (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log p.epsilon|)
    (weight : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (measurableWeight : Measurable weight) (weightOne : ∀ raw, weight raw ≤ 1)
    (C : ℝ≥0∞)
    (bound : ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
      IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
      ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      wordPairingB output leaf select noTwo choices schedule input.presentations theta
        (fun obs => weight obs.2 *
          Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
            p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
              Cv obs) ≤ C) :
      ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
        IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
        ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
          (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
          (∫⁻ theta, wordPairingB output leaf select noTwo choices schedule input.presentations
            theta
            (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                ‖(obs.2.1 edge.1).2‖ ≤ X edge then
              weight obs.2 * Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
                p hd two f0 finite output leaf select noTwo choices orientations
                  theta beta Bq alpha Cv obs else 0)
            ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤
          C * ENNReal.ofReal
            (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
              |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                ((Finset.univ \
                  selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card :
                    ℝ)) *
              ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
            volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
              (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) *
            (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
              (outputCoSpineBCore output leaf select noTwo).2) =>
                collisionSphereMeasure d)) Set.univ := by
  intro choices orientations incoming schedule X one
  let selected := selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2
  let name : Fin d × ↥selected ≃ Fin (d * selected.card) :=
    (Fintype.equivFin (Fin d × ↥selected)).trans
      (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
  let F := fun theta => wordPairingB output leaf select noTwo choices schedule
    input.presentations theta (fun obs => weightedRadiusTestB p hd two f0 finite output leaf
      select noTwo choices orientations theta beta Bq alpha Cv weight X obs)
  have FMeasurable : Measurable F := measurable_wordPairingB output leaf select noTwo choices
    schedule input.presentations (measurable_weightedRadiusTest_jointB p hd two f0 finite output
      leaf select noTwo choices orientations beta Bq alpha Cv weight measurableWeight X q ell
        before highest)
  let named := fun slots : ↥selected → AngularVariables d =>
    F ((terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm slots)
  have namedMeasurable : Measurable named :=
    FMeasurable.comp
      (terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm.measurable
  let Ybound := ENNReal.ofReal
    (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
      |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
        ((Finset.univ \ selected).card : ℝ)) *
      ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d)
  have testEquality (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) :
      weightedRadiusTestB p hd two f0 finite output leaf select noTwo choices orientations
        theta beta Bq alpha Cv weight X =
      fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
          ‖(obs.2.1 edge.1).2‖ ≤ X edge then
        weight obs.2 * Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
          p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
            Cv obs
      else 0 := by
    funext obs
    by_cases inside : ∀ edge : ↥source.molecule.data.incidence.endEdges,
        ‖(obs.2.1 edge.1).2‖ ≤ X edge
    · simp only [weightedRadiusTestB, originalEndRadiusSector, Set.mem_ofPred_eq, inside]
    · simp only [weightedRadiusTestB, originalEndRadiusSector, Set.mem_ofPred_eq, inside,
        ite_false]
  suffices normalized :
      (∫⁻ theta, F theta ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤
        C * Ybound * volume (ActualProjectedClockDomain.projectedDomain
          source.molecule.data.layers input.tau
            (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) *
          (Measure.pi (fun _ : ↥selected => collisionSphereMeasure d)) Set.univ by
    simpa only [F, testEquality, Ybound, selected] using normalized
  rw [lintegral_selectedAngleMeasure_eq_terminalB (outputCoSpineBCore output leaf select noTwo).2 d F]
  change (∫⁻ slots, named slots ∂Measure.pi (fun _ : ↥selected => angularMeasure d)) ≤ _
  rw [lintegral_pi_angularMeasure ↥selected d named namedMeasurable]
  let timeMeasure := Measure.pi (fun _ : ↥selected => (volume : Measure ℝ))
  let partnerMeasure := Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))
  let clockDomain := {time : ↥selected → ℝ | wordSelectedClocksB output leaf select noTwo time ∈
    ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
      (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)}
  have measurableClocks : MeasurableSet clockDomain :=
    (ActualProjectedClockDomain.measurableSet_projectedDomain source.molecule.data.layers
      input.tau (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)).preimage
        (measurePreserving_wordSelectedClocksB p output leaf select noTwo).measurable
  have clockVolume : timeMeasure clockDomain =
      volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
        (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) :=
    volume_wordSelectedClocks_projected_domainB p output leaf select noTwo
  have atNormal (omega : ↥selected → CollisionNormal d) :
      (∫⁻ time, ∫⁻ velocity, named (fun terminal => (time terminal, (omega terminal,
        velocity terminal))) ∂partnerMeasure ∂timeMeasure) ≤
      C * Ybound * volume (ActualProjectedClockDomain.projectedDomain
        source.molecule.data.layers input.tau
          (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) := by
    obtain ⟨Y, measurableY, volumeY, includes⟩ :=
      Section92ActualWordVelocityImageB.exists_actual_word_velocity_imageB output leaf select
        noTwo choices orientations incoming omega Cv |Real.log p.epsilon| large threshold X one
    let velocityDomain := {velocity : ↥selected → Velocity d | WithLp.toLp 2
      (fun i => velocity (name.symm i).2 (name.symm i).1) ∈ Y}
    have partnerCoordinates :=
      measurePreserving_wordPartnerCoordinatesB p output leaf select noTwo name
    have measurablePartners : MeasurableSet velocityDomain :=
      measurableY.preimage partnerCoordinates.measurable
    have partnerVolume : partnerMeasure velocityDomain = volume Y :=
      partnerCoordinates.measure_preimage measurableY.nullMeasurableSet
    have dominated (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) :
        named (fun terminal => (time terminal, (omega terminal, velocity terminal))) ≤ C := by
      let theta := (terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))
      exact (weighted_radius_pairing_leB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv weight measurableWeight weightOne X q ell
          before highest).2.trans (bound choices orientations incoming schedule theta)
    have outsideClock (time : ↥selected → ℝ) (absent : time ∉ clockDomain)
        (velocity : ↥selected → Velocity d) :
        named (fun terminal => (time terminal, (omega terminal, velocity terminal))) = 0 := by
      have zero := covered_speed_gaussian_J_zero_outside_projected_clocksB p hd two f0 finite
        output leaf select noTwo choices orientations schedule omega time velocity beta Bq alpha
          Cv absent
      let theta := (terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))
      apply le_antisymm _ bot_le
      exact ((weighted_radius_pairing_leB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv weight measurableWeight weightOne X q ell
          before highest).1.trans (radius_pairing_le_sectorB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta beta Bq alpha Cv X q ell before
              highest)).trans_eq zero
    have outsideVelocity (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d)
        (absent : velocity ∉ velocityDomain) :
        named (fun terminal => (time terminal, (omega terminal, velocity terminal))) = 0 := by
      let theta := (terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))
      apply le_antisymm _ bot_le
      exact (weighted_radius_pairing_leB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv weight measurableWeight weightOne X q ell
          before highest).1.trans_eq (radius_pairing_zero_outside_YB p hd two f0 finite output
            leaf select noTwo choices orientations schedule omega time velocity beta Bq alpha Cv
              X name Y (fun raw graph ends cap => includes input.presentations time velocity raw
                graph ends cap) absent)
    have inner (time : ↥selected → ℝ) :
        (∫⁻ velocity, named (fun terminal => (time terminal, (omega terminal, velocity terminal)))
          ∂partnerMeasure) ≤
            clockDomain.indicator (fun _ => C * partnerMeasure velocityDomain) time := by
      by_cases clock : time ∈ clockDomain
      · rw [Set.indicator_of_mem clock]
        calc
          _ ≤ ∫⁻ velocity, velocityDomain.indicator (fun _ => C) velocity ∂partnerMeasure := by
            apply lintegral_mono
            intro velocity
            by_cases inside : velocity ∈ velocityDomain
            · rw [Set.indicator_of_mem inside]
              exact dominated time velocity
            · rw [Set.indicator_of_notMem inside]
              exact le_of_eq (outsideVelocity time velocity inside)
          _ = _ := (lintegral_indicator measurablePartners _).trans (setLIntegral_const _ _)
      · rw [Set.indicator_of_notMem clock]
        simpa only [outsideClock time clock, lintegral_zero] using (le_refl (0 : ℝ≥0∞))
    calc
      _ ≤ ∫⁻ time, clockDomain.indicator (fun _ => C * partnerMeasure velocityDomain) time
          ∂timeMeasure := lintegral_mono inner
      _ = (C * partnerMeasure velocityDomain) * timeMeasure clockDomain :=
        (lintegral_indicator measurableClocks _).trans (setLIntegral_const _ _)
      _ = C * volume Y * volume (ActualProjectedClockDomain.projectedDomain
          source.molecule.data.layers input.tau
            (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) := by
        rw [partnerVolume, clockVolume]
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl volumeY) le_rfl
  calc
    _ ≤ ∫⁻ _omega, C * Ybound * volume (ActualProjectedClockDomain.projectedDomain
        source.molecule.data.layers input.tau
          (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo))
        ∂Measure.pi (fun _ : ↥selected => collisionSphereMeasure d) := lintegral_mono atNormal
    _ = _ := lintegral_const _

/-- **The same-radius original source pieces of the extended word, from a
link-weighted word-sector bound at incoming-witness choices.** The statement of
`Section92ActualLinkWeightedOuterB.exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorB`
with its word-sector bound required only at choices and orientations satisfying
`IncomingWitnessB`: one `epsilon0` and one full-speed/projected-clock `B` precede
every source, word leaf and physical time; for every finite set `A` of links, a
word-sector bound `Csec` of the link-weighted test
`sourceLinkWeightB input A · sectorSpeedGaussianTestB` at every lattice label,
witness choice and orientation, schedule and angle bounds, at witness choices, the
lattice sum of the selected-angle integrals of the ORIGINAL source pieces by
`ofReal B · Csec` times the original radius, clock and sphere factors. The proof is
the published one with `actual_word_end_radius_outer_of_weighted_sector_boundW`. -/
theorem exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorW
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * (Gamma : ℝ))
                 Real.exp (64 * A ^ 3) * c) * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  ((max (max 0 Cv + 2)
                    (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)) *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : PerLeafCore constants input) (leaf : Leaf output.word)
          (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          input.tau = p.tau →
        ∀ (q : TimeDependentDensity d) (ell : ℕ),
          ActualCoveredProposition61Before p dimension two f0 finite beta q ell →
          source.molecule.data.layers.bounds.ellHi ≤ ell →
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (A : Finset source.molecule.data.incidence.Link) (Csec : ℝ≥0∞), Csec ≠ ⊤ →
          (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
            wordPairingB output leaf select noTwo choices schedule input.presentations theta
              (fun obs => sourceLinkWeightB input A obs.2 *
                Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
                  p dimension two f0 finite output leaf select noTwo choices orientations theta
                    beta Bq alpha Cv obs) ≤ Csec) →
          ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
          ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            (∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
              ∫⁻ theta, wordPairingB output leaf select noTwo choices schedule
                input.presentations theta
                (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                    ‖(obs.2.1 edge.1).2‖ ≤ X edge then
                  Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB
                    p dimension two f0 finite output leaf select noTwo choices orientations
                      theta beta alpha Cv obs else 0)
                ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤
            ENNReal.ofReal B * Csec * ENNReal.ofReal
              (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                  source.molecule.data.incidence.atomCount *
                |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                  ((Finset.univ \
                    selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card :
                      ℝ)) *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf select noTwo).2) =>
                  collisionSphereMeasure d)) Set.univ := by
  let geometricThreshold := max (3 : ℝ) ((6 * Real.exp (2 * Real.pi)) ^ (9 * d))
  let epsilon0 := min (min (referenceEpsilon layers Gamma Delta) (Real.exp (-gamma⁻¹)))
    (Real.exp (-geometricThreshold))
  refine ⟨epsilon0, lt_min (lt_min (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  have smallPayment : p.epsilon ≤ min (referenceEpsilon layers Gamma Delta)
      (Real.exp (-gamma⁻¹)) := small.trans (min_le_left _ _)
  have epsilonSmall : p.epsilon ≤ referenceEpsilon p.L p.Gamma Delta := by
    rw [layersEq, GammaEq]
    exact smallPayment.trans (min_le_left _ _)
  have logSmallGamma := Real.log_le_log p.epsilon_positive (smallPayment.trans (min_le_right _ _))
  rw [Real.log_exp] at logSmallGamma
  have gammaInvLog : gamma⁻¹ ≤ |Real.log p.epsilon| := by
    calc
      gamma⁻¹ ≤ -Real.log p.epsilon := by linarith
      _ ≤ _ := neg_le_abs _
  have gammaLower : |Real.log p.epsilon|⁻¹ ≤ gamma :=
    inv_le_of_inv_le₀ gammaPositive gammaInvLog
  have logSmall := Real.log_le_log p.epsilon_positive (small.trans (min_le_right _ _))
  rw [Real.log_exp] at logSmall
  have largeLog : geometricThreshold ≤ |Real.log p.epsilon| := by
    calc
      _ ≤ -Real.log p.epsilon := by linarith
      _ ≤ _ := neg_le_abs _
  have large : 3 ≤ |Real.log p.epsilon| := (le_max_left _ _).trans largeLog
  have threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log p.epsilon| :=
    (le_max_right _ _).trans largeLog
  obtain ⟨B, bOne, speeds, clocks⟩ := genuine_full_speed_and_clocks (input := input) p dimension
    dimensionEq Delta Cv gamma epsilonSmall gammaLower gammaUpper capLayer member
  refine ⟨B, bOne, ?_, ?_⟩
  · simpa only [layersEq, GammaEq, referenceConstant, referenceLogExponent] using clocks
  intro output leaf select noTwo _tau_same q ell before highest T horizon Bq BqNonnegative
    solutionBound A Csec _finiteSec sector choices orientations incoming schedule X one
  let F := fun (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) =>
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
      (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
          ‖(obs.2.1 edge.1).2‖ ≤ X edge then
        Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB
          p dimension two f0 finite output leaf select noTwo choices orientations
            theta beta alpha Cv obs else 0)
  let G := fun (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) =>
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
      (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
          ‖(obs.2.1 edge.1).2‖ ≤ X edge then
        sourceLinkWeightB input A obs.2 *
          Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
            p dimension two f0 finite output leaf select noTwo choices orientations
              theta beta Bq alpha Cv obs else 0)
  let weight := Section92ActualCoveredWordSpeedGaussian.latticeModulation
    (source := source) p dimension two f0 finite beta Bq q
  let rest := ENNReal.ofReal
    (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
      |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
        ((Finset.univ \
          selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card : ℝ)) *
      ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
    volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
      (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) *
    (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
      (outputCoSpineBCore output leaf select noTwo).2) => collisionSphereMeasure d)) Set.univ
  have weightSpec := Section92ActualCoveredWordSpeedGaussian.lattice_modulation_spec
    p dimension two f0 finite input beta betaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound
  have outer (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) :
      (∫⁻ theta, F alpha theta
        ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤
        (ENNReal.ofReal B * weight alpha) * (Csec * rest) := by
    have bound := actual_word_end_radius_outer_of_weighted_sector_boundW p dimension two f0
      finite output leaf select noTwo beta Bq q ell before highest alpha Cv large threshold
        (sourceLinkWeightB input A) (measurable_sourceLinkWeightB input A)
        (sourceLinkWeightB_le_one input p.epsilon_positive p.epsilon_lt_one.le A) Csec
        (sector alpha) choices orientations incoming schedule X one
    calc
      _ ≤ ∫⁻ theta, (ENNReal.ofReal B * weight alpha) * G alpha theta
          ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d := by
        apply lintegral_mono
        intro theta
        exact wordPairing_sector_original_le_link_weightedB p dimension two f0 finite output
          leaf select noTwo choices orientations theta schedule beta betaPositive q ell before
            highest T horizon Bq BqNonnegative solutionBound B gamma bOne gammaReserve alpha Cv
              speeds A X
      _ = (ENNReal.ofReal B * weight alpha) *
          (∫⁻ theta, G alpha theta
            ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (weightSpec.2 alpha))
      _ ≤ (ENNReal.ofReal B * weight alpha) * (Csec * rest) := by
        apply mul_le_mul' le_rfl
        exact bound.trans_eq (by
          dsimp only [rest]
          ac_rfl)
  change (∑' alpha, ∫⁻ theta, F alpha theta
      ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤ _
  calc
    _ ≤ ∑' alpha, (ENNReal.ofReal B * weight alpha) * (Csec * rest) :=
      ENNReal.tsum_le_tsum outer
    _ = ∑' alpha, weight alpha * (ENNReal.ofReal B * (Csec * rest)) :=
      tsum_congr fun _ => by ac_rfl
    _ = (∑' alpha, weight alpha) * (ENNReal.ofReal B * (Csec * rest)) :=
      ENNReal.tsum_mul_right
    _ ≤ 1 * (ENNReal.ofReal B * (Csec * rest)) := mul_le_mul' weightSpec.1 le_rfl
    _ = _ := by dsimp only [rest]; ac_rfl

end Outer

end OuterW

/-! ## The (9.75) assembly at incoming-witness choices -/

section AssemblyW

open BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB ChoicesB OrientationsB AnglesB
  IncomingWitnessB selectedAngleMeasureB nonserialThreshold nonserialThreshold_pos wordCellTest)
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNormalThreeAngularChart
open ActualNativeFreeSpine ActualGeneralFreeFullness
open ActualODeletionPrefixClockBlock (restoredObservable)
open MoleculeData.GeneralCutComponents (generalCutOutputData)
open Section92ActualSelectedAtomsB Section92ActualWordReadbackB Section92ActualWordPairingB
open MixedFixedRootCompositionReorderWordB MixedFixedRootCompositionReorderWordGraphB
open Section92ActualCoveredWordOuterIntegralB Section92ActualCoveredWord975AssemblyB
open Section92ActualLinkWeightedPaymentB Section92ActualLinkWeightedOuterB

/-! ## The assembly -/

section Assembly

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-! ### Countable sums through the restoration and the remaining operator -/

-- copy of the private restoredObservable_tsum in Section92ActualCoveredWord975AssemblyB
private theorem restoredObservable_tsum {target : MoleculeData}
    (trace : ODeletionPrefix source.molecule.data target)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (sourcePresentations : source.molecule.data.incidence.Definition73AtomBranchPresentationFamily)
    {ι : Type*} [Countable ι]
    (Q : ι → Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞)
    (hQ : ∀ i, Measurable (Q i)) :
    restoredObservable trace sourceSchedule sourcePresentations p.epsilon
        (fun state => ∑' i, Q i state) =
      fun state => ∑' i, restoredObservable trace sourceSchedule sourcePresentations p.epsilon
        (Q i) state := by
  funext state
  by_cases member : state ∈ prefixContactSupport (d := d) trace sourcePresentations p.epsilon
  · rw [restoredObservable_eq_indicator trace sourceSchedule sourcePresentations p.epsilon _
      (Measurable.tsum hQ), Set.indicator_of_mem member]
    exact tsum_congr fun i => by
      rw [restoredObservable_eq_indicator trace sourceSchedule sourcePresentations p.epsilon _
        (hQ i), Set.indicator_of_mem member]
  · rw [restoredObservable_eq_indicator trace sourceSchedule sourcePresentations p.epsilon _
      (Measurable.tsum hQ), Set.indicator_of_notMem member]
    have zero : ∀ i, restoredObservable trace sourceSchedule sourcePresentations p.epsilon
        (Q i) state = 0 := fun i => by
      rw [restoredObservable_eq_indicator trace sourceSchedule sourcePresentations p.epsilon _
        (hQ i), Set.indicator_of_notMem member]
    rw [show (0 : ℝ≥0∞) = ∑' i, (0 : ℝ≥0∞) from tsum_zero.symm]
    exact tsum_congr fun i => (zero i).symm

-- copy of the private unweighted_tsumB in Section92ActualCoveredWord975AssemblyB
private theorem unweighted_tsumB {data : MoleculeData} {wf : data.WellFormed}
    {tree : CutTree data wf} (spine : CoSpineB tree) (epsilon : ℝ) {ι : Type*} [Countable ι] :
    ∀ (full : data.IsFull) (choices : ChoicesB spine)
      (theta : AnglesB spine d)
      (W : ι → ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞),
      (∀ i, Measurable (W i)) →
      unweightedB spine choices full d epsilon theta (fun obs => ∑' i, W i obs) =
        ∑' i, unweightedB spine choices full d epsilon theta (W i) := by
  induction spine with
  | @leaf data wf =>
      intro full choices theta W hW
      have unfolded : unweightedB (CoSpineB.leaf data wf) choices full d epsilon theta
          (fun obs => ∑' i, W i obs) =
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
            ∫⁻ state, ∑' i, W i (1, state) ∂actualSource data wf d epsilon := rfl
      rw [unfolded]
      have sectionMeas : ∀ i, Measurable (fun state => W i (1, state)) := fun i =>
        (hW i).comp ((measurable_const (a := (1 : ℝ≥0∞))).prodMk measurable_id)
      have tsumLeaf : (∫⁻ state, ∑' i, W i (1, state) ∂actualSource data wf d epsilon) =
          ∑' i, ∫⁻ state, W i (1, state) ∂actualSource data wf d epsilon :=
        lintegral_tsum (fun i => (sectionMeas i).aemeasurable)
      rw [tsumLeaf]
      have leafDef : ∀ i, unweightedB (CoSpineB.leaf data wf) choices full d epsilon theta (W i) =
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
            ∫⁻ state, W i (1, state) ∂actualSource data wf d epsilon := fun i => rfl
      rw [tsum_congr leafDef]
      rw [ENNReal.tsum_mul_left]
  | @kept data wf selection step free next ih =>
      intro full choices theta W hW
      have unfolded : unweightedB (CoSpineB.kept selection step free next) choices full d epsilon
          theta (fun obs => ∑' i, W i obs) =
          unweightedB next choices (generalCutOutput_free_isFull _ wf selection full) d epsilon
            theta (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
              ∫⁻ output, ∑' i, W i (obs.1, output) ∂step.kernel full d epsilon obs.2) := rfl
      rw [unfolded]
      have expand : (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence =>
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, ∑' i, W i (obs.1, output) ∂step.kernel full d epsilon obs.2) =
          (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
              (generalCutOutputData data wf selection true).incidence =>
            ∑' i, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, W i (obs.1, output) ∂step.kernel full d epsilon obs.2) := by
        funext obs
        rw [lintegral_tsum (f := fun i => fun output => W i (obs.1, output))
          (fun i => ((hW i).comp (measurable_prodMk_left (x := obs.1))).aemeasurable)]
        exact ENNReal.tsum_mul_left.symm
      rw [expand]
      have measKept : ∀ i, Measurable (fun obs : ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence =>
          ENNReal.ofReal
          (definition73AssociatedEpsilonFactor d
            (generalCutOutputData data wf selection false).incidence epsilon) *
          ∫⁻ output, W i (obs.1, output) ∂(step.kernel full d epsilon) obs.2) := fun i =>
        measurable_const.mul
          (Measurable.lintegral_kernel_prod_right' (κ := (step.kernel full d epsilon).comap
              Prod.snd measurable_snd)
            (f := fun point : (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData data wf selection true).incidence) ×
              Definition73AllEdgeRealAssociatedVariables d data.incidence => W i (point.1.1, point.2))
            ((hW i).comp (measurable_fst.fst.prodMk measurable_snd)))
      rw [ih (generalCutOutput_free_isFull _ wf selection full) choices theta _ measKept]
      exact tsum_congr fun i => rfl
  | @thirtyThreeB data wf selection leaf free next ih =>
      intro full choices theta W hW
      have unfolded : unweightedB (CoSpineB.thirtyThreeB selection leaf free next) choices full d
          epsilon theta (fun obs => ∑' i, W i obs) =
          unweightedB next choices (generalCutOutput_free_isFull _ wf selection full) d epsilon
            theta (fun obs => ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
              ∫⁻ output, ∑' i, W i (obs.1, output) ∂leaf.stepKernel full d epsilon obs.2) := rfl
      rw [unfolded]
      have expand : (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence =>
          ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, ∑' i, W i (obs.1, output) ∂leaf.stepKernel full d epsilon obs.2) =
          (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
              (generalCutOutputData data wf selection true).incidence =>
            ∑' i, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
              (generalCutOutputData data wf selection false).incidence epsilon) *
            ∫⁻ output, W i (obs.1, output) ∂leaf.stepKernel full d epsilon obs.2) := by
        funext obs
        rw [lintegral_tsum (f := fun i => fun output => W i (obs.1, output))
          (fun i => ((hW i).comp (measurable_prodMk_left (x := obs.1))).aemeasurable)]
        exact ENNReal.tsum_mul_left.symm
      rw [expand]
      have measLeaf : ∀ i, Measurable (fun obs : ℝ≥0∞ ×
          Definition73AllEdgeRealAssociatedVariables d
            (generalCutOutputData data wf selection true).incidence =>
          ENNReal.ofReal
          (definition73AssociatedEpsilonFactor d
            (generalCutOutputData data wf selection false).incidence epsilon) *
          ∫⁻ output, W i (obs.1, output) ∂(leaf.stepKernel full d epsilon) obs.2) := fun i =>
        measurable_const.mul
          (Measurable.lintegral_kernel_prod_right' (κ := (leaf.stepKernel full d epsilon).comap
              Prod.snd measurable_snd)
            (f := fun point : (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData data wf selection true).incidence) ×
              Definition73AllEdgeRealAssociatedVariables d data.incidence => W i (point.1.1, point.2))
            ((hW i).comp (measurable_fst.fst.prodMk measurable_snd)))
      rw [ih (generalCutOutput_free_isFull _ wf selection full) choices theta _ measLeaf]
      exact tsum_congr fun i => rfl
  | @normalSelect source target deletion shape free next ih =>
      intro full choices theta W hW
      dsimp only [unweightedB]
      exact ih (generalCutOutput_free_isFull _ deletion.sourceWellFormed
        (Finset.univ.erase deletion.site.atom) full) choices.2 theta.2 _
        (fun i => (hW i).comp (show Measurable (fun obs : ℝ≥0∞ ×
            Definition73AllEdgeRealAssociatedVariables d
              (generalCutOutputData source deletion.sourceWellFormed
                (Finset.univ.erase deletion.site.atom) true).incidence =>
            ((fun point : Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData source deletion.sourceWellFormed
                  (Finset.univ.erase deletion.site.atom) true).incidence × AngularVariables d =>
                flux deletion choices.1 point.1 point.2) (obs.2, theta.1) * obs.1,
              (fun point : Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData source deletion.sourceWellFormed
                  (Finset.univ.erase deletion.site.atom) true).incidence × AngularVariables d =>
                restore deletion choices.1 epsilon point.1 point.2) (obs.2, theta.1))) from by
          have inputMeas : Measurable (fun obs : ℝ≥0∞ ×
              Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData source deletion.sourceWellFormed
                  (Finset.univ.erase deletion.site.atom) true).incidence => (obs.2, theta.1)) :=
            measurable_snd.prodMk (measurable_const (a := theta.1))
          apply Measurable.prodMk
          · exact ((measurable_flux deletion choices.1).comp inputMeas).mul measurable_fst
          · exact (measurable_restore deletion choices.1 epsilon).comp inputMeas))
  | @collisionSelect source wf site kind shape free next ih =>
      intro full choices theta W hW
      dsimp only [unweightedB]
      exact ih (generalCutOutput_free_isFull _ wf (Finset.univ.erase site) full) choices.2
        theta.2 _ (fun i => (hW i).comp (show Measurable (fun obs : ℝ≥0∞ ×
            Definition73AllEdgeRealAssociatedVariables d
              (generalCutOutputData source wf (Finset.univ.erase site) true).incidence =>
            ((fun point : Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData source wf (Finset.univ.erase site) true).incidence ×
                  AngularVariables d =>
                ActualNormalCStepAngular.flux _ wf site full kind shape choices.1 point.1
                  point.2) (obs.2, theta.1) * obs.1,
              (fun point : Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData source wf (Finset.univ.erase site) true).incidence ×
                  AngularVariables d =>
                ActualNormalCStepAngular.restore _ wf site full kind shape choices.1 epsilon
                  point.1 point.2) (obs.2, theta.1))) from by
          have inputMeas : Measurable (fun obs : ℝ≥0∞ ×
              Definition73AllEdgeRealAssociatedVariables d
                (generalCutOutputData source wf (Finset.univ.erase site) true).incidence =>
              (obs.2, theta.1)) :=
            measurable_snd.prodMk (measurable_const (a := theta.1))
          apply Measurable.prodMk
          · exact ((ActualNormalCStepAngular.measurable_flux _ wf site full kind shape
              choices.1).comp inputMeas).mul measurable_fst
          · exact (ActualNormalCStepAngular.measurable_restore _ wf site full kind shape
              choices.1 epsilon).comp inputMeas))

-- copy of the private wordPairing_tsumB in Section92ActualCoveredWord975AssemblyB
private theorem wordPairing_tsumB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    {ι : Type*} [Countable ι]
    (W : ι → ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence → ℝ≥0∞)
    (hW : ∀ i, Measurable (W i)) :
    wordPairingB output leaf select noTwo choices sourceSchedule input.presentations
        theta (fun obs => ∑' i, W i obs) =
      ∑' i, wordPairingB output leaf select noTwo choices sourceSchedule input.presentations
        theta (W i) := by
  unfold wordPairingB
  rw [show (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence =>
      restoredObservable (output.word.trace leaf.1) sourceSchedule
        input.presentations p.epsilon
        ((allEdgeCellCore output leaf).indicator (fun state => (fun obs => ∑' i, W i obs)
          (obs.1, state))) obs.2) =
      fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence =>
        ∑' i, restoredObservable (output.word.trace leaf.1) sourceSchedule
        input.presentations p.epsilon
        ((allEdgeCellCore output leaf).indicator (fun state => W i (obs.1, state))) obs.2 from
    funext fun obs => by
      have cell : (allEdgeCellCore output leaf).indicator (fun state => ∑' i, W i (obs.1, state)) =
          fun state => ∑' i, (allEdgeCellCore output leaf).indicator (fun s => W i (obs.1, s)) state := by
        funext state
        by_cases member : state ∈ allEdgeCellCore output leaf
        · rw [Set.indicator_of_mem member]
          exact tsum_congr fun i => (Set.indicator_of_mem member (fun s => W i (obs.1, s))).symm
        · rw [Set.indicator_of_notMem member]
          simp_rw [Set.indicator_of_notMem member]
          exact tsum_zero.symm
      rw [cell]
      exact congrFun (restoredObservable_tsum p (output.word.trace leaf.1) sourceSchedule
        input.presentations _
        (fun i => ((hW i).comp (measurable_const.prodMk measurable_id)).indicator
          (measurableSet_allEdgeCellCore output leaf))) obs.2]
  exact unweighted_tsumB (outputCoSpineBCore output leaf select noTwo).2 p.epsilon
    (targetFullCore output leaf) choices theta _
    (fun i => by
      have rewrite : (fun obs => restoredObservable (output.word.trace leaf.1) sourceSchedule
          input.presentations p.epsilon
          ((allEdgeCellCore output leaf).indicator (fun state => W i (obs.1, state))) obs.2) =
        (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            (output.word.target leaf.1).incidence =>
          (prefixContactSupport (output.word.trace leaf.1)
            input.presentations p.epsilon).indicator
          (fun state => (allEdgeCellCore output leaf).indicator (fun s => W i (obs.1, s))
            (ActualODeletionContactReconstruction.prefixContactExpansion (output.word.trace leaf.1)
              input.presentations p.epsilon state)) obs.2) := by
        funext obs
        exact congrFun (restoredObservable_eq_indicator (output.word.trace leaf.1)
          sourceSchedule input.presentations p.epsilon _
          (((hW i).comp (measurable_const.prodMk measurable_id)).indicator
            (measurableSet_allEdgeCellCore output leaf))) obs.2
      rw [rewrite]
      exact (((hW i).comp
          (measurable_fst.prodMk
            ((ActualODeletionContactReconstruction.measurable_prefixContactExpansion
              (output.word.trace leaf.1) input.presentations p.epsilon).comp
              measurable_snd))).indicator
        ((measurableSet_allEdgeCellCore output leaf).preimage
          ((ActualODeletionContactReconstruction.measurable_prefixContactExpansion
            (output.word.trace leaf.1) input.presentations p.epsilon).comp
            measurable_snd))).ite
        ((measurableSet_prefixContactSupport (output.word.trace leaf.1)
          input.presentations p.epsilon).preimage measurable_snd) measurable_const)

/-! ### The capped payload and its lattice decomposition -/

-- copy of the private endRadiusSector in Section92ActualCoveredWord975AssemblyB
/-- The original end-radius sector on the all-edge chart. -/
private def endRadiusSector (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge}

-- copy of the private measurableSet_endRadiusSector in Section92ActualCoveredWord975AssemblyB
private theorem measurableSet_endRadiusSector
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    MeasurableSet (endRadiusSector (source := source) (d := d) X) := by
  unfold endRadiusSector
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  apply measurableSet_le _ measurable_const
  fun_prop

-- copy of the private fullVelocityCap in Section92ActualCoveredWord975AssemblyB
/-- The full velocity cap on the all-edge chart. -/
private def fullVelocityCap (Cv : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : source.molecule.data.incidence.Edge,
    ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv}

-- copy of the private measurableSet_fullVelocityCap in Section92ActualCoveredWord975AssemblyB
private theorem measurableSet_fullVelocityCap (Cv : ℝ) :
    MeasurableSet (fullVelocityCap (p := p) (source := source) (d := d) Cv) := by
  unfold fullVelocityCap
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  exact measurableSet_le
    ((measurable_snd.comp ((measurable_pi_apply edge).comp measurable_fst)).norm)
      measurable_const

-- copy of the private cappedRadiusPayload in Section92ActualCoveredWord975AssemblyB
/-- The radius-and-cap restricted covered weighted payload. -/
private def cappedRadiusPayload (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (Cv beta : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  (endRadiusSector X).indicator
    ((fullVelocityCap (p := p) (source := source) (d := d) Cv).indicator
      (Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta))

-- copy of the private measurable_cappedRadiusPayload in Section92ActualCoveredWord975AssemblyB
private theorem measurable_cappedRadiusPayload
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0)
      (finite := finite) (input := input) X Cv beta) := by
  unfold cappedRadiusPayload
  exact ((Section92ActualCoveredWordGaussianAmplitude.measurable_coveredWeightedPlusPayload
    p hd two f0 finite input beta q ell before highest).indicator
      (measurableSet_fullVelocityCap (p := p) Cv)).indicator (measurableSet_endRadiusSector X)

-- copy of the private cappedRadiusPayload_supported in Section92ActualCoveredWord975AssemblyB
/-- The capped payload is supported in the chart preimage of the qualified
support: it is supported in that of the covered PLUS payload. -/
private theorem cappedRadiusPayload_supported
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (nonzero : cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta raw ≠ 0) :
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm raw ∈
      input.support := by
  unfold cappedRadiusPayload at nonzero
  have capped := (Set.indicator_apply_ne_zero.mp nonzero).2
  rw [Function.mem_support] at capped
  have weighted := (Set.indicator_apply_ne_zero.mp capped).2
  rw [Function.mem_support] at weighted
  have plain : Section92ActualCoveredOriginalPlusSource.coveredPlusPayload p hd two f0 finite
      input raw ≠ 0 := by
    intro zero
    apply weighted
    simp only [Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload, zero,
      zero_mul]
  unfold Section92ActualCoveredOriginalPlusSource.coveredPlusPayload at plain
  have member := Set.mem_of_indicator_ne_zero plain
  exact member

-- copy of the private measurable_graphTest_jointB in Section92ActualCoveredWord975AssemblyB
/-- The graph-form test of the capped payload is jointly measurable in the
selected angles and the original observable. -/
private theorem measurable_graphTest_jointB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux p.epsilon
          (point.2.2.2 atom, (input.presentations atom).incomingPhasePair point.2.2.1)) *
        if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d point.1,
            point.2.2) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0) (finite := finite)
            (input := input) X Cv beta point.2.2 else 0) := by
  have graph : MeasurableSet {point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) |
      (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d point.1, point.2.2) ∈
        wordReadbackGraphB output leaf select noTwo choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraphB output leaf select noTwo choices orientations
      input.presentations).preimage
        (((measurable_parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d).comp
          measurable_fst).prodMk measurable_snd.snd)
  have payload := (measurable_cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0)
    (finite := finite) (input := input) X Cv beta q ell before highest).comp
    ((measurable_snd.snd) : Measurable (fun point :
      AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      point.2.2))
  have test : Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d point.1,
          point.2.2) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations then
        cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0) (finite := finite)
          (input := input) X Cv beta point.2.2 else 0) :=
    payload.ite graph measurable_const
  exact ((measurable_incomingFluxProduct (sourceSelectedAtomsB output leaf select noTwo)
    input.presentations p.epsilon).comp measurable_snd.snd).mul test

-- copy of the private measurable_task1Test_jointB in Section92ActualCoveredWord975AssemblyB
/-- The radius-restricted original sector test of one lattice cell is
jointly measurable in the selected angles and the original observable. -/
private theorem measurable_task1Test_jointB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(point.2.2.1 edge.1).2‖ ≤ X edge then
        Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output leaf
          select noTwo choices orientations point.1 beta alpha Cv point.2 else 0) := by
  have graph : MeasurableSet {point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) |
      (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d point.1, point.2.2) ∈
        wordReadbackGraphB output leaf select noTwo choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraphB output leaf select noTwo choices orientations
      input.presentations).preimage
        (((measurable_parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d).comp
          measurable_fst).prodMk measurable_snd.snd)
  have payload := (Section92ActualCoveredWordGaussianAmplitude.measurable_coveredWeightedPlusPayload
    p hd two f0 finite input beta q ell before highest).comp
    ((measurable_snd.snd) : Measurable (fun point :
        AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      point.2.2))
  have cap : MeasurableSet {point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) |
      point.2.2 ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∩
        fullVelocityCap (p := p) (source := source) (d := d) Cv} :=
    ((Section92ActualCoveredOriginalPlusSpatialBox.measurableSet_plusBottomCellSector
      input alpha).inter (measurableSet_fullVelocityCap (p := p) Cv)).preimage measurable_snd.snd
  have test : Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
      (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d point.1,
          point.2.2) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations then
        (Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∩
          fullVelocityCap (p := p) (source := source) (d := d) Cv).indicator
          (Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0
            finite input beta) point.2.2 else 0) :=
    (payload.indicator cap).ite graph measurable_const
  have whole := ((measurable_incomingFluxProduct (sourceSelectedAtomsB output leaf select noTwo)
    input.presentations p.epsilon).comp measurable_snd.snd).mul test
  exact whole.ite ((measurableSet_endRadiusSector X).preimage measurable_snd.snd) measurable_const

-- copy of the private cappedRadiusPayload_eval in Section92ActualCoveredWord975AssemblyB
/-- The capped payload evaluates to the plain weighted payload on the
radius-and-cap sector. -/
private theorem cappedRadiusPayload_eval
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (radius : ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge)
    (cap : ∀ edge : source.molecule.data.incidence.Edge,
      ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) :
    cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta raw =
      Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta raw := by
  unfold cappedRadiusPayload
  rw [Set.indicator_of_mem (s := endRadiusSector (source := source) (d := d) X) radius,
    Set.indicator_of_mem (s := fullVelocityCap (p := p) (source := source) (d := d) Cv) cap]

-- copy of the private sectorOriginalTest_evalB in Section92ActualCoveredWord975AssemblyB
/-- One radius-restricted original sector test evaluates at a covered
lattice cell on the word graph. -/
private theorem sectorOriginalTest_evalB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (Cv beta : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations)
    (cell : obs.2 ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∩
      fullVelocityCap (p := p) (source := source) (d := d) Cv) :
    Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output leaf
      select noTwo choices orientations theta beta alpha Cv obs =
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo, definition73IncomingFlux p.epsilon
        (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
      Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta obs.2 := by
  unfold Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB
  rw [ite_eq_left graph]
  show (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo, definition73IncomingFlux p.epsilon
      (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
    (Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∩
      fullVelocityCap (p := p) (source := source) (d := d) Cv).indicator
      (Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload p hd two f0 finite
        input beta) obs.2 = _
  rw [Set.indicator_of_mem cell]

-- copy of the private cappedRadiusPayload_zero_of_notCap in Section92ActualCoveredWord975AssemblyB
/-- The capped payload vanishes off the cap sector. -/
private theorem cappedRadiusPayload_zero_of_notCap
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (cap : ¬ ∀ edge : source.molecule.data.incidence.Edge,
      ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) :
    cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta raw = 0 := by
  unfold cappedRadiusPayload
  rw [Set.indicator_apply, Set.indicator_of_notMem
    (s := fullVelocityCap (p := p) (source := source) (d := d) Cv) cap]
  simp

-- copy of the private cappedRadiusPayload_zero_of_notRadius in
-- Section92ActualCoveredWord975AssemblyB
/-- The capped payload vanishes off the radius sector. -/
private theorem cappedRadiusPayload_zero_of_notRadius
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (raw : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (radius : ¬ ∀ edge : ↥source.molecule.data.incidence.endEdges,
      ‖(raw.1 edge.1).2‖ ≤ X edge) :
    cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta raw = 0 := by
  unfold cappedRadiusPayload
  rw [Set.indicator_of_notMem (s := endRadiusSector (source := source) (d := d) X) radius]

-- copy of the private graphTest_le_tsum_task1Test_posB in Section92ActualCoveredWord975AssemblyB
/-- The positive branch of the lattice cover: at a covered cell on the
word graph, the graph-form capped test is bounded by the witness cell's
radius-restricted original sector test summed over the lattice. -/
private theorem graphTest_le_tsum_task1Test_posB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (radius : ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations)
    (cap : ∀ edge : source.molecule.data.incidence.Edge,
      ‖(obs.2.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) :
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output
            leaf select noTwo choices orientations theta beta alpha Cv obs else 0 := by
  obtain ⟨alpha, inside⟩ :=
    Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector_cover input obs.2
  have cell : obs.2 ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector
      input alpha ∩ fullVelocityCap (p := p) (source := source) (d := d) Cv := ⟨inside, cap⟩
  rw [ite_eq_left graph, cappedRadiusPayload_eval (input := input) p hd two f0 finite X Cv beta obs.2
    radius cap]
  exact (le_of_eq (sectorOriginalTest_evalB p hd two f0 finite output leaf select noTwo choices
    orientations theta Cv beta alpha obs graph cell).symm).trans
    ((le_of_eq (ite_eq_left radius).symm).trans (ENNReal.le_tsum
      (f := fun alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ) =>
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output
            leaf select noTwo choices orientations theta beta alpha Cv obs else 0) alpha))

-- copy of the private graphTest_le_tsum_task1Test_zero_of_notCapB in
-- Section92ActualCoveredWord975AssemblyB
/-- The outside-cap branch of the lattice cover: on the graph but beyond the
velocity cap, the capped payload vanishes. -/
private theorem graphTest_le_tsum_task1Test_zero_of_notCapB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
      wordReadbackGraphB output leaf select noTwo choices orientations input.presentations)
    (notCap : ¬ ∀ edge : source.molecule.data.incidence.Edge,
      ‖(obs.2.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) :
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output
            leaf select noTwo choices orientations theta beta alpha Cv obs else 0 := by
  rw [ite_eq_left graph, cappedRadiusPayload_zero_of_notCap (input := input) p hd two f0 finite
      X Cv beta obs.2 notCap, mul_zero]
  exact bot_le

-- copy of the private graphTest_le_tsum_task1Test_zero_of_notGraphB in
-- Section92ActualCoveredWord975AssemblyB
/-- The off-graph branch of the lattice cover: the capped test vanishes. -/
private theorem graphTest_le_tsum_task1Test_zero_of_notGraphB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (notGraph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
      obs.2) ∉ wordReadbackGraphB output leaf select noTwo choices orientations
        input.presentations) :
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output
            leaf select noTwo choices orientations theta beta alpha Cv obs else 0 := by
  rw [ite_eq_right notGraph, mul_zero]
  exact bot_le

-- copy of the private graphTest_le_tsum_task1Test_zero_of_notRadiusB in
-- Section92ActualCoveredWord975AssemblyB
/-- The outside-radius branch of the lattice cover: the capped payload
indicator vanishes and both summands of the graph factor are zero. -/
private theorem graphTest_le_tsum_task1Test_zero_of_notRadiusB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (notRadius : ¬ ∀ edge : ↥source.molecule.data.incidence.endEdges,
      ‖(obs.2.1 edge.1).2‖ ≤ X edge) :
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          cappedRadiusPayload (input := input) p hd two f0 finite X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output
            leaf select noTwo choices orientations theta beta alpha Cv obs else 0 := by
  rw [cappedRadiusPayload_zero_of_notRadius (input := input) p hd two f0 finite X Cv beta
      obs.2 notRadius]
  by_cases graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
      obs.2) ∈ wordReadbackGraphB output leaf select noTwo choices orientations
        input.presentations
  · rw [ite_eq_left graph, mul_zero]
    exact bot_le
  · rw [ite_eq_right graph, mul_zero]
    exact bot_le

-- copy of the private graphTest_le_tsum_task1TestB in Section92ActualCoveredWord975AssemblyB
/-- The graph-form capped test is pointwise bounded by the lattice cell
family of radius-restricted original sector tests, via the sector cover. -/
private theorem graphTest_le_tsum_task1TestB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) (Cv beta : ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    (∏ atom ∈ sourceSelectedAtomsB output leaf select noTwo,
        definition73IncomingFlux p.epsilon
          (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        (if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, obs.2) ∈
            wordReadbackGraphB output leaf select noTwo choices orientations
              input.presentations then
          cappedRadiusPayload (p := p) (hd := hd) (two := two) (f0 := f0) (finite := finite)
            (input := input) X Cv beta obs.2 else 0) ≤
      ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
          Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p hd two f0 finite output
            leaf select noTwo choices orientations theta beta alpha Cv obs else 0 := by
  by_cases radius : ∀ edge : ↥source.molecule.data.incidence.endEdges,
      ‖(obs.2.1 edge.1).2‖ ≤ X edge
  · by_cases graph : (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
        obs.2) ∈ wordReadbackGraphB output leaf select noTwo choices orientations
          input.presentations
    · by_cases cap : ∀ edge : source.molecule.data.incidence.Edge,
        ‖(obs.2.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv
      · exact graphTest_le_tsum_task1Test_posB p hd two f0 finite output leaf select noTwo
          choices orientations theta X Cv beta obs radius graph cap
      · exact graphTest_le_tsum_task1Test_zero_of_notCapB p hd two f0 finite output leaf select
          noTwo choices orientations theta X Cv beta obs graph cap
    · exact graphTest_le_tsum_task1Test_zero_of_notGraphB p hd two f0 finite output leaf select
        noTwo choices orientations theta X Cv beta obs graph
  · exact graphTest_le_tsum_task1Test_zero_of_notRadiusB p hd two f0 finite output leaf select
      noTwo choices orientations theta X Cv beta obs radius

/-! ### The assembly -/

/-- **The (9.75) word-rate assembly on the capped sector from LINK-WEIGHTED
word-sector bounds at incoming-witness choices, for every output.** The statement
of `Section92ActualLinkWeighted975AssemblyB.exists_actual_word_975_capped_assembly_of_weighted_sectorB`
with its per-leaf sector hypothesis required only at choices and orientations
satisfying `IncomingWitnessB`: one epsilon threshold is chosen before all
parameters, sources and physical times (it contains the Case 3 threshold); the
SAME full-speed `B` pays every omitted clock domain once. For every output, every
per-leaf selection and `noTwo`, under (9.23) on GAIN's goodness restriction, and
for every per-leaf finite set `A leaf` of links and finite constant `Csec leaf`
with the word-sector bound of the link-weighted test
`sourceLinkWeightB input (A leaf) · sectorSpeedGaussianTestB` at every lattice
label, witness choice and orientation, schedule and angle (hypotheses introduced
after the solution bound, so `epsilon0` and `B` precede them), the normalized
original integral of the radius-and-cap restricted covered payload is bounded by
the literal leaf sum of the same-radius lattice outer bounds of the extended
refined co-spines, with the leaf constant `Csec leaf` literally.

The proof is the published one with the outer bound
`exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorW`: the
per-leaf sector bound enters only through that outer bound, which is applied only
at the geometry `geometry leaf`, `orientations leaf` of `wordReorderGraphB`,
together with its incoming-pair readback `incoming leaf`.

The Gaussian parameter: `gamma` (with `gammaPositive`, `gammaUpper`,
`gammaReserve`) is the clock-payment parameter of Proposition 9.8 (locked
p. 90), read through the weighted outer bound. The extended fold's Gaussian
parameter and the links' near-event gains enter only through `Csec`. -/
theorem exists_actual_word_975_capped_assembly_of_weighted_sectorW
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * (Gamma : ℝ))
                 Real.exp (64 * A ^ 3) * c) * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  ((max (max 0 Cv + 2)
                    (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)) *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : PerLeafCore constants input) (select : Leaf output.word → ℕ → Bool)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau →
        ∀ (q : TimeDependentDensity d) (ell : ℕ),
          ActualCoveredProposition61Before p dimension two f0 finite beta q ell →
          source.molecule.data.layers.bounds.ellHi ≤ ell →
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (A : Leaf output.word → Finset source.molecule.data.incidence.Link)
          (Csec : Leaf output.word → ℝ≥0∞), (∀ leaf, Csec leaf ≠ ⊤) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf (select leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf (select leaf) noTwo).2 choices
              orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d),
            wordPairingB output leaf (select leaf) noTwo choices schedule input.presentations theta
              (fun obs => sourceLinkWeightB input (A leaf) obs.2 *
                Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p dimension two
                  f0 finite output leaf (select leaf) noTwo choices orientations theta beta Bq
                    alpha Cv obs) ≤ Csec leaf) →
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0)
                  (finite := finite) (input := input) X Cv beta state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon) ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal B * Csec leaf *
              ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                    source.molecule.data.incidence.atomCount *
                  |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                    ((Finset.univ \ selectedTerminalComponentsB
                      (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ)) *
                  ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                collisionSphereMeasure d)) Set.univ := by
  obtain ⟨epsilon0, positive, payments⟩ :=
    exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorW
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨min epsilon0 (nonserialThreshold d), lt_min positive (nonserialThreshold_pos d), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  have smallOuter : p.epsilon ≤ epsilon0 := small.trans (min_le_left _ _)
  have smallNonserial : p.epsilon ≤ nonserialThreshold d := small.trans (min_le_right _ _)
  obtain ⟨B, bOne, clocks, perLeaf⟩ := payments p dimensionEq layersEq GammaEq smallOuter
    two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative solutionBound A Csec finiteSec sector
  -- The same-radius lattice outer bound of every leaf with the leaf constant `Csec leaf`, from the
  -- weighted outer integral with the leaf's links `A leaf`.
  have outer := fun leaf : Leaf output.word =>
    perLeaf output leaf (select leaf) noTwo tau_same q ell before highest T horizon Bq
      BqNonnegative solutionBound (A leaf) (Csec leaf) (finiteSec leaf) (sector leaf)
  intro sourceSchedule X one
  obtain ⟨geometry, orientations, incoming, law⟩ :=
    wordReorderGraphB output select noTwo p.epsilon_positive smallNonserial
  have measurablePayload := measurable_cappedRadiusPayload (p := p) (hd := dimension)
    (two := two) (f0 := f0) (finite := finite) (input := input) X Cv beta q ell before highest
  -- (9.23) on the leaf cells for the capped payload.
  have separatedCell := thirtyThreeBSeparatedOnCell_of_supported output sourceSchedule
    input.presentations
    (cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0) (finite := finite)
      (input := input) X Cv beta) measurablePayload
    (cappedRadiusPayload_supported p dimension two f0 finite X Cv beta) separated
  have bound975 := law sourceSchedule input.presentations
    (cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0) (finite := finite)
      (input := input) X Cv beta) measurablePayload separatedCell
  refine bound975.trans ?_
  apply Finset.sum_le_sum
  intro leaf _
  have convert : (∫⁻ omega, ∫⁻ time, ∫⁻ velocity,
      wordPairingB output leaf (select leaf) noTwo (geometry leaf) sourceSchedule
        input.presentations
        ((terminalCoordinatesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal))))
        (fun obs => (∏ atom ∈ sourceSelectedAtomsB output leaf (select leaf) noTwo,
            definition73IncomingFlux p.epsilon
              (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
          if (parameterProjectionB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d
              ((terminalCoordinatesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d).symm
                (fun terminal => (time terminal, (omega terminal, velocity terminal)))),
              obs.2) ∈
            wordReadbackGraphB output leaf (select leaf) noTwo (geometry leaf) (orientations leaf)
              input.presentations
          then cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0)
            (finite := finite) (input := input) X Cv beta obs.2 else 0)
      ∂Measure.pi (fun _ : ↥(selectedTerminalComponentsB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2) => (volume : Measure (Velocity d)))
      ∂Measure.pi (fun _ : ↥(selectedTerminalComponentsB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2) => (volume : Measure ℝ))
      ∂Measure.pi (fun _ : ↥(selectedTerminalComponentsB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
        HardSphere.collisionSphereMeasure d)) =
    ∫⁻ theta, wordPairingB output leaf (select leaf) noTwo (geometry leaf) sourceSchedule
      input.presentations theta
      (fun obs => (∏ atom ∈ sourceSelectedAtomsB output leaf (select leaf) noTwo,
          definition73IncomingFlux p.epsilon
            (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        if (parameterProjectionB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d theta,
            obs.2) ∈
          wordReadbackGraphB output leaf (select leaf) noTwo (geometry leaf) (orientations leaf)
            input.presentations
        then cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0)
          (finite := finite) (input := input) X Cv beta obs.2 else 0)
      ∂selectedAngleMeasureB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d := by
    let F := fun theta => wordPairingB output leaf (select leaf) noTwo (geometry leaf)
      sourceSchedule input.presentations theta
      (fun obs => (∏ atom ∈ sourceSelectedAtomsB output leaf (select leaf) noTwo,
          definition73IncomingFlux p.epsilon
            (obs.2.2 atom, (input.presentations atom).incomingPhasePair obs.2.1)) *
        if (parameterProjectionB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d theta,
            obs.2) ∈
          wordReadbackGraphB output leaf (select leaf) noTwo (geometry leaf) (orientations leaf)
            input.presentations
        then cappedRadiusPayload (p := p) (hd := dimension) (two := two) (f0 := f0)
          (finite := finite) (input := input) X Cv beta obs.2 else 0)
    have FMeasurable : Measurable F := measurable_wordPairingB output leaf (select leaf) noTwo
      (geometry leaf) sourceSchedule input.presentations
      (measurable_graphTest_jointB p dimension two f0 finite output leaf (select leaf) noTwo
        (geometry leaf) (orientations leaf) X Cv beta q ell before highest)
    rw [lintegral_selectedAngleMeasure_eq_terminalB
      (outputCoSpineBCore output leaf (select leaf) noTwo).2 d F]
    exact (lintegral_pi_angularMeasure ↥(selectedTerminalComponentsB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2) d
      (fun slots => F ((terminalCoordinatesB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2 d).symm slots))
      (FMeasurable.comp (terminalCoordinatesB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2 d).symm.measurable)).symm
  rw [convert]
  have perAlpha := fun alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ) =>
    measurable_wordPairingB output leaf (select leaf) noTwo (geometry leaf) sourceSchedule
      input.presentations
      (measurable_task1Test_jointB p dimension two f0 finite output leaf (select leaf) noTwo
        (geometry leaf) (orientations leaf) X Cv beta alpha q ell before highest)
  have perAlphaTest : ∀ alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
      ∀ theta : AnglesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d,
        Measurable (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
            source.molecule.data.incidence =>
          if ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(obs.2.1 edge.1).2‖ ≤ X edge then
            Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p dimension two f0 finite
              output leaf (select leaf) noTwo (geometry leaf) (orientations leaf) theta beta alpha
              Cv obs else 0) :=
    fun alpha theta =>
      ((Section92ActualCoveredWordSpeedGaussianB.measurable_sector_testsB p dimension two f0
        finite output leaf (select leaf) noTwo (geometry leaf) (orientations leaf) theta beta Bq
          alpha Cv q ell before highest).1).ite
        ((measurableSet_endRadiusSector X).preimage measurable_snd) measurable_const
  calc
    _ ≤ ∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
        ∫⁻ theta, wordPairingB output leaf (select leaf) noTwo (geometry leaf) sourceSchedule
          input.presentations theta
          (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
              ‖(obs.2.1 edge.1).2‖ ≤ X edge then
            Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p dimension two f0 finite
              output leaf (select leaf) noTwo (geometry leaf) (orientations leaf) theta beta alpha
              Cv obs else 0)
          ∂selectedAngleMeasureB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d := by
      rw [← lintegral_tsum (fun alpha => (perAlpha alpha).aemeasurable)]
      apply lintegral_mono
      intro theta
      exact (wordPairing_monoB output leaf (select leaf) noTwo (geometry leaf) sourceSchedule
        input.presentations theta
        ((measurable_graphTest_jointB p dimension two f0 finite output leaf (select leaf) noTwo
          (geometry leaf) (orientations leaf) X Cv beta q ell before highest).comp
          (measurable_const.prodMk measurable_id))
        (Measurable.tsum fun alpha => perAlphaTest alpha theta)
        (fun obs => graphTest_le_tsum_task1TestB p dimension two f0 finite output leaf
          (select leaf) noTwo (geometry leaf) (orientations leaf) theta X Cv beta obs)).trans_eq
        (wordPairing_tsumB p output leaf (select leaf) noTwo (geometry leaf) sourceSchedule theta
          (fun alpha obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
              ‖(obs.2.1 edge.1).2‖ ≤ X edge then
            Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB p dimension two f0 finite
              output leaf (select leaf) noTwo (geometry leaf) (orientations leaf) theta beta alpha
              Cv obs else 0)
          (fun alpha => perAlphaTest alpha theta))
    _ ≤ ENNReal.ofReal B * Csec leaf *
        ENNReal.ofReal
          (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
            |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
              ((Finset.univ \ selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ)) *
            ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
        volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
          input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
        (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
          (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
          collisionSphereMeasure d)) Set.univ :=
      outer leaf (geometry leaf) (orientations leaf) (incoming leaf) sourceSchedule X one

end Assembly

end AssemblyW

/-! ## The weighted word sector at incoming-witness choices -/

section SectorW

open ProbabilityTheory BlueprintActualCoveredNativeLayerRecursion
open RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB IncomingWitnessB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualOriginalPrefixTransitionReadbackB Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalPrefixJointB2 Section92ActualSelectedAtomsB
open Section92ActualWordPairingB Section92ActualCanonicalCThreeNativeEventB
open Section92ActualEventFoldB Section92ActualEventSectorB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB Section92ActualLinkWeightedPaymentB
open Section92ActualLinkAssignmentB Section92ActualLinkWeightedTerminalB
open Section92ActualLinkEmptyLedgerB

section Sector

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The weighted extended word sector for node costs and a terminal cost, at
incoming-witness choices.** The statement of
`Section92ActualLinkWeightedSectorB.actual_word_sector_le_weighted_terminal_costB`
with the weighted node transfers, from `weight j` to `weight (j + 1)` with costs
`cost j`, and the weighted terminal transfer of cost `t` with terminal factor `T`
required only at choices and orientations satisfying `IncomingWitnessB`, and the
conclusion at those choices: with an initial weight at most one, they bound the
remaining operator of the fold's Gaussian test times `weight N · T` by the restored
source constant times the node costs times `t`. The proof is the published one,
which applies the transfers only at the choices and orientations of the
conclusion. -/
theorem actual_word_sector_le_weighted_terminal_costW
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta : ℝ) (betaNonnegative : 0 ≤ beta) (gamma : ℝ) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (Bq Cv : ℝ)
    (weight : ℕ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (initialOne : ∀ original, weight 0 original ≤ 1)
    (cost : ℕ → ℝ≥0∞)
    (transfer : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
      IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
      ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
        (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv (weight n) (weight (n + 1)) n
        more (cost n))
    (terminalFactor : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (t : ℝ≥0∞)
    (terminal : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
      IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
      ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq gamma q ell before highest alpha Cv
        (weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1))
        terminalFactor t) :
    ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
      IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
      ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
          (targetFullCore output leaf) d p.epsilon theta
          (fun obs => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta beta Bq alpha Cv obs.2 *
              (weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1) obs.2 *
                terminalFactor obs.2)) ≤
        ENNReal.ofReal (source.gain.factor d p.epsilon *
            (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
          (∏ j ∈ Finset.range ((refinePlanB select (outputMolecule output.word leaf)).length - 1),
            cost j) * t := by
  intro alpha choices orientations incoming schedule theta
  let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
  have guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 := by
    dsimp only [n]; omega
  let C₀ := ENNReal.ofReal (source.gain.factor d p.epsilon *
    (Bq + 1) ^ source.molecule.data.incidence.lineCount)
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  -- The actual masked restored source starts the weighted fold.
  have initial : GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta beta q ell before highest 0
      (Or.inr rfl)).1 gamma (fun original => G original * weight 0 original) C₀ := by
    refine ⟨ENNReal.ofReal_ne_top, ?_⟩
    intro scalar state
    change G state * weight 0 state ≤ _
    have restored := (actual_restored_initial_gaussian_inventoryB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta beta Bq gamma betaNonnegative
        gammaUpper alpha Cv q ell before highest state).1
    rw [(actual_build_prefix_zeroB output leaf select noTwo).2 d state] at restored
    exact (mul_le_of_le_one_right' (initialOne state)).trans
      (by simpa only [G, C₀] using restored)
  -- The weighted node transfers at the witness choices fold it to the terminal index; the
  -- terminal transfer at the same choices closes it.
  have inventory := gaussian_inventory_of_weighted_transfersB p hd two f0 finite output leaf
    select noTwo choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv
      weight cost (transfer alpha choices orientations incoming schedule theta) C₀ initial n guard
  have final := terminal alpha choices orientations incoming schedule theta
    (C₀ * ∏ j ∈ Finset.range n, cost j) inventory
  have identity := covered_speed_gaussian_actual_terminal_integralB p hd two f0 finite
    output leaf select noTwo choices orientations schedule theta beta Bq q ell before highest
      alpha Cv (fun _ original => weight n original * terminalFactor original)
  change unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
    (targetFullCore output leaf) d p.epsilon theta
      (fun obs => G obs.2 * (weight n obs.2 * terminalFactor obs.2)) ≤ _
  rw [identity]
  refine final.trans_eq ?_
  rw [mul_comm]

/-- **The weighted sector bound of a leaf for a multi-link assignment, at
incoming-witness choices.** The statement of
`Section92ActualLinkEmptyLedgerB.wordPairing_multiLink_weighted_le_terminal_costB`
with the node and terminal transfers required only at choices and orientations
satisfying `IncomingWitnessB`, and the conclusion at those choices: the word
pairing of `sourceLinkWeightB input a.links · sectorSpeedGaussianTestB` is at most
`ofReal (gain · (Bq + 1) ^ lineCount) · ∏ cost · t`. -/
theorem wordPairing_multiLink_weighted_le_terminal_costW
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta : ℝ) (betaNonnegative : 0 ≤ beta) (gamma : ℝ) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (Bq Cv : ℝ) (a : MultiLinkAssignmentB output leaf select)
    (cost : ℕ → ℝ≥0∞)
    (transfer : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
      IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
      ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
        (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv (a.weight n) (a.weight (n + 1))
        n more (cost n))
    (t : ℝ≥0∞)
    (terminal : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
      IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
      ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      PrefixTerminalWeightedTransferB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq gamma q ell before highest alpha Cv
        (a.weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1))
        a.terminalFactor t) :
    ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
      IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
      ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      wordPairingB output leaf select noTwo choices schedule input.presentations theta
          (fun obs => sourceLinkWeightB input a.links obs.2 *
            Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
              p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq
                alpha Cv obs) ≤
        ENNReal.ofReal (source.gain.factor d p.epsilon *
            (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
          (∏ j ∈ Finset.range ((refinePlanB select (outputMolecule output.word leaf)).length - 1),
            cost j) * t := by
  intro alpha choices orientations incoming schedule theta
  rw [wordPairing_link_weighted_eq_unweightedB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta Bq alpha Cv q ell before highest a.links]
  have same : (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence =>
      coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq alpha Cv obs.2 *
        sourceLinkWeightB input a.links (ActualODeletionContactReconstruction.prefixContactExpansion
          (output.word.trace leaf.1) input.presentations p.epsilon obs.2)) =
      (fun obs => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
          noTwo choices orientations schedule theta beta Bq alpha Cv obs.2 *
        (a.weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1) obs.2 *
          a.terminalFactor obs.2)) := by
    funext obs
    by_cases zero : coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta Bq alpha Cv obs.2 = 0
    · rw [zero, zero_mul, zero_mul]
    · rw [sourceLinkWeightB_restored_eq_multiB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq alpha Cv q ell before highest a obs.2 zero]
  rw [same]
  exact actual_word_sector_le_weighted_terminal_costW p hd two f0 finite output leaf select noTwo
    beta betaNonnegative gamma gammaUpper q ell before highest Bq Cv a.weight
    (fun original => (congrFun a.weight_zero original).le) cost transfer a.terminalFactor t
    terminal alpha choices orientations incoming schedule theta

end Sector

end SectorW

/-! ## The per-leaf (9.81) bounds at incoming-witness choices -/

section PerLeafW

open ProbabilityTheory BlueprintActualCoveredNativeLayerRecursion
open RawIncidence
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB IncomingWitnessB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2
open Section92ActualWordPairingB
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB Section92ActualLinkWeightedPaymentB
open Section92ActualLinkAssignmentB Section92ActualLinkWeightedTerminalB
open Section92ActualLinkWeightedSectorB Section92ActualLinkEmptyLedgerB

section PerLeaf

variable {d : ℕ}

/-- **The per-leaf (9.81) assembly from a sector bound at incoming-witness choices
and a sector-constant bound.** The statement of
`Section92ActualLinkEmptyLedgerB.exists_actual_word_981_capped_per_leaf_of_sectorB`
with its per-leaf sector bound required only at choices and orientations satisfying
`IncomingWitnessB`: per leaf a link set `A leaf` and a constant `Csec leaf` bounding
the word pairing of the link-weighted Gaussian test at witness choices, with
`Csec leaf ≤ ((Bq+1)^2)^m |log ε|^(Ks(#good+ρ)) ε^(ex leaf)`; then the
normalized original integral of the radius-and-cap restricted covered payload is
at most the sum over the leaves of
`|log ε|^(ledgerLogExponentB … Ks (ρ + #good)) ε^(ex leaf) (C Δ)^m ∏ X_e^d`. The
proof is the published one with
`exists_actual_word_975_capped_assembly_of_weighted_sectorW`. -/
theorem exists_actual_word_981_capped_per_leaf_of_sectorW
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) (C954 : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (_before : ActualCoveredProposition61Before p dimension two f0 finite beta q ell)
          (_highest : source.molecule.data.layers.bounds.ellHi ≤ ell),
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (Ks : ℝ) (A : Leaf output.word → Finset source.molecule.data.incidence.Link)
          (Csec : Leaf output.word → ℝ≥0∞) (ex : Leaf output.word → ℝ),
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf
                (normalThreeSelectCore output leaf) noTwo).2 d),
            wordPairingB output leaf (normalThreeSelectCore output leaf) noTwo choices schedule
                input.presentations theta
              (fun obs => sourceLinkWeightB input (A leaf) obs.2 *
                Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p dimension two
                  f0 finite output leaf (normalThreeSelectCore output leaf) noTwo choices
                  orientations theta beta Bq alpha Cv obs) ≤ Csec leaf) →
          (∀ leaf : Leaf output.word, Csec leaf ≤ ENNReal.ofReal
            (((Bq + 1) ^ 2) ^ source.molecule.data.incidence.atomCount *
              |Real.log p.epsilon| ^ (Ks * ((goodCount input output.word leaf : ℝ) +
                (source.definition71Rho : ℝ))) * p.epsilon ^ ex leaf)) →
          (∀ (leaf : Leaf output.word), Eq954LeafCountBoundCore C954 output leaf) →
          (∀ (leaf : Leaf output.word), UnselectedSourceAtomsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          (∀ (leaf : Leaf output.word), UnselectedTerminalsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayloadB p dimension two f0 finite (input := input) X Cv beta
                  state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal
              (|Real.log p.epsilon| ^ (ledgerLogExponentB d layers C954 Cv Ks *
                  ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
                p.epsilon ^ ex leaf *
                (nineEightyOneConstant d Gamma gamma Bq * (Delta.1 : ℝ)) ^
                  source.molecule.data.incidence.atomCount *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) := by
  obtain ⟨epsilon0, positive0, assembly⟩ :=
    exists_actual_word_975_capped_assembly_of_weighted_sectorW
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨min epsilon0 (Real.exp (-1)), lt_min positive0 (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  have smallAssembly : p.epsilon ≤ epsilon0 := small.trans (min_le_left _ _)
  have smallLog : p.epsilon ≤ Real.exp (-1) := small.trans (min_le_right _ _)
  have epsilonPositive : 0 < p.epsilon := p.epsilon_positive
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have logLe : Real.log p.epsilon ≤ -1 := (Real.log_le_iff_le_exp epsilonPositive).mpr smallLog
    rw [abs_of_neg (by linarith)]
    linarith
  obtain ⟨B, oneB, clocks, perOutput⟩ := assembly p dimensionEq layersEq GammaEq smallAssembly
    two f0 finite source family constants input capLayer member
  refine ⟨B, oneB, ?_⟩
  intro output noTwo separated tau_same tauRange q ell before highest T horizon Bq BqNonnegative
    solutionBound Ks A Csec ex sectors sectorConstant count954 sourceCount terminalCount
    sourceSchedule X one
  have finiteSec : ∀ leaf, Csec leaf ≠ ⊤ := fun leaf =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sectorConstant leaf)
  have bound := perOutput output (normalThreeSelectCore output) noTwo separated tau_same q ell
    before highest T horizon Bq BqNonnegative solutionBound A Csec finiteSec sectors sourceSchedule
    X one
  refine bound.trans ?_
  apply Finset.sum_le_sum
  intro leaf _
  -- The per-leaf term.
  set L := |Real.log p.epsilon| with LDef
  set m := source.molecule.data.incidence.atomCount with mDef
  set g := goodCount input output.word leaf with gDef
  set ρ := source.definition71Rho with ρDef
  set e := ex leaf with eDef
  set spine := (outputCoSpineBCore output leaf (normalThreeSelectCore output leaf) noTwo).2
    with spineDef
  set omitted := (Finset.univ : Finset source.molecule.data.incidence.Atom) \
    Section92ActualSelectedAtomsB.sourceSelectedAtomsB output leaf
      (normalThreeSelectCore output leaf) noTwo with omittedDef
  set u := (Finset.univ \ Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card
    with uDef
  set P := ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d with PDef
  set σ' := max 1 (HardSphere.collisionSphereMeasure d Set.univ).toReal with σDef
  set KB := clockLogExponent d layers Cv with KBDef
  set a := 1 + 8 * (d : ℝ) * max 0 Cv with aDef
  set cc := clockConstant Gamma gamma with ccDef
  set c₃ := (6 * Real.exp (2 * Real.pi)) ^ (5 * d) with c₃Def
  set Δ := (Delta.1 : ℝ) with ΔDef
  have LPositive : 0 < L := zero_lt_one.trans_le logOne
  have ΔNonnegative : 0 ≤ Δ := NNReal.coe_nonneg _
  have ccNonnegative : 0 ≤ cc := clockConstant_nonneg Gamma gamma
  have KBNonnegative : 0 ≤ KB := clockLogExponent_nonneg d layers Cv
  have aNonnegative : 0 ≤ a := by
    have : 0 ≤ max 0 Cv := le_max_left 0 Cv
    have dNonnegative : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    positivity
  have σOne : 1 ≤ σ' := le_max_left _ _
  have c₃Nonnegative : 0 ≤ c₃ := pow_nonneg (by positivity) _
  have PNonnegative : 0 ≤ P :=
    Finset.prod_nonneg fun edge _ => pow_nonneg (zero_le_one.trans (one edge)) d
  have epsilonPowerNonnegative : 0 ≤ p.epsilon ^ e := Real.rpow_nonneg epsilonPositive.le e
  have AbNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ m := pow_nonneg (pow_nonneg (by linarith) 2) m
  -- The clock payment of Proposition 9.8.
  have tauLe : input.tau.1 ≤ Delta.1 := by rw [tau_same]; exact tauRange
  have clock := clocks input.tau tauLe omitted
  -- The collision sphere mass of the selected terminals.
  have selectedCard :
      (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card ≤ m := by
    rw [Section92ActualSelectedAtomsB.card_selectedTerminalComponentsB,
      ← Section92ActualSelectedAtomsB.card_selectedAtomsB]
    have mapped : (Section92ActualSelectedAtomsB.sourceSelectedAtomsB output leaf
        (normalThreeSelectCore output leaf) noTwo).card =
        (Section92ActualSelectedAtomsB.selectedAtomsB spine).card := Finset.card_map _
    rw [← mapped]
    calc
      _ ≤ (Finset.univ : Finset source.molecule.data.incidence.Atom).card := Finset.card_le_univ _
      _ = m := by simp [mDef]
  have sphere : (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB
      spine) => HardSphere.collisionSphereMeasure d)) Set.univ ≤ ENNReal.ofReal (σ' ^ m) := by
    rw [Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have sphereLe : HardSphere.collisionSphereMeasure d Set.univ ≤ ENNReal.ofReal σ' := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (HardSphere.collisionSphereMeasure d) Set.univ)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have oneLe : 1 ≤ ENNReal.ofReal σ' := ENNReal.one_le_ofReal.mpr σOne
    calc
      HardSphere.collisionSphereMeasure d Set.univ ^
          (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card ≤
          ENNReal.ofReal σ' ^
            (Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine).card :=
        pow_le_pow_left₀ zero_le sphereLe _
      _ ≤ ENNReal.ofReal σ' ^ m := pow_le_pow_right₀ oneLe selectedCard
      _ = ENNReal.ofReal (σ' ^ m) := (ENNReal.ofReal_pow (zero_le_one.trans σOne) m).symm
  -- The (9.54) counts of the clock and end-radius exponents.
  have counts := count954 leaf
  have omittedCount : (omitted.card : ℝ) ≤ 3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ)) := by
    have natural : omitted.card ≤ 3 * C954 * (g + ρ) := by
      have bound := sourceCount leaf
      have head := counts.notNormalThree_le
      have deleted := counts.deleted_le
      calc
        omitted.card ≤ 2 * notNormalThreeCountCore output leaf + leafDeletedCountCore output leaf :=
          bound
        _ ≤ 2 * (C954 * (g + ρ)) + C954 * (g + ρ) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 head) deleted
        _ = 3 * C954 * (g + ρ) := by ring
    exact_mod_cast natural
  have terminalCountReal : (u : ℝ) ≤ 3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ)) := by
    have natural : u ≤ 3 * C954 * (g + ρ) := by
      have bound := terminalCount leaf
      have head := counts.notNormalThree_le
      have empty := counts.emptyEnd_le
      calc
        u ≤ 2 * notNormalThreeCountCore output leaf +
            GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := bound
        _ ≤ 2 * (C954 * (g + ρ)) + C954 * (g + ρ) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 head) empty
        _ = 3 * C954 * (g + ρ) := by ring
    exact_mod_cast natural
  have exponentBound : KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
      a * (u : ℝ) ≤ ledgerLogExponentB d layers C954 Cv Ks * ((ρ : ℝ) + (g : ℝ)) := by
    have gNonnegative : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have h1 : KB * (omitted.card : ℝ) ≤ KB * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left omittedCount KBNonnegative
    have h2 : a * (u : ℝ) ≤ a * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) :=
      mul_le_mul_of_nonneg_left terminalCountReal aNonnegative
    have h3 : KB * (ρ : ℝ) ≤ KB * ((g : ℝ) + (ρ : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) KBNonnegative
    calc
      KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) + a * (u : ℝ) =
          KB * (ρ : ℝ) + KB * (omitted.card : ℝ) + Ks * ((g : ℝ) + (ρ : ℝ)) + a * (u : ℝ) := by
        ring
      _ ≤ KB * ((g : ℝ) + (ρ : ℝ)) + KB * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) +
          Ks * ((g : ℝ) + (ρ : ℝ)) + a * (3 * (C954 : ℝ) * ((g : ℝ) + (ρ : ℝ))) := by
        linarith
      _ = ledgerLogExponentB d layers C954 Cv Ks * ((ρ : ℝ) + (g : ℝ)) := by
        simp only [ledgerLogExponentB, ← KBDef, ← aDef]
        ring
  -- Assembly of the four factors.
  have clockNonnegative : 0 ≤ (cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) :=
    mul_nonneg (pow_nonneg (mul_nonneg ccNonnegative ΔNonnegative) m)
      (Real.rpow_nonneg LPositive.le _)
  have sectorNonnegative : 0 ≤ ((Bq + 1) ^ 2) ^ m *
      L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e :=
    mul_nonneg (mul_nonneg AbNonnegative (Real.rpow_nonneg LPositive.le _))
      epsilonPowerNonnegative
  have radiusNonnegative : 0 ≤ c₃ ^ m * L ^ (a * (u : ℝ)) * P :=
    mul_nonneg (mul_nonneg (pow_nonneg c₃Nonnegative m) (Real.rpow_nonneg LPositive.le _))
      PNonnegative
  have sectorLe : Csec leaf ≤ ENNReal.ofReal (((Bq + 1) ^ 2) ^ m *
      L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) := by
    exact sectorConstant leaf
  calc
    ENNReal.ofReal B * Csec leaf * ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) *
        volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
          input.tau omitted) *
        (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine) =>
          HardSphere.collisionSphereMeasure d)) Set.univ =
        (ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
          source.molecule.data.layers input.tau omitted)) * Csec leaf *
          ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) *
          (Measure.pi (fun _ : ↥(Section92ActualSelectedAtomsB.selectedTerminalComponentsB spine) =>
            HardSphere.collisionSphereMeasure d)) Set.univ := by
      ring
    _ ≤ ENNReal.ofReal ((cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)))) *
          ENNReal.ofReal (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
          ENNReal.ofReal (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * ENNReal.ofReal (σ' ^ m) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' clock sectorLe) le_rfl) sphere
    _ = ENNReal.ofReal ((cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
          (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
          (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * σ' ^ m) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg clockNonnegative sectorNonnegative)
          radiusNonnegative),
        ENNReal.ofReal_mul (mul_nonneg clockNonnegative sectorNonnegative),
        ENNReal.ofReal_mul clockNonnegative]
    _ ≤ ENNReal.ofReal (L ^ (ledgerLogExponentB d layers C954 Cv Ks *
          ((ρ : ℝ) + (g : ℝ))) * p.epsilon ^ e *
          (nineEightyOneConstant d Gamma gamma Bq * Δ) ^ m * P) := by
      apply ENNReal.ofReal_le_ofReal
      have split : L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
          a * (u : ℝ)) = L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
            L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * L ^ (a * (u : ℝ)) := by
        rw [Real.rpow_add LPositive, Real.rpow_add LPositive]
      have constantSplit : (nineEightyOneConstant d Gamma gamma Bq * Δ) ^ m =
          (cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m := by
        simp only [nineEightyOneConstant, ← ccDef, ← c₃Def, ← σDef]
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        ring
      have monotone : L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
          a * (u : ℝ)) ≤ L ^ (ledgerLogExponentB d layers C954 Cv Ks *
            ((ρ : ℝ) + (g : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le logOne exponentBound
      have constantNonnegative : 0 ≤ (cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg ccNonnegative ΔNonnegative) m)
          AbNonnegative) (pow_nonneg c₃Nonnegative m)) (pow_nonneg (zero_le_one.trans σOne) m)
      calc
        (cc * Δ) ^ m * L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ))) *
            (((Bq + 1) ^ 2) ^ m * L ^ (Ks * ((g : ℝ) + (ρ : ℝ))) * p.epsilon ^ e) *
            (c₃ ^ m * L ^ (a * (u : ℝ)) * P) * σ' ^ m =
            L ^ (KB * ((ρ : ℝ) + (omitted.card : ℝ)) + Ks * ((g : ℝ) + (ρ : ℝ)) +
              a * (u : ℝ)) * p.epsilon ^ e *
              ((cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m) * P := by
          rw [split]
          ring
        _ ≤ L ^ (ledgerLogExponentB d layers C954 Cv Ks * ((ρ : ℝ) + (g : ℝ))) *
              p.epsilon ^ e * ((cc * Δ) ^ m * ((Bq + 1) ^ 2) ^ m * c₃ ^ m * σ' ^ m) * P := by
          apply mul_le_mul_of_nonneg_right _ PNonnegative
          apply mul_le_mul_of_nonneg_right _ constantNonnegative
          exact mul_le_mul_of_nonneg_right monotone epsilonPowerNonnegative
        _ = L ^ (ledgerLogExponentB d layers C954 Cv Ks * ((ρ : ℝ) + (g : ℝ))) *
              p.epsilon ^ e * (nineEightyOneConstant d Gamma gamma Bq * Δ) ^ m * P := by
          rw [constantSplit]

/-- **The per-leaf (9.81) bound from multi-link weighted transfers at
incoming-witness choices and the global ledger of the good empty ends.** The
statement of `Section92ActualLinkEmptyLedgerB.exists_actual_word_981_capped_per_leaf_ledgerB`
with the node and terminal transfers of the MULTI-link assignment `a leaf` required
only at choices and orientations satisfying `IncomingWitnessB`; the node and
terminal bounds of the ledger `ledger leaf` (`sector_constant_le_nineEightyOneB_ledger`,
at `c₁² ≤ |log ε|`) are unchanged: every leaf term is at most
`|log ε|^(K (ρ + #good)) ε^(υ(#good - #unpaid) - (d-1)#bad) (C Δ)^m ∏ X_e^d`
with `K = nineEightyOneLogExponent d layers C954 Cv (2 K₁)`. The proof is the
published one with `wordPairing_multiLink_weighted_le_terminal_costW` and
`exists_actual_word_981_capped_per_leaf_of_sectorW`. -/
theorem exists_actual_word_981_capped_per_leaf_ledgerW
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) (C954 : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (before : ActualCoveredProposition61Before p dimension two f0 finite beta q ell)
          (highest : source.molecule.data.layers.bounds.ellHi ≤ ell),
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (gammaFold : ℝ), gammaFold ≤ beta / 10 →
        ∀ (c₁ K₁ : ℝ), 1 ≤ c₁ → 0 ≤ K₁ → c₁ ^ 2 ≤ |Real.log p.epsilon| →
          Bq + 1 ≤ |Real.log p.epsilon| →
        ∀ (a : ∀ leaf : Leaf output.word,
            MultiLinkAssignmentB output leaf (normalThreeSelectCore output leaf))
          (ledger : ∀ leaf : Leaf output.word,
            EmptyEndLedgerB output leaf (normalThreeSelectCore output leaf))
          (cost : Leaf output.word → ℕ → ℝ≥0∞) (t : Leaf output.word → ℝ≥0∞),
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf
                (normalThreeSelectCore output leaf) noTwo).2 d)
              (n : ℕ) (more : n + 1 < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length),
            Section92ActualLinkWeightedFoldB.PrefixNodeWeightedTransferB p dimension two f0 finite
              output leaf (normalThreeSelectCore output leaf) noTwo choices orientations schedule
              theta beta Bq gammaFold q ell before highest alpha Cv ((a leaf).weight n)
              ((a leaf).weight (n + 1)) n more (cost leaf n)) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf
                (normalThreeSelectCore output leaf) noTwo).2 d),
            PrefixTerminalWeightedTransferB p dimension two f0 finite output leaf
              (normalThreeSelectCore output leaf) noTwo choices orientations schedule theta beta
              Bq gammaFold q ell before highest alpha Cv
              ((a leaf).weight ((refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1))
              (a leaf).terminalFactor (t leaf)) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                cost leaf n ≤ ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁ *
                  p.epsilon ^ upsilon d) ^ (ledger leaf).count n)) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                ENNReal.ofReal (prefixGainWeightB output leaf
                    (normalThreeSelectCore output leaf) n) * cost leaf n ≤
                  ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
                    ENNReal.ofReal (prefixBlockFactorB output leaf
                      (normalThreeSelectCore output leaf) n *
                      (c₁ * |Real.log p.epsilon| ^ K₁ * p.epsilon ^ upsilon d) ^
                        (ledger leaf).count n)) →
          (∀ (leaf : Leaf output.word),
            ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf)
                ((refinePlanB (normalThreeSelectCore output leaf)
                  (outputMolecule output.word leaf)).length - 1) *
                emptyGainWeightCore output leaf) * t leaf ≤
              ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁) ^
                (1 + GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) *
              ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf)
                  ((refinePlanB (normalThreeSelectCore output leaf)
                    (outputMolecule output.word leaf)).length - 1) *
                ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
                  (ledger leaf).relievedFactor e)) →
          (∀ (leaf : Leaf output.word), Eq954LeafCountBoundCore C954 output leaf) →
          (∀ (leaf : Leaf output.word), UnselectedSourceAtomsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          (∀ (leaf : Leaf output.word), UnselectedTerminalsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          1 ≤ source.definition71Rho →
          (∀ (leaf : Leaf output.word), source.molecule.data.incidence.lineCount ≤
            2 * source.molecule.data.incidence.atomCount +
              GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence) →
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayloadB p dimension two f0 finite (input := input) X Cv beta
                  state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal
              (|Real.log p.epsilon| ^ (nineEightyOneLogExponent d layers C954 Cv (2 * K₁) *
                  ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
                p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
                    ((ledger leaf).unpaid.card : ℝ)) -
                  ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
                (nineEightyOneConstant d Gamma gamma Bq * (Delta.1 : ℝ)) ^
                  source.molecule.data.incidence.atomCount *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) := by
  obtain ⟨epsilon0, positive0, generic⟩ := exists_actual_word_981_capped_per_leaf_of_sectorW
    layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
    C954
  refine ⟨min epsilon0 (Real.exp (-1)), lt_min positive0 (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  have smallGeneric : p.epsilon ≤ epsilon0 := small.trans (min_le_left _ _)
  have smallLog : p.epsilon ≤ Real.exp (-1) := small.trans (min_le_right _ _)
  have epsilonPositive : 0 < p.epsilon := p.epsilon_positive
  have epsilonOne : p.epsilon ≤ 1 :=
    smallLog.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have logOne : 1 ≤ |Real.log p.epsilon| := by
    have logLe : Real.log p.epsilon ≤ -1 := (Real.log_le_iff_le_exp epsilonPositive).mpr smallLog
    rw [abs_of_neg (by linarith)]
    linarith
  obtain ⟨B, oneB, perOutput⟩ := generic p dimensionEq layersEq GammaEq smallGeneric two f0 finite
    source family constants input capLayer member
  refine ⟨B, oneB, ?_⟩
  intro output noTwo separated tau_same tauRange q ell before highest T horizon Bq BqNonnegative
    solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog a ledger
    cost t transfer terminal unitNodes lossNodes terminalBound count954 sourceCount terminalCount
    rhoPositive linesBound sourceSchedule X one
  have sectors := fun leaf : Leaf output.word =>
    wordPairing_multiLink_weighted_le_terminal_costW p dimension two f0 finite output leaf
      (normalThreeSelectCore output leaf) noTwo beta betaPositive.le gammaFold gammaFoldUpper q
      ell before highest Bq Cv (a leaf) (cost leaf) (transfer leaf) (t leaf) (terminal leaf)
  have constant := fun leaf : Leaf output.word =>
    sector_constant_le_nineEightyOneB_ledger output leaf (ledger leaf) epsilonPositive epsilonOne
      logOne Bq BqNonnegative c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog C954 (cost leaf)
      (t leaf) (unitNodes leaf) (lossNodes leaf) (terminalBound leaf) (count954 leaf) rhoPositive
      (linesBound leaf)
  exact perOutput output noTwo separated tau_same tauRange q ell before highest T horizon Bq
    BqNonnegative solutionBound ((2 * K₁ + 1) * (2 * (C954 : ℝ) + 1) + (C954 : ℝ))
    (fun leaf => (a leaf).links)
    (fun leaf => ENNReal.ofReal (source.gain.factor d p.epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      (∏ j ∈ Finset.range ((refinePlanB (normalThreeSelectCore output leaf)
        (outputMolecule output.word leaf)).length - 1), cost leaf j) * t leaf)
    (fun leaf => upsilon d * ((goodCount input output.word leaf : ℝ) -
        ((ledger leaf).unpaid.card : ℝ)) - ((d : ℝ) - 1) * (badCount output.word leaf : ℝ))
    sectors constant count954 sourceCount terminalCount sourceSchedule X one

end PerLeaf

end PerLeafW

/-! ## The per-leaf (9.81) bound with the canonical deficit at incoming-witness choices -/

section CanonicalW

open ProbabilityTheory BlueprintActualCoveredNativeLayerRecursion
open RawIncidence
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (ChoicesB AnglesB OrientationsB IncomingWitnessB)
open Section92ActualWordComponentFactorB Section92ActualPerLeafRateB
open Section92ActualLinkWeightedFoldB Section92ActualLinkWeightedTerminalB
open Section92ActualLinkWeightedSectorB Section92ActualLinkEmptyLedgerB
open Section92ActualLinkEmptyMatchingB

section PerLeaf

variable {d : ℕ}

/-- **The per-leaf (9.81) bound with the canonical deficit, from transfers at
incoming-witness choices.** The statement of
`Section92ActualLinkDeficitInputB.exists_actual_word_981_capped_per_leaf_ledger_canonicalB`
with the node and terminal transfers required only at choices and orientations
satisfying `IncomingWitnessB` (the statement of
`exists_actual_word_981_capped_per_leaf_ledgerW` for ledgers whose unpaid set is
`canonicalUnpaidB`): every leaf term is at most
`|log ε|^(K (ρ + #good)) ε^(υ(#good - D) - (d-1)#bad) (C Δ)^m ∏ X_e^d` with
`D = #canonicalUnpaidB`, `K = nineEightyOneLogExponent d layers C954 Cv (2 K₁)`,
and `2 D ≤ #good`, `2 D ≤ ρ` at every leaf. -/
theorem exists_actual_word_981_capped_per_leaf_ledger_canonicalW
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) (C954 : ℕ) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ (output : PerLeafCore constants input)
          (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          ThirtyThreeBSeparatedOnRestrictionCore output →
          input.tau = p.tau → p.tau.1 ≤ Delta.1 →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (before : ActualCoveredProposition61Before p dimension two f0 finite beta q ell)
          (highest : source.molecule.data.layers.bounds.ellHi ≤ ell),
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (gammaFold : ℝ), gammaFold ≤ beta / 10 →
        ∀ (c₁ K₁ : ℝ), 1 ≤ c₁ → 0 ≤ K₁ → c₁ ^ 2 ≤ |Real.log p.epsilon| →
          Bq + 1 ≤ |Real.log p.epsilon| →
        ∀ (a : ∀ leaf : Leaf output.word,
            MultiLinkAssignmentB output leaf (normalThreeSelectCore output leaf))
          (ledger : ∀ leaf : Leaf output.word,
            EmptyEndLedgerB output leaf (normalThreeSelectCore output leaf))
          (cost : Leaf output.word → ℕ → ℝ≥0∞) (t : Leaf output.word → ℝ≥0∞),
          (∀ leaf : Leaf output.word, (ledger leaf).unpaid = canonicalUnpaidB output leaf) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf
                (normalThreeSelectCore output leaf) noTwo).2 d)
              (n : ℕ) (more : n + 1 < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length),
            Section92ActualLinkWeightedFoldB.PrefixNodeWeightedTransferB p dimension two f0 finite
              output leaf (normalThreeSelectCore output leaf) noTwo choices orientations schedule
              theta beta Bq gammaFold q ell before highest alpha Cv ((a leaf).weight n)
              ((a leaf).weight (n + 1)) n more (cost leaf n)) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf
              (normalThreeSelectCore output leaf) noTwo).2 choices orientations →
            ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
              (theta : AnglesB (outputCoSpineBCore output leaf
                (normalThreeSelectCore output leaf) noTwo).2 d),
            PrefixTerminalWeightedTransferB p dimension two f0 finite output leaf
              (normalThreeSelectCore output leaf) noTwo choices orientations schedule theta beta
              Bq gammaFold q ell before highest alpha Cv
              ((a leaf).weight ((refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1))
              (a leaf).terminalFactor (t leaf)) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              ¬ PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                cost leaf n ≤ ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁ *
                  p.epsilon ^ upsilon d) ^ (ledger leaf).count n)) →
          (∀ (leaf : Leaf output.word),
            ∀ n < (refinePlanB (normalThreeSelectCore output leaf)
                (outputMolecule output.word leaf)).length - 1,
              PrefixNodeNonUnitB output leaf (normalThreeSelectCore output leaf) n →
                ENNReal.ofReal (prefixGainWeightB output leaf
                    (normalThreeSelectCore output leaf) n) * cost leaf n ≤
                  ENNReal.ofReal (c₁ * |Real.log p.epsilon| ^ K₁) *
                    ENNReal.ofReal (prefixBlockFactorB output leaf
                      (normalThreeSelectCore output leaf) n *
                      (c₁ * |Real.log p.epsilon| ^ K₁ * p.epsilon ^ upsilon d) ^
                        (ledger leaf).count n)) →
          (∀ (leaf : Leaf output.word),
            ENNReal.ofReal (prefixGainWeightB output leaf (normalThreeSelectCore output leaf)
                ((refinePlanB (normalThreeSelectCore output leaf)
                  (outputMolecule output.word leaf)).length - 1) *
                emptyGainWeightCore output leaf) * t leaf ≤
              ENNReal.ofReal ((c₁ * |Real.log p.epsilon| ^ K₁) ^
                (1 + GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence)) *
              ENNReal.ofReal (prefixBlockFactorB output leaf (normalThreeSelectCore output leaf)
                  ((refinePlanB (normalThreeSelectCore output leaf)
                    (outputMolecule output.word leaf)).length - 1) *
                ∏ e ∈ (output.word.target leaf.1).incidence.edgeFinset,
                  (ledger leaf).relievedFactor e)) →
          (∀ (leaf : Leaf output.word), Eq954LeafCountBoundCore C954 output leaf) →
          (∀ (leaf : Leaf output.word), UnselectedSourceAtomsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          (∀ (leaf : Leaf output.word), UnselectedTerminalsCountB output leaf
            (normalThreeSelectCore output leaf) noTwo) →
          1 ≤ source.definition71Rho →
          (∀ (leaf : Leaf output.word), source.molecule.data.incidence.lineCount ≤
            2 * source.molecule.data.incidence.atomCount +
              GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence) →
          (∀ leaf : Leaf output.word,
            2 * (canonicalUnpaidB output leaf).card ≤ goodCount input output.word leaf ∧
              2 * (canonicalUnpaidB output leaf).card ≤ source.definition71Rho) ∧
          ∀ (sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, cappedRadiusPayloadB p dimension two f0 finite (input := input) X Cv beta
                  state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal
              (|Real.log p.epsilon| ^ (nineEightyOneLogExponent d layers C954 Cv (2 * K₁) *
                  ((source.definition71Rho : ℝ) + (goodCount input output.word leaf : ℝ))) *
                p.epsilon ^ (upsilon d * ((goodCount input output.word leaf : ℝ) -
                    ((canonicalUnpaidB output leaf).card : ℝ)) -
                  ((d : ℝ) - 1) * (badCount output.word leaf : ℝ)) *
                (nineEightyOneConstant d Gamma gamma Bq * (Delta.1 : ℝ)) ^
                  source.molecule.data.incidence.atomCount *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) := by
  obtain ⟨epsilon0, positive0, ledgerBound⟩ := exists_actual_word_981_capped_per_leaf_ledgerW
    layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
    C954
  refine ⟨epsilon0, positive0, ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, oneB, perOutput⟩ := ledgerBound p dimensionEq layersEq GammaEq small two f0 finite
    source family constants input capLayer member
  refine ⟨B, oneB, ?_⟩
  intro output noTwo separated tau_same tauRange q ell before highest T horizon Bq BqNonnegative
    solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative logLarge BqLog a ledger
    cost t canonical transfer terminal unitNodes lossNodes terminalBound count954 sourceCount
    terminalCount rhoPositive linesBound
  refine ⟨fun leaf => canonicalUnpaid_bounds_of_member output leaf member, ?_⟩
  intro sourceSchedule X one
  refine (perOutput output noTwo separated tau_same tauRange q ell before highest T horizon Bq
    BqNonnegative solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁ K₁Nonnegative logLarge
    BqLog a ledger cost t transfer terminal unitNodes lossNodes terminalBound count954 sourceCount
    terminalCount rhoPositive linesBound sourceSchedule X one).trans_eq ?_
  refine Finset.sum_congr rfl fun leaf _ => ?_
  rw [canonical leaf]

end PerLeaf

end CanonicalW

/-! ## The bridge to the deficit leaf-sum input -/

section BridgeW

open RawIncidence
open Section92ActualNinePointTwoAssembly Section92ActualNinePointTwoDeficitAssembly
open Section92ActualPerLeafRateB Section92ActualLeafCountsB
open Section92ActualLinkEmptyMatchingB Section92ActualLinkDeficitInputB
open Section92ActualLinkWitnessDeficitB

/-- **The deficit ledger input implies its witness variant**: node and terminal
transfers at every choice and orientation are in particular transfers at the
incoming-witness ones; every other field is the same. -/
theorem ledgerDeficitWitnessTransfersInputW_of_ledgerDeficit (d Gamma : ℕ) (hd : 2 ≤ d)
    (transfers : LedgerDeficitWeightedNodeTerminalTransfersInput d Gamma hd) :
    LedgerDeficitWitnessTransfersInputW d Gamma hd := by
  intro beta Bq betaPositive BqNonnegative layers Cv CvOne
  obtain ⟨c₁, K₁, one_le_c₁, K₁Nonnegative, perWidth⟩ :=
    transfers beta Bq betaPositive BqNonnegative layers Cv CvOne
  refine ⟨c₁, K₁, one_le_c₁, K₁Nonnegative, ?_⟩
  intro Delta DeltaSmall
  obtain ⟨epsilon0, positive0, perSource⟩ := perWidth Delta DeltaSmall
  refine ⟨epsilon0, positive0, ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member tau_same density_same rhoOne output noTwo separated q ell before highest
    T horizon solutionBound
  obtain ⟨gammaFold, gammaFoldUpper, a, ledger, cost, t, canonical, transfer, terminal, unitNodes,
    lossNodes, terminalBound⟩ := perSource p dimensionEq layersEq GammaEq small logSmall tauRange
      two f0 finite source constants input capLayer member tau_same density_same rhoOne output
      noTwo separated q ell before highest T horizon solutionBound
  exact ⟨gammaFold, gammaFoldUpper, a, ledger, cost, t, canonical,
    fun leaf alpha choices orientations _ schedule theta n more =>
      transfer leaf alpha choices orientations schedule theta n more,
    fun leaf alpha choices orientations _ schedule theta =>
      terminal leaf alpha choices orientations schedule theta,
    unitNodes, lossNodes, terminalBound⟩

/-- **The capped (9.81) per-leaf bound with deficits from the deficit ledger input
at incoming-witness choices**: the proof of
`Section92ActualNinePointTwoDeficitBridge.cappedLeafSumDeficitInput_of_ledgerDeficitTransfers`
with `exists_actual_word_981_capped_per_leaf_ledger_canonicalW`; the deficit of a
leaf is the number of its canonical unpaid ends, whose two side conditions that
per-leaf bound supplies. The head `CappedLeafSumDeficitInput` is unchanged. -/
theorem cappedLeafSumDeficitInput_of_ledgerDeficitWitnessTransfersW (d Gamma : ℕ) (hd : 2 ≤ d)
    (transfers : LedgerDeficitWitnessTransfersInputW d Gamma hd) :
    CappedLeafSumDeficitInput d Gamma hd := by
  intro beta Bq betaPositive BqNonnegative
  set gamma := min 1 (beta / 40) with gammaDef
  have gammaPositive : 0 < gamma := lt_min one_pos (by positivity)
  have gammaUpper : gamma ≤ 1 := min_le_left _ _
  have gammaReserve : gamma ≤ beta / 40 := min_le_right _ _
  refine ⟨nineEightyOneConstant d Gamma gamma Bq,
    nineEightyOneConstant_pos d Gamma gammaPositive BqNonnegative, ?_⟩
  intro layers C954 Cv CvOne
  obtain ⟨c₁, K₁, one_le_c₁, K₁Nonnegative, perWidth⟩ :=
    transfers beta Bq betaPositive BqNonnegative layers Cv CvOne
  refine ⟨nineEightyOneLogExponent d layers C954 Cv (2 * K₁),
    nineEightyOneLogExponent_nonneg d layers C954 (by linarith), ?_⟩
  intro Delta DeltaSmall
  obtain ⟨epsilonT, positiveT, transfersAt⟩ := perWidth Delta DeltaSmall
  obtain ⟨epsilonE, positiveE, perLeafBound⟩ :=
    exists_actual_word_981_capped_per_leaf_ledger_canonicalW layers Gamma Delta Cv beta gamma hd
      betaPositive gammaPositive gammaUpper gammaReserve C954
  refine ⟨min epsilonT (min epsilonE (min (Real.exp (-(c₁ ^ 2))) (Real.exp (-(Bq + 1))))),
    lt_min positiveT (lt_min positiveE (lt_min (Real.exp_pos _) (Real.exp_pos _))), ?_⟩
  intro p dimensionEq layersEq GammaEq small logSmall tauRange two f0 finite source constants
    input capLayer member tau_same density_same rhoOne output noTwo separated count954 q ell
    before highest T horizon solutionBound schedule
  have epsilonPositive := p.epsilon_positive
  have smallT : p.epsilon ≤ epsilonT := small.trans (min_le_left _ _)
  have smallE : p.epsilon ≤ epsilonE := (small.trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallC₁ : p.epsilon ≤ Real.exp (-(c₁ ^ 2)) :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have smallBq : p.epsilon ≤ Real.exp (-(Bq + 1)) :=
    ((small.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have logLarge : c₁ ^ 2 ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (by positivity) smallC₁
  have BqLog : Bq + 1 ≤ |Real.log p.epsilon| :=
    le_abs_log_of_le_exp_neg epsilonPositive (by linarith) smallBq
  obtain ⟨gammaFold, gammaFoldUpper, links, ledger, cost, t, canonical, transfer, terminal,
    unitNodes, lossNodes, terminalBound⟩ := transfersAt p dimensionEq layersEq GammaEq smallT
      logSmall tauRange two f0 finite source constants input capLayer member tau_same density_same
      rhoOne output noTwo separated q ell before highest T horizon solutionBound
  obtain ⟨_B, _oneB, perOutput⟩ := perLeafBound p dimensionEq layersEq GammaEq smallE two f0
    finite source .regular constants input capLayer member
  obtain ⟨sides, bound⟩ := perOutput output noTwo separated tau_same tauRange q ell before highest
    T horizon Bq BqNonnegative solutionBound gammaFold gammaFoldUpper c₁ K₁ one_le_c₁
    K₁Nonnegative logLarge BqLog links ledger cost t canonical transfer terminal unitNodes
    lossNodes terminalBound count954 (fun leaf => unselectedSourceAtomsCountB output leaf noTwo)
    (fun leaf => unselectedTerminalsCountB output leaf noTwo) rhoOne
    (fun leaf => source_lineCount_le_leaf output leaf)
  exact ⟨fun leaf => (canonicalUnpaidB output leaf).card, sides,
    fun X one => bound schedule X one⟩

end BridgeW

/-! ## Theorem 1 from the deficit ledger input at incoming-witness choices -/

section TheoremOneW

open Section92ActualNinePointTwoAssembly Section92ActualNinePointTwoDeficitAssembly
open Section92ActualLinkWitnessDeficitB
open Boltzmann.Main.BlueprintActualCoveredTheoremOneFromNamedProducers

/-- The named inputs with deficits from the deficit ledger input at incoming-witness
choices; the (9.54) counts are proved (`Section92Eq954InputsB`). -/
theorem ninePointTwoPerLeafInputsBoundedDeficit_of_ledgerDeficitWitnessTransfersW {d Gamma : ℕ}
    {hd : 2 ≤ d} (transfers : LedgerDeficitWitnessTransfersInputW d Gamma hd) :
    NinePointTwoPerLeafInputsBoundedDeficit d Gamma hd :=
  ⟨cappedLeafSumDeficitInput_of_ledgerDeficitWitnessTransfersW d Gamma hd transfers,
    Section92Eq954InputsB.eq954RegularInput_exists d,
    Section92Eq954InputsB.eq954ErrorInputOn_exists d⟩

/-- **Theorem 1 from the deficit ledger input at incoming-witness choices**
(multi-link weighted node and terminal transfers at the choices satisfying
`IncomingWitnessB`, with the bounds of the global ledger, unpaid ends canonical) and
the two other named producers; the (9.54) counts are proved
(`Section92Eq954InputsB`). The statement of
`Section92ActualNinePointTwoDeficitBridge.theoremOneClassicalExplicitRateStatement_of_ledgerDeficitTransfers`
with the witness input and without the (9.54) premises. -/
theorem theoremOneClassicalExplicitRateStatement_of_ledgerDeficitWitnessTransfersW
    (d Gamma : ℕ) (hd : 2 ≤ d) (positiveGamma : 1 ≤ Gamma)
    (transfers : LedgerDeficitWitnessTransfersInputW d Gamma hd)
    (coveredThrough : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedActualCoveredThroughProducer d hd T beta A B0)
    (proposition63 : ∀ (T beta A B0 : ℝ), 0 ≤ T → 0 < beta → 0 ≤ A → 0 ≤ B0 →
      NamedProposition63Producer d hd beta B0) :
    Boltzmann.Main.TheoremOneClassicalExplicitRateStatement d :=
  theoremOneClassicalExplicitRateStatement_of_ninePointTwoDeficitInputs d Gamma hd positiveGamma
    (ninePointTwoPerLeafInputsBoundedDeficit_of_ledgerDeficitWitnessTransfersW transfers)
    coveredThrough proposition63

end TheoremOneW

end

end Boltzmann.Estimates.Section92ActualLinkWitnessDeficit2B
