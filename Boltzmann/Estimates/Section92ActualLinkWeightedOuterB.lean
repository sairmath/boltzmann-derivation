module

public import Boltzmann.Estimates.Section92ActualLinkWeightedPaymentB
public import Boltzmann.Estimates.Section92ActualCoveredWordOuterIntegralB

/-!
# The outer integral of the extended word from a link-weighted sector bound

Locked arXiv:2408.07818v3: the payment (9.67)–(9.71), the outer integral
(9.72)–(9.75) and the remark before (9.78) (printed pp. 88–89), the
initial-link factor (3.9) (p. 33).

`Section92ActualCoveredWordOuterIntegralB` bounds the same-radius original
source pieces of the extended word (the selected-angle integral of the word
pairing of the original sector test, summed over the lattice labels) by
`ofReal B · Csec · (radii, clocks, sphere)`, from a word-sector bound
`wordPairingB (sectorSpeedGaussianTestB) ≤ Csec`. The link factor is bounded by
one in that payment, so `Csec` cannot contain an initial-link gain. This module
proves the SAME conclusion, with the SAME `epsilon0`-before-sources quantifier
structure and the same `B`, from a word-sector bound of the LINK-WEIGHTED test
`sourceLinkWeightB input A · sectorSpeedGaussianTestB` for any finite set `A` of
links (`Section92ActualLinkWeightedPaymentB`):

* `actual_word_end_radius_outer_of_weighted_sector_boundB` /
  `actual_word_end_radius_outer_uniform_lattice_bound_of_weighted_sectorB`: the
  selected-angle integral of the end-radius masked weighted pairing, from the
  weighted sector bound (the vanishing outside the clock domain and the velocity
  image is that of the unweighted test, the weight being at most one);
* `exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorB`: the
  lattice sum of the ORIGINAL source pieces, through the weighted pointwise
  payment `wordPairing_sector_original_le_link_weightedB`.

The weighted sector bound is supplied by the weighted fold
(`Section92ActualLinkWeightedFoldB.actual_word_sector_le_weighted_event_costB`)
through `wordPairing_link_weighted_eq_unweightedB` and
`sourceLinkWeightB_restored_eq_targetB`.

## Nonclaims

No weighted sector bound, no assignment of links to nodes and no near-event
mass is proved here; no (9.78) product, (9.54) absorption or Proposition 9.7 is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkWeightedOuterB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB ChoicesB OrientationsB AnglesB
  IncomingWitnessB selectedAngleMeasureB)
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNormalThreeAngularChart
open Section92ActualWordBuildPrefixB Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalPrefixJointB2 Section92ActualCanonicalCThreeNativeEventB
open Section92ActualSelectedAtomsB Section92ActualWordPairingB Section92ActualWordReadbackB
open MixedFixedRootCompositionReorderWordB
open Section92ActualCoveredWordOuterIntegralB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedPaymentB
open scoped ENNReal BigOperators

noncomputable section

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

/-- **The outer integral of a link-weighted word-sector bound, at one lattice
label.** The selected-angle integral of the end-radius masked word pairing of
`weight · sectorSpeedGaussianTestB` (any measurable weight at most one) is at
most the weighted sector constant `C` times the SAME original radius product,
projected-clock volume and sphere mass as in
`actual_word_end_radius_outer_uniform_lattice_bound_of_sectorB`. -/
theorem actual_word_end_radius_outer_of_weighted_sector_boundB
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
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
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
          before highest).2.trans (bound choices orientations schedule theta)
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
link-weighted word-sector bound.** The SAME quantifier structure and the SAME
`B` as `exists_actual_word_lattice_radius_source_outer_bound_of_sectorB`: one
`epsilon0` and one full-speed/projected-clock `B` precede every source, word
leaf and physical time; for every finite set `A` of links, a word-sector bound
`Csec` of the link-weighted test `sourceLinkWeightB input A · sectorSpeedGaussianTestB`
at every lattice label, choice, orientation, schedule and angle bounds the
lattice sum of the selected-angle integrals of the ORIGINAL source pieces by
`ofReal B · Csec` times the original radius, clock and sphere factors. -/
theorem exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorB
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
            (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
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
    have bound := actual_word_end_radius_outer_of_weighted_sector_boundB p dimension two f0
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

/-! ## The link-weighted sector bound from the weighted fold -/

/-- **The link-weighted word sector from the weighted fold.** If the weighted
fold's terminal weight is the product of the target link majorants of the
images of the linked bottom ends of `A` (each link consumed by a link split
`Section92ActualLinkWeightedFoldB.actual_prefix_link_majorant_split_transferB`
at its node), the word pairing of `sourceLinkWeightB input A · sectorSpeedGaussianTestB`
is at most the event-sector constant `eventSectorCostB … cost` of the weighted
transfers, at every lattice label, choice, orientation, schedule and angle:
the weighted pairing is the remaining operator of the fold's test times the
weight at the restored state (`wordPairing_link_weighted_eq_unweightedB`),
which is the terminal weight on the support of the fold's test
(`sourceLinkWeightB_restored_eq_targetB`). -/
theorem wordPairing_link_weighted_le_event_costB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv : ℝ)
    (A : Finset source.molecule.data.incidence.Link)
    (first second : source.molecule.data.incidence.Link → source.molecule.data.incidence.BottomEnd)
    (ends : ∀ link, source.molecule.data.links.linkEnds link = Sym2.mk (first link) (second link))
    (weight : ℕ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (initialOne : ∀ original, weight 0 original ≤ 1)
    (terminalWeight : ∀ original,
      weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1) original =
        ∏ link ∈ A, Section92ActualLinkWeightedFoldB.edgeLinkMajorantB d p.epsilon
          ((output.word.trace leaf.1).edgeMap (first link).1)
          ((output.word.trace leaf.1).edgeMap (second link).1) original)
    (cost : ℕ → ℝ≥0∞) (finiteCost : ∀ j, cost j ≠ ⊤)
    (transfer : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
      (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      Section92ActualLinkWeightedFoldB.PrefixNodeWeightedTransferB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq gamma q ell before highest alpha
        Cv (weight n) (weight (n + 1)) n more (cost n)) :
    ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      wordPairingB output leaf select noTwo choices schedule input.presentations theta
          (fun obs => sourceLinkWeightB input A obs.2 *
            Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
              p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq
                alpha Cv obs) ≤
        Section92ActualEventSectorB.eventSectorCostB p output leaf select noTwo Bq gamma Cv
          cost := by
  intro alpha choices orientations schedule theta
  rw [wordPairing_link_weighted_eq_unweightedB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta Bq alpha Cv q ell before highest A]
  have same : (fun obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence =>
      coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta Bq alpha Cv obs.2 *
        sourceLinkWeightB input A (ActualODeletionContactReconstruction.prefixContactExpansion
          (output.word.trace leaf.1) input.presentations p.epsilon obs.2)) =
      (fun obs => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
          noTwo choices orientations schedule theta beta Bq alpha Cv obs.2 *
        weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1) obs.2) := by
    funext obs
    by_cases zero : coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta Bq alpha Cv obs.2 = 0
    · rw [zero, zero_mul, zero_mul]
    · rw [sourceLinkWeightB_restored_eq_targetB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq alpha Cv q ell before highest A first second
          ends obs.2 zero, terminalWeight]
  rw [same]
  exact Section92ActualLinkWeightedFoldB.actual_word_sector_le_weighted_event_costB p hd two f0
    finite output leaf select noTwo tau_same beta betaPositive gamma gammaPositive gammaUpper q ell
      before highest T horizon Bq BqNonnegative solutionBound Cv weight initialOne cost finiteCost
        transfer alpha choices orientations schedule theta

end Outer

end

end Boltzmann.Estimates.Section92ActualLinkWeightedOuterB
