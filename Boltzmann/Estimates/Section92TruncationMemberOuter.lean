module

public import Boltzmann.Estimates.Section92TruncationMemberPrefactor
public import Boltzmann.Estimates.Section92ActualLinkWitnessDeficit2B

/-!
# The outer integral and the (9.75) assembly on the source facts

Locked arXiv:2408.07818v3: the payment (9.67)–(9.71), the outer integral and the
fold (9.72)–(9.80) (printed pp. 88–90), Proposition 9.8 (pp. 90–94), and the remark
of Section 15 that the Section 9.2 analysis applies to `F^trc.err` "with slightly
worse constants".

Copies of three declarations of `Section92ActualLinkWitnessDeficit2B` with the source
membership `ExactIsFRepresentative ∨ ExactIsFErrorRepresentativeBounded` replaced by
`PerLeafSourceFacts` (`Section92TruncationMemberFacts`), which also holds for
truncation-error sources. The proofs are the published ones; the membership is read
only by the common prefactor of Proposition 9.8, here
`wideFamily_fixedWidth_common_prefactor` (`Section92TruncationMemberPrefactor`). Its
envelope recollision cap is `2 Γ`, so every occurrence of the constant
`A = c (1 + 8 Γ)` and of the threshold `referenceEpsilon … Γ …` is taken at `2 Γ`; the
log exponent is unchanged.

## What is proved

* `referenceConstantF`, `referenceLogExponentF`, `referenceEpsilonF`: public copies of
  the private reference constants of `Section92ActualLinkWitnessDeficit2B`.
* `genuine_full_speed_and_clocksF`: the full-speed/projected-clock producer.
* `exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorWF`: the
  weighted outer integral at incoming-witness choices.
* `exists_actual_word_975_capped_assembly_of_weighted_sectorWF`: the (9.75) capped
  assembly at incoming-witness choices.

The private helpers of `Section92ActualLinkWitnessDeficit2B` are reached with
`open private`; none is copied.

## Nonclaims

No per-leaf (9.81) bound and no leaf-sum input is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92TruncationMemberOuter

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified
open scoped ENNReal BigOperators
open Section92TruncationMemberFacts Section92ActualLinkWitnessDeficit2B

open private cappedRadiusPayload measurable_cappedRadiusPayload cappedRadiusPayload_supported
  measurable_graphTest_jointB measurable_task1Test_jointB measurableSet_endRadiusSector
  graphTest_le_tsum_task1TestB wordPairing_tsumB
  from Boltzmann.Estimates.Section92ActualLinkWitnessDeficit2B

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

/-! ## The reference constants (public copies) -/

/-- The clock constant of the reference prefactor at the recollision cap `Gamma`
(copy of the private `referenceConstant` of `Section92ActualLinkWitnessDeficit2B`). -/
def referenceConstantF (Gamma : ℕ) : ℝ :=
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * (Gamma : ℝ))
  Real.exp (64 * A ^ 3) * c

/-- The log exponent of the reference prefactor (copy of the private
`referenceLogExponent` of `Section92ActualLinkWitnessDeficit2B`). -/
def referenceLogExponentF (d layers : ℕ) (Cv : ℝ) : ℝ :=
  let K : ℝ := ((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ)
  max (max 0 Cv + 2) (K + 1)

/-- The threshold of the reference prefactor at the recollision cap `Gamma` (copy of
the private `referenceEpsilon` of `Section92ActualLinkWitnessDeficit2B`). -/
def referenceEpsilonF (layers Gamma : ℕ) (Delta : PositiveLayerWidth) : ℝ :=
  let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
  let A := c * (1 + 8 * (Gamma : ℝ))
  Real.exp (-max ((Gamma : ℝ) + 2)
    (max 3 (max (Real.exp ((2 * A) ^ 3 * (2 * (layers : ℝ)) ^ 2))
      (Delta.1 : ℝ)⁻¹)))

section Producer

variable {d : ℕ} (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- (Copy of the private `genuine_full_speed_and_clocks` of
`Section92ActualLinkWitnessDeficit2B` on `PerLeafSourceFacts`: the wide prefactor
`wideFamily_fixedWidth_common_prefactor`, its constants at `2 Γ`.) -/
theorem genuine_full_speed_and_clocksF
    (dimension : 2 ≤ d) (dimensionEq : p.scaleDimension = d) (Delta : PositiveLayerWidth)
    (Cv gamma : ℝ)
    (small : p.epsilon ≤ referenceEpsilonF p.L (2 * p.Gamma) Delta)
    (gammaLower : |Real.log p.epsilon|⁻¹ ≤ gamma) (gammaUpper : gamma ≤ 1)
    (capLayer : PositiveCumulantLayerIndex p.L)
    (facts : PerLeafSourceFacts (p.fParameters capLayer) source) :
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
            ENNReal.ofReal (((Real.sqrt gamma)⁻¹ * referenceConstantF (2 * p.Gamma) *
              (Delta.1 : ℝ)) ^
              source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                (referenceLogExponentF d p.L Cv *
                  ((source.definition71Rho : ℝ) + (omitted.card : ℝ)))) := by
  have factory := Section92TruncationMemberFacts.wideFamily_fixedWidth_common_prefactor
    d p.L p.Gamma dimension Delta Cv
  dsimp only at factory
  obtain ⟨_constantOne, _exponentNonnegative, _epsilonPositive, prefactors⟩ := factory
  obtain ⟨B, bOne, velocities, referenceClocks⟩ := prefactors p dimensionEq rfl rfl
    small capLayer source facts input.presentations gamma gammaLower gammaUpper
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

/-! ## The weighted outer integral -/

section Outer

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- (Copy of
`Section92ActualLinkWitnessDeficit2B.exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorW`
on `PerLeafSourceFacts`, with the constants of the wide envelope at `2 Γ`.)
**The same-radius original source pieces of the extended word, from a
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
theorem exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorWF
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
      PerLeafSourceFacts (p.fParameters capLayer) source →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * ((2 * Gamma : ℕ) : ℝ))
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
  let epsilon0 := min (min (referenceEpsilonF layers (2 * Gamma) Delta) (Real.exp (-gamma⁻¹)))
    (Real.exp (-geometricThreshold))
  refine ⟨epsilon0, lt_min (lt_min (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    facts
  have smallPayment : p.epsilon ≤ min (referenceEpsilonF layers (2 * Gamma) Delta)
      (Real.exp (-gamma⁻¹)) := small.trans (min_le_left _ _)
  have epsilonSmall : p.epsilon ≤ referenceEpsilonF p.L (2 * p.Gamma) Delta := by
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
  obtain ⟨B, bOne, speeds, clocks⟩ := genuine_full_speed_and_clocksF (input := input) p dimension
    dimensionEq Delta Cv gamma epsilonSmall gammaLower gammaUpper capLayer facts
  refine ⟨B, bOne, ?_, ?_⟩
  · simpa only [layersEq, GammaEq, referenceConstantF, referenceLogExponentF] using clocks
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

/-- (Copy of
`Section92ActualLinkWitnessDeficit2B.exists_actual_word_975_capped_assembly_of_weighted_sectorW`
on `PerLeafSourceFacts`, with the constants of the wide envelope at `2 Γ`.)
**The (9.75) word-rate assembly on the capped sector from LINK-WEIGHTED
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
theorem exists_actual_word_975_capped_assembly_of_weighted_sectorWF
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
      PerLeafSourceFacts (p.fParameters capLayer) source →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * ((2 * Gamma : ℕ) : ℝ))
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
    exists_actual_word_lattice_radius_source_outer_bound_of_weighted_sectorWF
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨min epsilon0 (nonserialThreshold d), lt_min positive (nonserialThreshold_pos d), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    facts
  have smallOuter : p.epsilon ≤ epsilon0 := small.trans (min_le_left _ _)
  have smallNonserial : p.epsilon ≤ nonserialThreshold d := small.trans (min_le_right _ _)
  obtain ⟨B, bOne, clocks, perLeaf⟩ := payments p dimensionEq layersEq GammaEq smallOuter
    two f0 finite source family constants input capLayer facts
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

end

end Boltzmann.Estimates.Section92TruncationMemberOuter
