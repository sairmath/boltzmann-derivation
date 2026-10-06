module

public import Boltzmann.Estimates.Section92ActualLinkWeighted975AssemblyB
public import Boltzmann.Estimates.Section92ActualCoveredWordVelocityTailB

/-!
# The (9.75) word-rate assembly on the full covered payload from link-weighted sector bounds

Locked arXiv:2408.07818v3: the velocity cut of the bottom ends (printed p. 86), the
dyadic end-radius decomposition (9.67)–(9.71) (p. 88), the per-sector bound (9.75)
and its combination (9.80) (p. 89), the remark before (9.78) (p. 89) and the
initial-link factor (3.9) (p. 33).

`Section92ActualLinkWeighted975AssemblyB.exists_actual_word_975_capped_assembly_of_weighted_sectorB`
is the capped (9.75) assembly from per-leaf LINK-WEIGHTED word-sector bounds (a finite
set `A leaf` of links and a finite constant `Csec leaf` bounding the word pairing of
`sourceLinkWeightB input (A leaf) · sectorSpeedGaussianTestB`), with the conclusion of
the unweighted capped assembly. This module runs the two published steps after the
capped assembly on it, unchanged:

* `exists_actual_word_full_assembly_of_weighted_sectorB`: the statement of
  `Section92ActualCoveredWordFullAssemblyB.exists_actual_word_full_assembly_of_sectorB`
  with the weighted per-leaf hypothesis; the dyadic summation is the published general
  `full_le_dyadic_capped_sum` (any measure, normalizing factor and leaf factors);
* `exists_actual_word_full_assembly_tail_absorbed_of_weighted_sectorB`: the statement of
  `exists_actual_word_full_assembly_tail_absorbed_of_sectorB`
  (`Section92ActualCoveredWordVelocityTailB`) with the weighted per-leaf hypothesis; the
  velocity tail is the published `normalized_velocityTail_le_epsilon_pow_of_member`. The tail
  term is the integral of the covered payload beyond the cap, whose link factor is at most
  one; it reads no sector bound and no link set.

`exists_actual_word_full_assembly_tail_absorbed_of_unweighted_sectorB` restates the
published tail-absorbed assembly and proves it from the weighted one with no links
(`sourceLinkWeightB_empty_mul`).

## Nonclaims

No weighted sector bound, no assignment of links to nodes and no near-event mass is
proved here; no (9.53), (9.54) or (9.81) rate, no producer of
`ThirtyThreeBSeparatedOnRestrictionCore` and no Proposition 9.7 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkWeightedFullAssemblyB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB ChoicesB OrientationsB AnglesB
  IncomingWitnessB selectedAngleMeasureB)
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNormalThreeAngularChart
open ActualNativeFreeSpine ActualGeneralFreeFullness
open Section92ActualSelectedAtomsB Section92ActualWordReadbackB Section92ActualWordPairingB
open MixedFixedRootCompositionReorderWordB MixedFixedRootCompositionReorderWordGraphB
open Section92ActualCoveredWordOuterIntegralB
open Section92ActualCoveredOriginalPlusSource Section92ActualCoveredWordGaussianAmplitude
open Section92ActualCoveredWordFullAssemblyB Section92ActualCoveredWordVelocityTailB
open Section92ActualLinkWeightedPaymentB Section92ActualLinkWeighted975AssemblyB
open scoped ENNReal BigOperators

noncomputable section

section Assembly

variable {d : ℕ}

/-- **The (9.75) word-rate assembly on the full covered payload from given LINK-WEIGHTED
word-sector bounds, for every output.** The statement of
`Section92ActualCoveredWordFullAssemblyB.exists_actual_word_full_assembly_of_sectorB` with its
per-leaf sector hypothesis weighted (the hypotheses of
`exists_actual_word_975_capped_assembly_of_weighted_sectorB`, at the cap `Cv`): one epsilon
threshold (the weighted capped assembly's) is chosen before all parameters, sources and physical
times; the SAME full-speed `B` pays every omitted clock domain once. For every output, every
per-leaf selection and `noTwo`, under (9.23) on GAIN's goodness restriction, and for every
per-leaf finite set `A leaf` of links and finite constant `Csec leaf` with the word-sector bound
of `sourceLinkWeightB input (A leaf) · sectorSpeedGaussianTestB` at every lattice label, choice,
orientation, schedule and angle, the normalized original integral of the FULL covered weighted
payload of weight `βfull` is bounded by the literal leaf sum with the radius product
`∏_e X_e^d` replaced by `endDyadicConstant d reserve ^ #endEdges`, plus the normalized velocity
tail beyond the cap. The conclusion is that of the unweighted full assembly. -/
theorem exists_actual_word_full_assembly_of_weighted_sectorB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma betaFull reserve : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40)
    (reservePositive : 0 < reserve) (reserveUpper : reserve ≤ 1)
    (reserveRoom : betaFull + 5 * reserve ≤ beta) :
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
            (orientations : OrientationsB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d),
            wordPairingB output leaf (select leaf) noTwo choices schedule input.presentations theta
              (fun obs => sourceLinkWeightB input (A leaf) obs.2 *
                Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p dimension two
                  f0 finite output leaf (select leaf) noTwo choices orientations theta beta Bq
                    alpha Cv obs) ≤ Csec leaf) →
          ∀ sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization,
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, coveredWeightedPlusPayload p dimension two f0 finite input betaFull state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon) ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal B * Csec leaf *
              ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                    source.molecule.data.incidence.atomCount *
                  |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                    ((Finset.univ \ selectedTerminalComponentsB
                      (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ))) *
              endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                collisionSphereMeasure d)) Set.univ +
            ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, (velocityCapSet (source := source) (d := d) p Cv)ᶜ.indicator
                (coveredWeightedPlusPayload p dimension two f0 finite input betaFull) state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon := by
  obtain ⟨epsilon0, positive, assembly⟩ :=
    exists_actual_word_975_capped_assembly_of_weighted_sectorB
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨epsilon0, positive, ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, bOne, clocks, perOutput⟩ := assembly p dimensionEq layersEq GammaEq small
    two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative solutionBound A Csec finiteSec sector sourceSchedule
  exact full_le_dyadic_capped_sum p dimension two f0 finite input Cv beta betaFull reserve q ell
    before highest reservePositive reserveUpper reserveRoom
    (sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations p.epsilon)
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor
      d source.molecule.data.incidence p.epsilon))
    (fun leaf : Leaf output.word => ENNReal.ofReal B * Csec leaf)
    (fun leaf : Leaf output.word =>
      volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
        input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)))
    (fun leaf : Leaf output.word =>
      (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
        (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
        collisionSphereMeasure d)) Set.univ)
    (fun leaf : Leaf output.word =>
      ((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
        |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
          ((Finset.univ \ selectedTerminalComponentsB
            (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ)))
    (fun leaf => by positivity)
    (fun X one => perOutput output select noTwo separated tau_same q ell before highest T horizon
      Bq BqNonnegative solutionBound A Csec finiteSec sector sourceSchedule X one)

/-- **The (9.75) word-rate assembly on the full covered payload with the velocity tail paid
(p. 86), from given LINK-WEIGHTED word-sector bounds.** The statement of
`Section92ActualCoveredWordVelocityTailB.exists_actual_word_full_assembly_tail_absorbed_of_sectorB`
with its per-leaf sector hypothesis weighted:
`exists_actual_word_full_assembly_of_weighted_sectorB` with its normalized velocity tail
replaced by `ε^N`. Besides the constants of the assembly, the cap `Cv` satisfies
`velocityTailSizeExponent d L + 2 ≤ 2·Cv`, and a solution bound `Bbar` and the target power `N`
are fixed before the threshold, which is the weighted assembly's threshold capped by
`memberTailThreshold d Γ β Bbar reserve N`. For every output the solution bound satisfies
`Bq ≤ Bbar`; the line count is supplied by the membership premise. The tail reads no link set.
The conclusion is that of the unweighted tail-absorbed assembly. -/
theorem exists_actual_word_full_assembly_tail_absorbed_of_weighted_sectorB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth)
    (Cv beta gamma betaFull reserve Bbar : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40)
    (reservePositive : 0 < reserve) (reserveUpper : reserve ≤ 1)
    (reserveRoom : betaFull + 5 * reserve ≤ beta)
    (capRoom : (velocityTailSizeExponent d layers : ℝ) + 2 ≤ 2 * Cv) (N : ℕ) :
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
        ∀ (Bq : ℝ), 0 ≤ Bq → Bq ≤ Bbar →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (A : Leaf output.word → Finset source.molecule.data.incidence.Link)
          (Csec : Leaf output.word → ℝ≥0∞), (∀ leaf, Csec leaf ≠ ⊤) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d),
            wordPairingB output leaf (select leaf) noTwo choices schedule input.presentations theta
              (fun obs => sourceLinkWeightB input (A leaf) obs.2 *
                Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p dimension two
                  f0 finite output leaf (select leaf) noTwo choices orientations theta beta Bq
                    alpha Cv obs) ≤ Csec leaf) →
          ∀ sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization,
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, coveredWeightedPlusPayload p dimension two f0 finite input betaFull state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon) ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal B * Csec leaf *
              ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                    source.molecule.data.incidence.atomCount *
                  |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                    ((Finset.univ \ selectedTerminalComponentsB
                      (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ))) *
              endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                collisionSphereMeasure d)) Set.univ +
            ENNReal.ofReal (p.epsilon ^ N) := by
  obtain ⟨epsilon0, positive, main⟩ := exists_actual_word_full_assembly_of_weighted_sectorB
    layers Gamma Delta Cv beta gamma betaFull reserve dimension betaPositive gammaPositive
      gammaUpper gammaReserve reservePositive reserveUpper reserveRoom
  refine ⟨min epsilon0 (memberTailThreshold d Gamma beta Bbar reserve N),
    lt_min positive (memberTailThreshold_pos d Gamma beta Bbar reserve N), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, bOne, clocks, perOutput⟩ := main p dimensionEq layersEq GammaEq
    (small.trans (min_le_left _ _)) two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative BqBound solutionBound A Csec finiteSec sector sourceSchedule
  exact (perOutput output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative solutionBound A Csec finiteSec sector sourceSchedule).trans
      (add_le_add le_rfl (normalized_velocityTail_le_epsilon_pow_of_member p dimension
        dimensionEq layersEq GammaEq two f0 finite source input capLayer member Cv beta betaFull
        reserve Bbar betaPositive reservePositive reserveRoom capRoom N q ell before highest T
        horizon Bq BqNonnegative BqBound solutionBound sourceSchedule
        (small.trans (min_le_right _ _))))

/-- **The unweighted tail-absorbed assembly is the case of no links.** The statement of
`Section92ActualCoveredWordVelocityTailB.exists_actual_word_full_assembly_tail_absorbed_of_sectorB`,
proved from `exists_actual_word_full_assembly_tail_absorbed_of_weighted_sectorB` with
`A = fun _ => ∅` (`sourceLinkWeightB_empty_mul`). -/
theorem exists_actual_word_full_assembly_tail_absorbed_of_unweighted_sectorB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth)
    (Cv beta gamma betaFull reserve Bbar : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40)
    (reservePositive : 0 < reserve) (reserveUpper : reserve ≤ 1)
    (reserveRoom : betaFull + 5 * reserve ≤ beta)
    (capRoom : (velocityTailSizeExponent d layers : ℝ) + 2 ≤ 2 * Cv) (N : ℕ) :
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
        ∀ (Bq : ℝ), 0 ≤ Bq → Bq ≤ Bbar →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (Csec : Leaf output.word → ℝ≥0∞), (∀ leaf, Csec leaf ≠ ⊤) →
          (∀ (leaf : Leaf output.word)
            (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf (select leaf) noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf (select leaf) noTwo).2 d),
            wordPairingB output leaf (select leaf) noTwo choices schedule input.presentations theta
              (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p dimension two
                f0 finite output leaf (select leaf) noTwo choices orientations theta beta Bq alpha
                  Cv) ≤ Csec leaf) →
          ∀ sourceSchedule : source.molecule.data.incidence.Definition73AtomLinearization,
            (ENNReal.ofReal (definition73AssociatedEpsilonFactor
                d source.molecule.data.incidence p.epsilon) *
              ∫⁻ state, coveredWeightedPlusPayload p dimension two f0 finite input betaFull state
                ∂sourceSchedule.definition73ScheduledRegularJointMeasure input.presentations
                  p.epsilon) ≤
            ∑ leaf : Leaf output.word, ENNReal.ofReal B * Csec leaf *
              ENNReal.ofReal
                (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                    source.molecule.data.incidence.atomCount *
                  |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                    ((Finset.univ \ selectedTerminalComponentsB
                      (outputCoSpineBCore output leaf (select leaf) noTwo).2).card : ℝ))) *
              endDyadicConstant d reserve ^ source.molecule.data.incidence.endEdges.card *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf (select leaf) noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf (select leaf) noTwo).2) =>
                collisionSphereMeasure d)) Set.univ +
            ENNReal.ofReal (p.epsilon ^ N) := by
  obtain ⟨epsilon0, positive, main⟩ :=
    exists_actual_word_full_assembly_tail_absorbed_of_weighted_sectorB layers Gamma Delta Cv beta
      gamma betaFull reserve Bbar dimension betaPositive gammaPositive gammaUpper gammaReserve
      reservePositive reserveUpper reserveRoom capRoom N
  refine ⟨epsilon0, positive, ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, bOne, clocks, perOutput⟩ := main p dimensionEq layersEq GammaEq small
    two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative BqBound solutionBound Csec finiteSec sector
  refine perOutput output select noTwo separated tau_same q ell before highest T horizon Bq
    BqNonnegative BqBound solutionBound (fun _ => ∅) Csec finiteSec ?_
  intro leaf alpha choices orientations schedule theta
  rw [sourceLinkWeightB_empty_mul input]
  exact sector leaf alpha choices orientations schedule theta

end Assembly

end

end Boltzmann.Estimates.Section92ActualLinkWeightedFullAssemblyB
