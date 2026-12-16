module

public import Boltzmann.Estimates.Section92ActualPrefixRestrictionSupportB
public import Boltzmann.Estimates.Section92ActualThirtyThreeBLeafTimeDomainB

/-!
# The clock bound and the time domain on the support of the actual extended prefix lift

Locked arXiv:2408.07818v3, Definition 7.3(3) with the strict associated time
domain (7.5) (printed pp. 64–65), Definition 9.4 and its support restriction
(p. 76, pp. 83–84), and the (9.78) node estimates of the fold (pp. 88–89).

Every clock of a prefix state on the support of the SAME weighted prefix lift
of the Gaussian test lies in an open layer window `((ℓ − 1) τ, ℓ τ)` of a
physical layer `ℓ ≤ ℓ_hi` of the source
(`covered_speed_gaussian_actual_prefix_source_supportB`); hence

* `covered_speed_gaussian_actual_prefix_clock_boundB`: `|t| ≤ max 1 ℓ_hi · τ`
  for every atom of the prefix remainder (`prefixClockHorizonB`), and
  `covered_speed_gaussian_actual_prefix_clock_supportB` adds the strict time
  domain of the prefix remainder's layers
  (`covered_speed_gaussian_actual_prefix_time_domainB`).
* `covered_speed_gaussian_actual_prefix_restriction_clockB`: the support lies
  in the prefix reading of a regular state `z` of the leaf's goodness
  restriction whose clocks lie in the source layer windows of the retained
  atoms, at EVERY atom of the leaf's target (also at the atoms already peeled
  off the prefix); `target_layer_val` reads these layers as the target's.

Both are derived through the lift's own zero and joint laws from the original
source, exactly as `covered_speed_gaussian_actual_prefix_restrictionB`.

Nonclaims: no event mass, no integral bound, no new premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualPrefixClockSupportB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Boltzmann.Kinetic
open HardSphere.Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn ChoicesB OrientationsB AnglesB)
open MoleculeData.GeneralCutComponents ActualProfileCutTree ActualNativeFreeSpine
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualThirtyThreeBNodeSeparationB
open Section92ActualThirtyThreeBLeafTimeDomainB
open scoped ENNReal

noncomputable section

/-! ## The clock horizon -/

/-- The clock horizon `max 1 ℓ_hi · τ` of a source with layer width `τ`. -/
def prefixClockHorizonB (source : InitialGainMolecule) (tau : PositiveLayerWidth) : ℝ :=
  max 1 (source.molecule.data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)

theorem prefixClockHorizonB_nonneg (source : InitialGainMolecule) (tau : PositiveLayerWidth) :
    0 ≤ prefixClockHorizonB source tau :=
  mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (NNReal.coe_nonneg _)

/-- A clock in the open window of a physical layer `ℓ ≤ ℓ_hi` is at most
`max 1 ℓ_hi · τ` in absolute value. -/
theorem abs_le_of_layer_window {ellHi layer : ℕ} (le : layer ≤ ellHi) {tau t : ℝ}
    (tauNonneg : 0 ≤ tau) (window : t ∈ Set.Ioo (((layer : ℝ) - 1) * tau) ((layer : ℝ) * tau)) :
    |t| ≤ max 1 (ellHi : ℝ) * tau := by
  obtain ⟨lower, upper⟩ := window
  have layerLe : (layer : ℝ) ≤ max 1 (ellHi : ℝ) :=
    (Nat.cast_le.mpr le).trans (le_max_right _ _)
  have oneLe : (1 : ℝ) ≤ max 1 (ellHi : ℝ) := le_max_left _ _
  have layerNonneg : (0 : ℝ) ≤ layer := Nat.cast_nonneg _
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- The value of a target layer is the value of the source layer of the
retained atom. -/
theorem target_layer_val {source target : MoleculeData} (trace : ODeletionPrefix source target)
    (atom : target.incidence.Atom) :
    ((target.layers.atomLayer atom).1 : ℕ) =
      (source.layers.atomLayer (trace.retainedAtomEmbedding atom)).1 := by
  obtain ⟨bounds, read⟩ := trace.atomLayer_retainedAtomEmbedding
  rw [read atom, AtomLayer.val_cast]

/-! ## The support of the prefix lift -/

section Support

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The clock bound on the support of the prefix lift**: every clock of a
prefix state at which the SAME weighted prefix lift of the Gaussian test
(times any `H`) does not vanish is at most `max 1 ℓ_hi · τ` in absolute
value. -/
theorem covered_speed_gaussian_actual_prefix_clock_boundB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n bound
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar state,
        packet.1.lift (fun b original => G original * H b original) scalar state ≠ 0 →
      ∀ atom, |state.2 atom| ≤ prefixClockHorizonB source input.tau := by
  intro packet G H scalar state nonzero atom
  have support := covered_speed_gaussian_actual_prefix_source_supportB p hd two f0 finite output
    leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound H scalar state nonzero
  exact abs_le_of_layer_window (AtomLayer.le_upper _) (NNReal.coe_nonneg _) (support.2 atom)

/-- **The clock support of the prefix lift**: the clock bound
`|t| ≤ max 1 ℓ_hi · τ` and the strict time domain (7.5) of the prefix
remainder's layers, with the original width `input.tau`. -/
theorem covered_speed_gaussian_actual_prefix_clock_supportB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n bound
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar state,
        packet.1.lift (fun b original => G original * H b original) scalar state ≠ 0 →
      (∀ atom, |state.2 atom| ≤ prefixClockHorizonB source input.tau) ∧
        state.2 ∈ definition73RealAssociatedTimeDomain
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.layers input.tau := by
  intro packet G H scalar state nonzero
  exact ⟨covered_speed_gaussian_actual_prefix_clock_boundB p hd two f0 finite output leaf select
      noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest
        T horizon Bq BqNonnegative solutionBound alpha Cv n bound H scalar state nonzero,
    covered_speed_gaussian_actual_prefix_time_domainB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive q ell before highest T
        horizon Bq BqNonnegative solutionBound alpha Cv n bound H scalar state nonzero⟩

/-- **The support of the prefix lift lies in the prefix reading of a regular
restriction state with physical clocks.** The state `z` of the leaf's
goodness restriction carries regular contact at every target atom and its
clocks in the source layer windows of the retained atoms, at EVERY target
atom (also at the atoms already peeled off the prefix). -/
theorem covered_speed_gaussian_actual_prefix_restriction_clockB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n bound
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar state,
        packet.1.lift (fun b original => G original * H b original) scalar state ≠ 0 →
      ∃ z ∈ (goodnessContext input output.word leaf).restriction,
        (∀ atom, z ∈ (canonicalFamily (output.word.trace leaf.1).target_wellFormed
          atom).definition73RegularContactStateSet p.epsilon) ∧
        (∀ atom, z.2 atom ∈ Set.Ioo
          ((((source.molecule.data.layers.atomLayer
            ((output.word.trace leaf.1).retainedAtomEmbedding atom)).val : ℝ) - 1) *
              (input.tau.1 : ℝ))
          (((source.molecule.data.layers.atomLayer
            ((output.word.trace leaf.1).retainedAtomEmbedding atom)).val : ℝ) *
              (input.tau.1 : ℝ))) ∧
        actualBuildPrefixStateB output leaf select noTwo n d z = state := by
  intro packet G H scalar state nonzero
  have joint := (covered_speed_gaussian_same_lift_jointB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv n packet.1.lift packet.2.joint).2
  let restricted := fun current : Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence =>
    ∃ z ∈ (goodnessContext input output.word leaf).restriction,
      (∀ atom, z ∈ (canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet p.epsilon) ∧
      (∀ atom, z.2 atom ∈ Set.Ioo
        ((((source.molecule.data.layers.atomLayer
          ((output.word.trace leaf.1).retainedAtomEmbedding atom)).val : ℝ) - 1) *
            (input.tau.1 : ℝ))
        (((source.molecule.data.layers.atomLayer
          ((output.word.trace leaf.1).retainedAtomEmbedding atom)).val : ℝ) *
            (input.tau.1 : ℝ))) ∧
      actualBuildPrefixStateB output leaf select noTwo n d z = current
  change restricted state
  refine packet.1.support packet.2.zero G (actualBuildPrefixStateB output leaf select noTwo n d)
    joint restricted ?_ H scalar state nonzero
  intro original sourceNonzero
  have nonzeroQ : coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta original ≠ 0 := by
    intro zeroQ
    exact sourceNonzero (speed_gaussian_restored_zero_of_weighted_zeroB p hd two f0 finite
      output leaf select noTwo choices orientations schedule theta beta Bq alpha Cv q ell before
        highest original zeroQ)
  exact ⟨original,
    covered_weighted_graph_restored_mem_restrictionB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest original nonzeroQ,
    covered_weighted_graph_restored_nonzero_regularB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest original nonzeroQ,
    covered_weighted_graph_restored_nonzero_clockB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest original nonzeroQ, rfl⟩

end Support

end

end Boltzmann.Estimates.Section92ActualPrefixClockSupportB
