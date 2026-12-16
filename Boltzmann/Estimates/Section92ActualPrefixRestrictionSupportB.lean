module

public import Boltzmann.Estimates.Section92ActualThirtyThreeBNodeSeparationB

/-!
# The goodness restriction on the support of the actual extended prefix lift

Locked arXiv:2408.07818v3, Definition 9.4 and its support restriction
(printed p. 76), the local bounds (9.78) of Propositions 9.1–9.3
(pp. 76–82, 89).

Every Definition 9.4 goodness or badness condition of a word leaf is a
property of all states of the leaf's goodness restriction
`(goodnessContext input output.word leaf).restriction` (the chart image of
the original PLUS support in the leaf's original cell). The (9.78) event
bounds of the fold need these conditions at the parent states of the actual
extended prefix, on the support of the SAME prefix lift.

* `covered_speed_gaussian_actual_prefix_restrictionB`: every prefix state at
  which the prefix lift of the Gaussian test (times any `H`) does not vanish
  is the prefix reading of a regular state of the goodness restriction.
* `covered_speed_gaussian_actual_prefix_timesNearB`: in particular a
  `TimesNear` condition of the restriction holds at the prefix state for the
  prefix atoms reading the two atoms.

Nonclaims: no event mass and no integral bound.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualPrefixRestrictionSupportB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Boltzmann.Kinetic
open HardSphere.Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn ChoicesB OrientationsB AnglesB
  TwoSidedLeaf SeparatedAt leafReader)
open MoleculeData.GeneralCutComponents ActualGeneralFreeFullness
open ActualProfileCutTree ActualNativeFreeSpine
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualThirtyThreeBNodeSeparationB
open scoped ENNReal

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The support of the actual extended prefix lift lies in the prefix
reading of the goodness restriction.** -/
theorem covered_speed_gaussian_actual_prefix_restrictionB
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
      choices orientations schedule theta beta q ell before highest original nonzeroQ, rfl⟩

/-- **A `TimesNear` condition of the goodness restriction at the prefix
state**, for the prefix atoms reading the two atoms. -/
theorem covered_speed_gaussian_actual_prefix_timesNearB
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
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0)
    (site earlier :
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (timesNear : (goodnessContext input output.word leaf).TimesNear
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site)
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom earlier)) :
    let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n bound
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar state,
        packet.1.lift (fun b original => G original * H b original) scalar state ≠ 0 →
      |state.2 site - state.2 earlier| ≤ RawIncidence.farThreshold d p.epsilon := by
  intro packet G H scalar state nonzero
  obtain ⟨z, member, regular, read⟩ := covered_speed_gaussian_actual_prefix_restrictionB p hd two
    f0 finite output leaf select noTwo choices orientations schedule theta tau_same beta
      betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound
        H scalar state nonzero
  have clocks := (actual_build_prefix_frame_source_readbackB output leaf select noTwo n d z
    regular).2.2
  rw [← read, clocks site, clocks earlier]
  exact timesNear z member

end

end Boltzmann.Estimates.Section92ActualPrefixRestrictionSupportB
