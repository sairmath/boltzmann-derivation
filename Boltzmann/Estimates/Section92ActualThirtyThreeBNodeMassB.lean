module

public import Boltzmann.Estimates.Section92ActualThirtyThreeBLeafSupportSet
public import Boltzmann.Estimates.Section92ActualThirtyThreeBLeafTimeDomainB
public import Boltzmann.Estimates.Section92ActualThirtyThreeBNodeSeparationB
public import Boltzmann.Estimates.Section92ActualThirtyThreeBLeafSupport
public import Boltzmann.Estimates.Section92ThirtyThreeBLeafKernelMass
public import Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEventB
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The `{33B}` node mass of the extended fold

Locked arXiv:2408.07818v3, Proposition 9.3(2) with the lower gaps (9.23)
(printed pp. 78–82), the bounded sector (9.68)–(9.70) (p. 88), (9.77)–(9.78)
(p. 89), and Proposition 12.18, Stage 6 (p. 169).

The extended fold (`Section92ActualCanonicalCThreeNativeEventB`) pays every
`{33B}` node of the actual prefix through `ThirtyThreeBNodeMass`: a measurable
set carrying the support of the prefix lift on which the node's step kernel,
with the leaf's epsilon factor, has mass at most `M`. This module produces it
with `M = ε ^ υ · |log ε| ^ K`, `K = leafKernelMassLogExponent d Cv`.

* The set is the reader preimage of the leaf's Proposition 9.3(2) support set
  `leafSupportSet` (velocity cap `|log ε| ^ Cv`, the leaf's time domain at the
  input's layer width, the (9.23) gaps at the leaf's two atoms).
* Every parent with a nonzero lift lies in it: the parent is regular and
  separated (`covered_speed_gaussian_actual_prefix_separatedB`), capped
  (`covered_speed_gaussian_actual_prefix_velocity_capB`), and its leaf state
  is capped (`leafReader_capped`), in the leaf's time domain
  (`covered_speed_gaussian_actual_prefix_leaf_time_domainB`) and carries the
  gaps (`covered_speed_gaussian_actual_prefix_leaf_gapsB`). The (9.23) input is
  `ThirtyThreeBSeparatedOnRestrictionCore output`, which Proposition 9.7's export
  supplies (`thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore`).
* The mass is FRONT's pointwise Proposition 9.3(2) bound of the leaf kernel
  (`Section92ThirtyThreeBLeafKernelMass.twoSidedLeaf_kernel_mass_le`) for the
  indicator of the support set, read through the step kernel
  (`stepKernel_leafSupport_mass_le`).

Nonclaims: no rate; the epsilon thresholds are the explicit ones of the leaf
kernel bound and of the Case 3 geometry, assumed as hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeBNodeMassB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Boltzmann.Kinetic
open HardSphere.Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn ChoicesB OrientationsB AnglesB
  TwoSidedLeaf leafReader measurable_leafReader nonserialThreshold)
open MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualNativeFreeSpine
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualThirtyThreeBPrefixSeparation
open Section92ActualCanonicalCThreeNativeEventB Section92ActualThirtyThreeBLeafSupportSet
open Section92ActualThirtyThreeBLeafTimeDomainB Section92ActualThirtyThreeBNodeSeparationB
open Section92ThirtyThreeBLeafKernelMass
open scoped ENNReal

noncomputable section

section Leaf

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- The higher atom of a `{33B}` leaf is the first atom of its pair. -/
theorem higherAtom_eq_atomPair_fst (leaf : TwoSidedLeaf L lwf) :
    leaf.higherAtom = (TwoSidedLeaf.atomPair leaf).1 := by
  cases leaf with
  | serial g => cases g <;> rfl
  | nonserial g => rfl

/-- The lower atom of a `{33B}` leaf is the second atom of its pair. -/
theorem lowerAtom_eq_atomPair_snd (leaf : TwoSidedLeaf L lwf) :
    leaf.lowerAtom = (TwoSidedLeaf.atomPair leaf).2 := by
  cases leaf with
  | serial g => cases g <;> rfl
  | nonserial g => rfl

/-- Below the Case 3 threshold every `{33B}` leaf is small. -/
theorem small_of_le_nonserialThreshold (leaf : TwoSidedLeaf L lwf) {d : ℕ} {epsilon : ℝ}
    (small : epsilon ≤ nonserialThreshold d) : leaf.Small d epsilon := by
  cases leaf with
  | serial g => trivial
  | nonserial g => exact small

/-- **Proposition 9.3(2) on the support set**: the leaf's epsilon factor times
the leaf kernel's mass of `leafSupportSet` is at most
`ε ^ υ · |log ε| ^ leafKernelMassLogExponent d Cv`. -/
theorem leafSupport_kernel_mass_le (leaf : TwoSidedLeaf L lwf) {d : ℕ} (hd : 2 ≤ d)
    (tau : PositiveLayerWidth) (Cv : ℝ) {epsilon : ℝ} (he : 0 < epsilon)
    (hsmall : epsilon ≤ leafKernelMassEpsilonThreshold d hd tau)
    (hnonserial : epsilon ≤ nonserialThreshold d)
    (pair : PhasePoint d × PhasePoint d) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d L.incidence epsilon) *
        ∫⁻ state, (leafSupportSet leaf d epsilon (|Real.log epsilon| ^ Cv) tau).indicator 1 state
          ∂leaf.kernel d epsilon pair ≤
      ENNReal.ofReal (epsilon ^ RawIncidence.upsilon d *
        |Real.log epsilon| ^ leafKernelMassLogExponent d Cv) := by
  have measurableSet := measurableSet_leafSupportSet (d := d) leaf epsilon
    (|Real.log epsilon| ^ Cv) tau
  apply twoSidedLeaf_kernel_mass_le leaf hd tau Cv he hsmall
    (small_of_le_nonserialThreshold leaf hnonserial) _ (measurable_one.indicator measurableSet)
  · intro state
    exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
  · intro state nonzero
    obtain ⟨capped, domain, gap, gaps⟩ := Set.mem_of_indicator_ne_zero nonzero
    refine ⟨capped, domain, ?_, gaps⟩
    rw [higherAtom_eq_atomPair_fst, lowerAtom_eq_atomPair_snd]
    exact gap

end Leaf

section Covered

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The `{33B}` node mass of the extended fold.** Under (9.23) on GAIN's
goodness restriction for the `{33B}` components of the word (supplied by
Proposition 9.7's lower no-weak export) and below the explicit thresholds of
the leaf kernel bound and of the Case 3 geometry, every `{33B}` node of the
actual prefix has, on a measurable set carrying the support of the SAME prefix
lift, the step-kernel mass `ε ^ υ · |log ε| ^ leafKernelMassLogExponent d Cv`
with the leaf's epsilon factor. -/
theorem thirtyThreeBNodeMass_of_restriction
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
    (separated : ThirtyThreeBSeparatedOnRestrictionCore output)
    (hsmall : p.epsilon ≤ leafKernelMassEpsilonThreshold d hd input.tau)
    (hnonserial : p.epsilon ≤ nonserialThreshold d) :
    ThirtyThreeBNodeMass p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq q ell before highest alpha Cv
      (p.epsilon ^ RawIncidence.upsilon d *
        |Real.log p.epsilon| ^ leafKernelMassLogExponent d Cv) := by
  intro n more selection leaf33 nodeEq
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let S := leafSupportSet leaf33 d p.epsilon (|Real.log p.epsilon| ^ Cv) input.tau
  refine ⟨leafReader R.data R.wf selection d ⁻¹' S,
    measurable_leafReader R.data R.wf selection d (measurableSet_leafSupportSet leaf33 _ _ _),
    ?_, ?_⟩
  · intro scalar parent nonzero
    have nonzero' := nonzero
    rw [show (fun (_ : ℝ≥0∞) original =>
        coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
          choices orientations schedule theta beta Bq alpha Cv original) =
        (fun b original =>
          coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
            choices orientations schedule theta beta Bq alpha Cv original *
          (fun (_ : ℝ≥0∞) (_ : Definition73AllEdgeRealAssociatedVariables d
            (output.word.target leaf.1).incidence) => (1 : ℝ≥0∞)) b original) from by
          funext b original
          rw [mul_one]] at nonzero'
    have regular := (covered_speed_gaussian_actual_prefix_separatedB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv separated n
          (Or.inl (Nat.lt_of_succ_lt more)) _ scalar parent nonzero').1
    have capped := covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv n
          (Or.inl (Nat.lt_of_succ_lt more)) _ scalar parent nonzero'
    have domain := covered_speed_gaussian_actual_prefix_leaf_time_domainB p hd two f0 finite
      output leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q
        ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n
          (Or.inl (Nat.lt_of_succ_lt more)) selection _ scalar parent nonzero'
    have gaps := covered_speed_gaussian_actual_prefix_leaf_gapsB p hd two f0 finite output leaf
      select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
        highest T horizon Bq BqNonnegative solutionBound alpha Cv separated n more selection
          leaf33 nodeEq _ scalar parent nonzero'
    exact ⟨Section92ActualThirtyThreeBLeafSupport.leafReader_capped leaf33 p.epsilon _ parent
      regular capped, domain, gaps.1, gaps.2⟩
  · intro free
    exact stepKernel_leafSupport_mass_le R.full leaf33 p.epsilon_positive _ input.tau _
      (leafSupport_kernel_mass_le leaf33 hd input.tau Cv p.epsilon_positive hsmall hnonserial)
      free

end Covered

end

end Boltzmann.Estimates.Section92ActualThirtyThreeBNodeMassB
