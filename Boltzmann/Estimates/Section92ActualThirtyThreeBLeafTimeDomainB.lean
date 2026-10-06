module

public import Boltzmann.Estimates.Section92ActualCanonicalPrefixJointB2
public import Boltzmann.Molecule.ActualPartialDeletionJointDomination
public import Boltzmann.Molecule.ComponentRestrictionTimeDomain
public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBReadback
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The strict time domain (7.5) at the leaf of every `{33B}` node of the actual prefix

Locked arXiv:2408.07818v3, Definition 7.3(3) with the strict associated
time domain (7.5) (printed pp. 64–65), the general cuts and their outputs of
Definitions 8.3, 8.11 and 8.12 (pp. 68–72), the deletion stage of
Definition 8.10 (p. 70) and Proposition 8.18 (p. 74), and the (9.75)/(9.78)
Gaussian payment of Section 9.2 (pp. 88–89).

The domain `definition73RealAssociatedTimeDomain layers tau` consists of
the clocks lying in their open layer windows `((k - 1) tau, k tau)` and
decreasing along every parent bond.

* `generalCutOutputState_time_domain`: for every actual general cut, every
  selection and both sides, the output state read from an original state
  in the domain of `data.layers` lies in the domain of the output layers.
  Each output atom keeps its original clock and layer, and every output
  parent bond is a nonempty original parent chain
  (`GeneralCutParent.generalCutRaw_parent_original_transGen`), so the
  original chronology gives the output chronology. The free reader
  `ActualNativeKeptFreeReadback.freeReader` (side `true`,
  `freeReader_time_domain`) and the fixed-output reader
  `ThirtyThreeB.leafReader` (side `false`, `leafReader_time_domain`) are
  this output state.
* `actual_build_prefix_time_domainB`: a target state of a word leaf in the
  domain of the target layers gives, at every guarded prefix index, a prefix
  state `actualBuildPrefixStateB … n` in the domain of the layers of the
  prefix remainder `actualBuildPrefixFreeRemainderB … n`. Each step is the
  literal free reader of the peel node's own cut (`actual_build_prefix_headB`).
* `covered_speed_gaussian_actual_prefix_time_domainB`: every state at which
  the SAME weighted prefix lift `coveredWeightedActualPrefixB` of the
  Gaussian test `coveredSpeedGaussianGraphRestoredTestB` does not vanish lies
  in the domain of the prefix remainder's layers, with the original width
  `input.tau`. The support is derived through the lift's own zero and joint
  laws from the original source: a nonzero original PLUS density forces the
  original clocks into (7.5), and the actual deletion trace keeps (7.5)
  (`ODeletionPrefix.stateTransport_mem_realTimeDomain`).
* `covered_speed_gaussian_actual_prefix_leaf_time_domainB`: for every such
  parent state and every selection of the prefix remainder (in particular
  the selection of a `{33B}` node of the prefix, with its fixed leaf), the
  leaf state `ThirtyThreeB.leafReader R.data R.wf σ d parent` lies in the
  domain of the fixed output's layers.

## Nonclaims

No measure, kernel, mass bound or estimate is stated, and no existing
statement is changed. Nothing is claimed off the nonzero support of the
lift; the prefix guard is the one of `actualPrefixB`. The node equation of
a `{33B}` head is not needed, so the leaf statement holds for every
selection and makes no claim about which node the prefix exposes.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeBLeafTimeDomainB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Boltzmann.Kinetic
open HardSphere.Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word ActualNativeFreeSpine
open MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn ChoicesB OrientationsB AnglesB)
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualGeneralFreeFullness
open MoleculeData.GeneralCutOutputFactors
open RawIncidence.OvSegment.GeneralCutParent RawIncidence.OvSegment.GeneralCutOriginalFactors
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2
open scoped ENNReal

noncomputable section

/-! ## One actual cut -/

/-- **The strict time domain (7.5) descends to every actual cut output.** The
output state of a general cut, read from an original state whose clocks lie in
the domain of the original layers, has its clocks in the domain of the
output's layers, on either side. -/
theorem generalCutOutputState_time_domain (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (side : Bool) (tau : PositiveLayerWidth) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    (generalCutOutputState data wf selection side
        (generalCutOriginalState wf.linePathWellFormed wf.parentAcyclic selection state)).2 ∈
      definition73RealAssociatedTimeDomain (generalCutOutputData data wf selection side).layers
        tau := by
  have whole : state.2 ∈ definition73RealAssociatedTimeDomain
      (generalCutData data wf selection).layers tau := by
    refine ⟨domain.1, ?_⟩
    intro parent child relation
    have chain := generalCutRaw_parent_original_transGen wf.linePathWellFormed wf.parentAcyclic
      selection parent child relation
    clear relation
    induction chain with
    | single step => exact domain.2 _ _ step
    | tail _ step ih => exact (domain.2 _ _ step).trans ih
  exact (generalCutOutputRealization data wf selection side).pullbackRealAtomTimes_mem_realAssociatedTimeDomain
    tau state.2 whole

/-- The free output read through the actual cut keeps (7.5). -/
theorem freeReader_time_domain (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (tau : PositiveLayerWidth) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    (ActualNativeKeptFreeReadback.freeReader data wf selection d state).2 ∈
      definition73RealAssociatedTimeDomain (generalCutOutputData data wf selection true).layers
        tau :=
  generalCutOutputState_time_domain data wf selection true tau state domain

/-- The fixed output read through the actual cut (the leaf of a `{33B}` node)
keeps (7.5). -/
theorem leafReader_time_domain (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) (tau : PositiveLayerWidth) {d : ℕ}
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    (ThirtyThreeB.leafReader data wf selection d state).2 ∈
      definition73RealAssociatedTimeDomain (generalCutOutputData data wf selection false).layers
        tau :=
  generalCutOutputState_time_domain data wf selection false tau state domain

/-! ## The actual extended prefix -/

-- the private transport_prefix_spine_facts of Section92ActualThirtyThreeBPrefixSeparation,
-- for a property of the remainder and state only
private theorem transport_prefix_time_domain {target : MoleculeData} {d : ℕ}
    (tau : PositiveLayerWidth) {first second : FreeRemainder target}
    (sameRemainder : first = second)
    {firstState : Definition73AllEdgeRealAssociatedVariables d first.data.incidence}
    {secondState : Definition73AllEdgeRealAssociatedVariables d second.data.incidence}
    (sameState : HEq firstState secondState)
    (facts : secondState.2 ∈ definition73RealAssociatedTimeDomain second.data.layers tau) :
    firstState.2 ∈ definition73RealAssociatedTimeDomain first.data.layers tau := by
  cases sameRemainder
  cases sameState
  exact facts

section Prefix

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **(7.5) along the actual extended build prefix.** A target state of a word
leaf in the strict time domain of the target layers gives, at every guarded
prefix index, a prefix state in the strict time domain of the layers of the
prefix remainder. -/
theorem actual_build_prefix_time_domainB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (tau : PositiveLayerWidth)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (domain : state.2 ∈ definition73RealAssociatedTimeDomain
      (output.word.target leaf.1).layers tau)
    (n : ℕ) (guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    (actualBuildPrefixStateB output leaf select noTwo n d state).2 ∈
      definition73RealAssociatedTimeDomain
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.layers tau := by
  have prefixes : ∀ index,
      index < (refinePlanB select (outputMolecule output.word leaf)).length ∨ index = 0 →
      (actualBuildPrefixStateB output leaf select noTwo index d state).2 ∈
        definition73RealAssociatedTimeDomain
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.layers tau := by
    intro index
    induction index with
    | zero =>
        intro _
        exact domain
    | succ index previous =>
        intro valid
        have more : index + 1 <
            (refinePlanB select (outputMolecule output.word leaf)).length := by
          rcases valid with before | zero
          · exact before
          · omega
        have inherited := previous (Or.inl (Nat.lt_of_succ_lt more))
        obtain ⟨node, sameR, -, -, readEq⟩ :=
          actual_build_prefix_headB output leaf select noTwo index more
        let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
        exact transport_prefix_time_domain tau sameR (readEq d state)
          (freeReader_time_domain R.data R.wf node.selection tau
            (actualBuildPrefixStateB output leaf select noTwo index d state) inherited)
  exact prefixes n guard

end Prefix

/-! ## The support of the SAME weighted prefix lift -/

section Support

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- A target state at which the Gaussian test does not vanish reads, at every
guarded prefix index, a prefix state in (7.5). The original clocks are in (7.5)
because the original PLUS density does not vanish, and the actual deletion
trace keeps (7.5). -/
private theorem actual_prefix_original_time_domainB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv state ≠ 0) :
    (actualBuildPrefixStateB output leaf select noTwo n d state).2 ∈
      definition73RealAssociatedTimeDomain
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.layers input.tau := by
  let trace := output.word.trace leaf.1
  let original := ActualODeletionContactReconstruction.prefixContactExpansion trace
    input.presentations p.epsilon state
  have nonzeroQ : coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta state ≠ 0 := by
    intro zeroQ
    exact nonzero (speed_gaussian_restored_zero_of_weighted_zeroB p hd two f0 finite output leaf
      select noTwo choices orientations schedule theta beta Bq alpha Cv q ell before highest state
        zeroQ)
  have qualified :=
    Section92ActualCoveredRestoredWordGaussianB.restored_coveredWeightedPlusPayload_nonzero_readbackB
      p hd two f0 finite input beta q ell before highest output leaf select noTwo choices
        orientations theta schedule state nonzeroQ
  have domain : original.2 ∈ definition73RealAssociatedTimeDomain
      source.molecule.data.layers input.tau := by
    by_contra outside
    apply qualified.1.1.1
    unfold QualifiedSourceInput.originalPlusQ
    have outsideInput :
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm
          original).2 ∉ definition73RealAssociatedTimeDomain
            source.molecule.data.layers input.tau := outside
    rw [ite_eq_right outsideInput, mul_zero]
  have targetDomain : state.2 ∈ definition73RealAssociatedTimeDomain
      (output.word.target leaf.1).layers input.tau := by
    have transported := trace.stateTransport_mem_realTimeDomain input.tau original domain
    rwa [qualified.2.2] at transported
  exact actual_build_prefix_time_domainB output leaf select noTwo input.tau state targetDomain
    n bound

/-- **The SAME extended Gaussian prefix lift is supported in (7.5).** Every state
at which the actual weighted prefix lift of the Gaussian test does not vanish
has its clocks in the strict time domain of the prefix remainder's layers, with
the original width. The support is derived through this current's own zero and
joint laws; it is not an added premise. -/
theorem covered_speed_gaussian_actual_prefix_time_domainB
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
      state.2 ∈ definition73RealAssociatedTimeDomain
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.layers input.tau := by
  intro packet G H scalar state nonzero
  have joint := (covered_speed_gaussian_same_lift_jointB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv n packet.1.lift packet.2.joint).2
  exact packet.1.support packet.2.zero G (actualBuildPrefixStateB output leaf select noTwo n d)
    joint
    (fun current => current.2 ∈ definition73RealAssociatedTimeDomain
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.layers input.tau)
    (fun original sourceNonzero => actual_prefix_original_time_domainB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta beta Bq q ell before highest alpha Cv
        n bound original sourceNonzero)
    H scalar state nonzero

/-- **The leaf of a `{33B}` prefix node is supported in (7.5).** Every parent
state at which the SAME weighted prefix lift of the Gaussian test does not
vanish reads, through the fixed-output reader of the cut by any selection of
the prefix remainder (in particular the selection of a `{33B}` node), a leaf
state with its clocks in the strict time domain of the fixed output's layers. -/
theorem covered_speed_gaussian_actual_prefix_leaf_time_domainB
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
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n bound
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar parent,
        packet.1.lift (fun b original => G original * H b original) scalar parent ≠ 0 →
      (ThirtyThreeB.leafReader R.data R.wf selection d parent).2 ∈
        definition73RealAssociatedTimeDomain
          (generalCutOutputData R.data R.wf selection false).layers input.tau := by
  intro R packet G H scalar parent nonzero
  exact leafReader_time_domain R.data R.wf selection input.tau parent
    (covered_speed_gaussian_actual_prefix_time_domainB p hd two f0 finite output leaf select
      noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest
        T horizon Bq BqNonnegative solutionBound alpha Cv n bound H scalar parent nonzero)

end Support

end

end Boltzmann.Estimates.Section92ActualThirtyThreeBLeafTimeDomainB
