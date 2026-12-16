module

public import Boltzmann.Estimates.Section92ActualCanonicalPrefixJointB2
public import Boltzmann.Estimates.Section92ActualThirtyThreeBPrefixSeparation
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBRestriction
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# (9.23) at the leaf state of every `{33B}` node, on the support of the actual prefix lift

Locked arXiv:2408.07818v3, Proposition 9.3(2) with all its cases and the
lower gaps (9.23) (printed pp. 78–82), and Proposition 12.18, Stage 6
(printed p. 169: the `{33B}` pieces lie in `M_D`, which has no weakly
degenerate atom or atom pair).

`Section92ActualThirtyThreeBPrefixSeparation` carries (9.23) from a regular
target state, separated at the two atoms of every `{33B}` component of the
word leaf, to the leaf state of every `{33B}` node of the actual extended
build prefix. Here that target hypothesis is supplied on the support of the
SAME weighted prefix lift `coveredWeightedActualPrefixB` of the Gaussian test
`coveredSpeedGaussianGraphRestoredTestB`, from (9.23) on GAIN's goodness
restriction (`ThirtyThreeBSeparatedOnRestrictionCore`).

* `covered_weighted_graph_restored_mem_restrictionB`: a target state at which
  the literal restored weighted Covered test does not vanish lies in GAIN's
  goodness restriction of its leaf. The readback
  `restored_coveredWeightedPlusPayload_nonzero_readbackB` puts the chart
  preimage of the reconstructed original state in
  `input.support ∩ originalCell input output.word leaf`, and the actual
  transport (`stageMap`) of that state is the chart preimage of the target
  state.
* `covered_speed_gaussian_actual_prefix_separatedB` (support form): every state
  at which the prefix lift of the Gaussian test (times any `H`) does not
  vanish is in regular contact for the canonical presentations of the prefix
  remainder and `SeparatedAt` every `{33B}` pair of the prefix spine. As for the
  velocity cap `covered_speed_gaussian_actual_prefix_velocity_capB`, this goes
  through the lift's own zero and joint laws (`CPSAtB.support`): at a target
  state with nonzero Gaussian test the weighted test is nonzero, so the target
  state is regular (`covered_weighted_graph_restored_nonzero_regularB`) and in
  the goodness restriction, hence separated at the `{33B}` components of the
  leaf output, hence at every `{33B}` pair of the word co-spine
  (`thirtyThreeBPairs_separated_of_components`), and its actual prefix state is
  regular and separated at every `{33B}` pair of the prefix spine
  (`actual_build_prefix_separatedB`).
* `actual_build_prefix_spine_of_thirtyThreeB_nodeB`: if the head node chosen by
  `actual_build_prefix_headB` is `⟨σ, fun free next => .thirtyThreeB σ ℓ free next⟩`
  (the form of the `{33B}` node hypothesis `ThirtyThreeBNodeMass`), the prefix
  spine is the `{33B}` co-spine node with selection `σ` and leaf `ℓ`.
* `covered_speed_gaussian_actual_prefix_leaf_separatedB`: at such a node, every
  parent state with nonzero lift reads, through the node's own leaf reader
  `leafReader R.data R.wf σ d`, a leaf state `SeparatedAt` the leaf's two atoms
  `TwoSidedLeaf.atomPair ℓ` (`leafReader_separatedAt_of_spine_eq`).
* `covered_speed_gaussian_actual_prefix_leaf_gapsB`: the same as the explicit
  gaps consumed by Proposition 9.3(2) (`TwoSidedLeaf.gaps_of_separatedAt`): the
  clock gap `ε ^ υ ≤ |t_F - t_G|` of the two atoms and, at every atom of the
  leaf, the velocity gap `ε ^ υ ≤ ‖v_e - v_e'‖` of any two distinct incident
  edges, `υ = RawIncidence.upsilon d`.

## Nonclaims

`ThirtyThreeBSeparatedOnRestrictionCore output` is a hypothesis; it is not derived
here. Its intended producer is GAIN's export `LowerNoWeakExportCore output`,
through `thirtyThreeBSeparatedOnRestriction_of_lowerNoWeakCore`
(`MixedFixedRootCompositionThirtyThreeBLowerNoWeak`, not imported here); no
producer of that export exists in this worktree. Nothing is claimed off the
support of the lift, and off `{33B}` nodes nothing new is claimed. No measure,
kernel mass, `ThirtyThreeBNodeMass` set, integral or rate is stated, and no
existing statement is changed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualThirtyThreeBNodeSeparationB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Boltzmann.Kinetic
open HardSphere.Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn ChoicesB OrientationsB AnglesB
  TwoSidedLeaf SeparatedAt leafReader)
open MoleculeData.GeneralCutComponents ActualGeneralFreeFullness
open ActualProfileCutTree ActualNativeFreeSpine
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualThirtyThreeBPrefixSeparation
open scoped ENNReal

noncomputable section

/-! ## The spine at a `{33B}` head node -/

/-- A head node of the `{33B}` form makes the head spine the `{33B}` co-spine
node with the same selection and leaf. -/
private theorem spine_eq_of_thirtyThreeB_node {target : MoleculeData}
    {R : FreeRemainder target} {spine : CoSpineBOn R.data R.wf} {node : PeelNodeB R.data R.wf}
    {selection : Finset R.data.incidence.Atom}
    {leaf33 : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
      (generalCutOutputData_wellFormed R.data R.wf selection false)}
    (nodeEq : node = ⟨selection, fun free next => .thirtyThreeB selection leaf33 free next⟩)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (spineEq : spine = ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩) :
    ∃ (free : CutTree (generalCutOutputData R.data R.wf selection true)
        (generalCutOutputData_wellFormed R.data R.wf selection true)) (later : CoSpineB free),
      spine = ⟨.cut selection free (.leaf _ _), .thirtyThreeB selection leaf33 free later⟩ := by
  subst nodeEq
  exact ⟨next.1, next.2, spineEq⟩

section Spine

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The spine of the actual prefix at a `{33B}` head node.** If the head node
chosen by `actual_build_prefix_headB` at `n` is the `{33B}` node with selection
`σ` and leaf `ℓ` (the form of `ThirtyThreeBNodeMass`), the prefix spine at `n`
is the `{33B}` co-spine node with selection `σ` and leaf `ℓ`. -/
theorem actual_build_prefix_spine_of_thirtyThreeB_nodeB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection : Finset
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (leaf33 : TwoSidedLeaf (generalCutOutputData
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false)
      (generalCutOutputData_wellFormed
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false))
    (nodeEq : Classical.choose (actual_build_prefix_headB output leaf select noTwo n more) =
      ⟨selection, fun free next => .thirtyThreeB selection leaf33 free next⟩) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    ∃ (free : CutTree (generalCutOutputData R.data R.wf selection true)
        (generalCutOutputData_wellFormed R.data R.wf selection true)) (next : CoSpineB free),
      actualBuildPrefixSpineB output leaf select noTwo n =
        ⟨.cut selection free (.leaf _ _), .thirtyThreeB selection leaf33 free next⟩ := by
  intro R
  obtain ⟨_, facts⟩ :=
    Classical.choose_spec (actual_build_prefix_headB output leaf select noTwo n more)
  exact spine_eq_of_thirtyThreeB_node nodeEq _ facts.2.1

end Spine

/-! ## The SAME weighted prefix lift of the Gaussian test -/

section Covered

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The support of the restored weighted Covered test lies in GAIN's goodness
restriction.** A target state at which the literal restored weighted test
does not vanish is the actual transport of an original state of the PLUS
support in the leaf's original cell. -/
theorem covered_weighted_graph_restored_mem_restrictionB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta state ≠ 0) :
    state ∈ (goodnessContext input output.word leaf).restriction := by
  obtain ⟨member, -, transport⟩ :=
    Section92ActualCoveredRestoredWordGaussianB.restored_coveredWeightedPlusPayload_nonzero_readbackB
      p hd two f0 finite input beta q ell before highest output leaf select noTwo choices
        orientations theta schedule state nonzero
  refine ⟨_, ⟨_, member, rfl⟩, ?_⟩
  change definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((output.word.trace leaf.1).target_isFull input.full)
    ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      ((output.word.trace leaf.1).target_isFull input.full)).symm
      ((output.word.trace leaf.1).stateTransport
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full
          ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm
            _)))) = state
  rw [MeasurableEquiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]
  exact transport

/-- **(9.23) on the support of the SAME prefix lift.** Every state at which the
weighted prefix lift of the Gaussian test (times any `H`) does not vanish is in
regular contact for the canonical presentations of the prefix remainder and is
separated at every `{33B}` pair of the prefix spine, given (9.23) on GAIN's
goodness restriction. The support is derived through the lift's own zero and
joint laws; it is not an added premise. -/
theorem covered_speed_gaussian_actual_prefix_separatedB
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
    (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n bound
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar state,
        packet.1.lift (fun b original => G original * H b original) scalar state ≠ 0 →
      (∀ atom, state ∈
        (canonicalFamily R.wf atom).definition73RegularContactStateSet p.epsilon) ∧
        ∀ pair ∈ thirtyThreeBPairs (actualBuildPrefixSpineB output leaf select noTwo n).2,
          SeparatedAt R.data.incidence d p.epsilon pair.1 pair.2 state := by
  intro R packet G H scalar state nonzero
  have joint := (covered_speed_gaussian_same_lift_jointB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv n packet.1.lift packet.2.joint).2
  let separatedSupport := fun current : Definition73AllEdgeRealAssociatedVariables d
      R.data.incidence =>
    (∀ atom, current ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet p.epsilon) ∧
    ∀ pair ∈ thirtyThreeBPairs (actualBuildPrefixSpineB output leaf select noTwo n).2,
      SeparatedAt R.data.incidence d p.epsilon pair.1 pair.2 current
  change separatedSupport state
  refine packet.1.support packet.2.zero G (actualBuildPrefixStateB output leaf select noTwo n d)
    joint separatedSupport ?_ H scalar state nonzero
  intro original sourceNonzero
  have nonzeroQ : coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta original ≠ 0 := by
    intro zeroQ
    exact sourceNonzero (speed_gaussian_restored_zero_of_weighted_zeroB p hd two f0 finite
      output leaf select noTwo choices orientations schedule theta beta Bq alpha Cv q ell before
        highest original zeroQ)
  have regular := covered_weighted_graph_restored_nonzero_regularB p hd two f0 finite output
    leaf select noTwo choices orientations schedule theta beta q ell before highest original
      nonzeroQ
  have member := covered_weighted_graph_restored_mem_restrictionB p hd two f0 finite output leaf
    select noTwo choices orientations schedule theta beta q ell before highest original nonzeroQ
  have targetSeparated := thirtyThreeBPairs_separated_of_components output leaf select noTwo
    original (separated leaf original member)
  exact actual_build_prefix_separatedB output leaf select noTwo original regular targetSeparated
    n bound

/-- **(9.23) at the leaf state of a `{33B}` node, on the support of the SAME
prefix lift.** At a head node of the `{33B}` form (that of
`ThirtyThreeBNodeMass`), every parent state at which the prefix lift of the
Gaussian test (times any `H`) does not vanish reads, through the node's own
leaf reader, a leaf state separated at the leaf's two atoms. -/
theorem covered_speed_gaussian_actual_prefix_leaf_separatedB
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
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection : Finset
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (leaf33 : TwoSidedLeaf (generalCutOutputData
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false)
      (generalCutOutputData_wellFormed
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false))
    (nodeEq : Classical.choose (actual_build_prefix_headB output leaf select noTwo n more) =
      ⟨selection, fun free next => .thirtyThreeB selection leaf33 free next⟩) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n
      (Or.inl (Nat.lt_of_succ_lt more))
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar parent,
        packet.1.lift (fun b original => G original * H b original) scalar parent ≠ 0 →
      SeparatedAt (generalCutOutputData R.data R.wf selection false).incidence d p.epsilon
        (TwoSidedLeaf.atomPair leaf33).1 (TwoSidedLeaf.atomPair leaf33).2
        (leafReader R.data R.wf selection d parent) := by
  intro R packet G H scalar parent nonzero
  have facts := covered_speed_gaussian_actual_prefix_separatedB p hd two f0 finite output leaf
    select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv separated n
        (Or.inl (Nat.lt_of_succ_lt more)) H scalar parent nonzero
  obtain ⟨free, next, spineEq⟩ := actual_build_prefix_spine_of_thirtyThreeB_nodeB output leaf
    select noTwo n more selection leaf33 nodeEq
  exact leafReader_separatedAt_of_spine_eq spineEq parent facts.1 facts.2

/-- **The (9.23) gaps of Proposition 9.3(2) at the leaf state of a `{33B}`
node, on the support of the SAME prefix lift**: the clock gap of the leaf's two
atoms and, at every atom of the leaf, the velocity gap of any two distinct
incident edges. -/
theorem covered_speed_gaussian_actual_prefix_leaf_gapsB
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
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection : Finset
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (leaf33 : TwoSidedLeaf (generalCutOutputData
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false)
      (generalCutOutputData_wellFormed
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false))
    (nodeEq : Classical.choose (actual_build_prefix_headB output leaf select noTwo n more) =
      ⟨selection, fun free next => .thirtyThreeB selection leaf33 free next⟩) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let L := generalCutOutputData R.data R.wf selection false
    let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n
      (Or.inl (Nat.lt_of_succ_lt more))
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar parent,
        packet.1.lift (fun b original => G original * H b original) scalar parent ≠ 0 →
      let state := leafReader R.data R.wf selection d parent
      p.epsilon ^ RawIncidence.upsilon d ≤
          |state.2 (TwoSidedLeaf.atomPair leaf33).1 - state.2 (TwoSidedLeaf.atomPair leaf33).2| ∧
        ∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge), edge ≠ edge' →
          (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
          (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
          p.epsilon ^ RawIncidence.upsilon d ≤ ‖(state.1 edge).2 - (state.1 edge').2‖ := by
  intro R L packet G H scalar parent nonzero state
  exact TwoSidedLeaf.gaps_of_separatedAt leaf33
    (covered_speed_gaussian_actual_prefix_leaf_separatedB p hd two f0 finite output leaf select
      noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest T
        horizon Bq BqNonnegative solutionBound alpha Cv separated n more selection leaf33 nodeEq
          H scalar parent nonzero)

end Covered

end

end Boltzmann.Estimates.Section92ActualThirtyThreeBNodeSeparationB
