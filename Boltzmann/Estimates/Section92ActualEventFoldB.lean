module

public import Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEventB

/-!
# The extended fold with per-node costs

Locked arXiv:2408.07818v3, (9.75)–(9.80) (printed pp. 88–89), with the local
bounds (9.78) of Propositions 9.1–9.3 (pp. 76–82).

The extended fold (`Section92ActualCanonicalCThreeNativeEventB`) carries the
Gaussian inventory along the actual extended prefix with the literal node
cost of every node (the layer clock window at a kept `{3}` node, the full
isolated mass at an isolated node, Proposition 9.3(2) at a `{33B}` node).
The (9.78) gains of the good components are event costs: a smaller clock
window at a good `{3}` node, an event mass at an isolated node. This module
separates the fold from the choice of node costs.

* `PrefixNodeTransferB … n more c`: the inventory of the actual prefix at
  `n`, with any finite constant `C`, gives the inventory at `n + 1` with
  constant `c * C`.
* `gaussian_inventory_of_node_transfersB`: node transfers with costs
  `cost j` at every index fold to the inventory at every guarded index with
  constant `C₀ * ∏ j < n, cost j` from an initial inventory `C₀`.
* `actual_prefix_default_transferB`: the literal node cost
  `actualPrefixGaussianStepCostB … n` is a node transfer (the inductive step
  of the extended fold, for an arbitrary finite constant).

Event transfers (the (9.78) per-step bounds) enter as further instances of
`PrefixNodeTransferB` at the nodes where they apply.

Nonclaims: no event bound is proved here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualEventFoldB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualOriginalPrefixTransitionReadbackB Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalPrefixJointB2 Section92ActualSelectedAtomsB
open Section92ActualWordPairingB Section92ActualCanonicalCThreeNativeEventB
open scoped ENNReal

noncomputable section

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A node transfer of the actual extended prefix** at index `n` with cost
`c`: the inventory at `n` with any finite constant gives the inventory at
`n + 1` with the constant multiplied by `c`. -/
def PrefixNodeTransferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (c : ℝ≥0∞) : Prop :=
  ∀ C : ℝ≥0∞,
    GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta q ell before highest n
        (Or.inl (Nat.lt_of_succ_lt more))).1 gamma
      (coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq alpha Cv) C →
    GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta q ell before highest (n + 1)
        (Or.inl more)).1 gamma
      (coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq alpha Cv) (c * C)

/-- **The fold with per-node costs.** Node transfers with costs `cost j`
at every index fold an initial inventory `C₀` to the inventory at every
guarded index with constant `C₀ * ∏ j < n, cost j`. -/
theorem gaussian_inventory_of_node_transfersB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq gamma : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (cost : ℕ → ℝ≥0∞)
    (transfer : ∀ n (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv n more (cost n))
    (C₀ : ℝ≥0∞)
    (initial : GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta q ell before highest 0
        (Or.inr rfl)).1 gamma
      (coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq alpha Cv) C₀) :
    ∀ (n : ℕ) (guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0),
      GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output leaf select
          noTwo choices orientations schedule theta beta q ell before highest n guard).1 gamma
        (coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
          choices orientations schedule theta beta Bq alpha Cv)
        (C₀ * ∏ j ∈ Finset.range n, cost j) := by
  intro n
  induction n with
  | zero =>
      intro guard
      simpa only [Finset.range_zero, Finset.prod_empty, mul_one] using initial
  | succ index previous =>
      intro guard
      have more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length :=
        guard.resolve_right (by omega)
      have step := transfer index more (C₀ * ∏ j ∈ Finset.range index, cost j)
        (previous (Or.inl (Nat.lt_of_succ_lt more)))
      rw [Finset.prod_range_succ]
      have reorder : cost index * (C₀ * ∏ j ∈ Finset.range index, cost j) =
          C₀ * ((∏ j ∈ Finset.range index, cost j) * cost index) := by ac_rfl
      rw [← reorder]
      exact step

/-- **The literal node cost is a node transfer**: the inductive step of the
extended fold, for an arbitrary finite constant. -/
theorem actual_prefix_default_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaPositive : 0 < gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ)
    (nodeMass : ThirtyThreeBNodeMass p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq q ell before highest alpha Cv M)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations schedule
      theta beta Bq gamma q ell before highest alpha Cv index more
      (actualPrefixGaussianStepCostB p output leaf select noTwo gamma alpha Cv M index) := by
  intro C previousInventory
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  let Q := coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta
  let originalSupport := fun original nonzero =>
    covered_weighted_graph_restored_nonzero_regularB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest original nonzero
  let actualRun := actualPrefixB p output leaf select noTwo choices theta Q originalSupport
  change GaussianInventoryAtB (actualRun index (Or.inl (Nat.lt_of_succ_lt more))).1 gamma G C
    at previousInventory
  change GaussianInventoryAtB (actualRun (index + 1) (Or.inl more)).1 gamma G (_ * C)
  let previous := actualRun index (Or.inl (by omega))
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
  let exposed := actual_build_prefix_headB output leaf select noTwo index more
  let node := Classical.choose exposed
  let remainder := Classical.choose_spec exposed
  let sameR := Classical.choose remainder
  let facts := Classical.choose_spec remainder
  let next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf :=
    Eq.mp (congrArg (fun R : FreeRemainder (output.word.target leaf.1) =>
      CoSpineBOn R.data R.wf) sameR)
        (actualBuildPrefixSpineB output leaf select noTwo (index + 1))
  let head := previous.1.reindexSpine facts.2.1
  have nodeRead := actual_prefix_step_readbackB p output leaf select noTwo choices theta Q
    originalSupport index more
  change ActualPrefixNodeCasesB R.data R.wf node ∧
    HEq next (actualBuildPrefixSpineB output leaf select noTwo (index + 1)) ∧
    HEq head previous.1 ∧ _ ∧
    AfterActualNodeReadbackB R node next p.epsilon head
      (actualRun (index + 1) (Or.inl more)).1 at nodeRead
  have liftEq : head.lift = previous.1.lift := by
    funext F scalar state
    exact CPSAtB.reindexSpine_lift facts.2.1 previous.1 F scalar state
  have measurableG : Measurable G :=
    (covered_speed_gaussian_same_lift_jointB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive q ell before highest
        T horizon Bq BqNonnegative solutionBound alpha Cv index previous.1.lift
          previous.2.joint).1
  have measurableHead : head.JointMeasurable := by
    intro F measurableF
    change Measurable (fun state : ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d R.data.incidence =>
      head.lift F state.1 state.2)
    rw [liftEq]
    exact previous.2.joint_measurable F measurableF
  have sourceSupport : ∀ scalar state,
      head.lift (fun _ original => G original) scalar state ≠ 0 →
      (∀ atom, state ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet
        p.epsilon) ∧
      ∀ atom, state.2 atom ∈ Set.Ioo
        ((((source.molecule.data.layers.atomLayer
          ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
            (input.tau.1 : ℝ))
        (((source.molecule.data.layers.atomLayer
          ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
            (input.tau.1 : ℝ)) := by
    intro scalar state nonzero
    rw [liftEq] at nonzero
    exact covered_speed_gaussian_actual_prefix_source_supportB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q
        ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
          (Or.inl (by omega)) (fun _ _ => 1) scalar state
            (by simpa only [mul_one, previous, actualRun, Q, originalSupport, G,
              coveredWeightedActualPrefixB] using nonzero)
  have capped : ∀ scalar state,
      head.lift (fun _ original => G original) scalar state ≠ 0 →
      ∀ edge, ‖(state.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv := by
    intro scalar state nonzero
    rw [liftEq] at nonzero
    exact covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q
        ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
          (Or.inl (by omega)) (fun _ _ => 1) scalar state
            (by simpa only [mul_one, previous, actualRun, Q, originalSupport, G,
              coveredWeightedActualPrefixB] using nonzero)
  let a := fun atom : R.data.incidence.Atom =>
    (((source.molecule.data.layers.atomLayer
      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
        (input.tau.1 : ℝ)
  let b := fun atom : R.data.incidence.Atom =>
    ((source.molecule.data.layers.atomLayer
      ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
        (input.tau.1 : ℝ)
  let center := fun edge : R.data.incidence.Edge => latticePosition (alpha
    (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (source.molecule.data.incidence.lineOfEdge
        (actualPrefixSourceEdgeB p output leaf select noTwo index edge))))
  let radius := fun edge : R.data.incidence.Edge =>
    ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
      source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdgeB p output leaf select noTwo index edge))
  have boxed : ∀ scalar state,
      head.lift (fun _ original => G original) scalar state ≠ 0 →
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius := by
    intro scalar state nonzero
    rw [liftEq] at nonzero
    exact covered_speed_gaussian_actual_prefix_position_boxB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q
        ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
          (Or.inl (by omega)) (fun _ _ => 1) scalar state
            (by simpa only [mul_one, previous, actualRun, Q, originalSupport, G,
              coveredWeightedActualPrefixB] using nonzero)
  have thirtyThreeBMass : ∀ (selection : Finset R.data.incidence.Atom)
      (leaf33 : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
        (generalCutOutputData_wellFormed R.data R.wf selection false)),
      node = ⟨selection, fun free next => .thirtyThreeB selection leaf33 free next⟩ →
      ∃ S : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence),
        MeasurableSet S ∧
        (∀ scalar parent, head.lift (fun _ original => G original) scalar parent ≠ 0 →
          parent ∈ S) ∧
        ∀ free, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (generalCutOutputData R.data R.wf selection false).incidence p.epsilon) *
          leaf33.stepKernel R.full d p.epsilon free S ≤ ENNReal.ofReal M := by
    intro selection leaf33 nodeEq
    obtain ⟨S, measurableS, inS, mass⟩ := nodeMass index more selection leaf33 nodeEq
    refine ⟨S, measurableS, ?_, mass⟩
    intro scalar parent nonzero
    rw [liftEq] at nonzero
    exact inS scalar parent nonzero
  have headInventory : GaussianInventoryAtB head gamma G C :=
    gaussian_inventory_at_reindexB facts.2.1 previous.1 gamma G C previousInventory
  have folded := actual_node_gaussian_inventory_at_costB R node next head
    (actualRun (index + 1) (Or.inl more)).1 sameR nodeRead.2.1
      (by omega) p.epsilon gamma p.epsilon_positive gammaPositive G measurableG
        measurableHead (fun scalar state nonzero => (sourceSupport scalar state nonzero).1)
        a b (fun scalar state nonzero => (sourceSupport scalar state nonzero).2)
        center radius boxed (|Real.log p.epsilon| ^ Cv) capped M thirtyThreeBMass
        C headInventory nodeRead.2.2.2.2
  simpa only [actualPrefixGaussianStepCostB, dite_eq_left more, R, exposed, node,
    a, b, center, radius] using folded

end

end Boltzmann.Estimates.Section92ActualEventFoldB
