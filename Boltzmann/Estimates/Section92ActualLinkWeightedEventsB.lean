module

public import Boltzmann.Estimates.Section92ActualLinkAssignmentB
public import Boltzmann.Estimates.Section92ActualEventDispatchB

/-!
# Weighted event transfers of the extended fold and the initial-link splits

Locked arXiv:2408.07818v3: Definition 9.4(3a), (3e) (printed pp. 83–84),
Propositions 9.1(2)–(3), 9.2(1)–(4) (pp. 75–78), the fold (9.74)–(9.80) and
the remark before (9.78) (pp. 88–89): in the initial-link case of Proposition
9.2(3)–(4) one extracts `1_{e₁∼in e₂}` from `1_L^ε` and bounds
`I_{M_j} ∘ 1_{e₁∼in e₂}`.

The weighted fold (`Section92ActualLinkWeightedFoldB`) folds the inventory of
the Gaussian test `G₀` times a weight `H`. Its node transfers must be derived
from node-level steps that are generic in the test; an unweighted transfer
does not imply a weighted one. This module derives the weighted transfers of
the event dispatch (`Section92ActualEventDispatchB`) that do not read a link,
uniformly in the weight (`PrefixNodeUniformTransferB`: every measurable weight
`H ≤ 1`), and the link splits:

* `PrefixNodeWeightedTransferB` is monotone in its cost
  (`weighted_transfer_monoB`) and depends on the weights only through
  `G₀ · H` (`weighted_transfer_congrB`);
* uniform transfers: the literal cost (`uniform_literal_transferB`), the
  `TimesNear` window of a good `{3}` block (`uniform_timesNear_block_transferB`),
  a kept `{3}` node with a parent event (`uniform_kept_three_event_transferB`),
  the end-pair branch of a good `{3}` (`uniform_goodThree_pair_transferB`) and
  the bad `{4}` box of an isolated `{4}` block (`uniform_badFour_block_transferB`);
* the near-event transfers of a link at a kept `{3}` node: the end pair
  (`weighted_end_pair_near_transferB`, the position-pair event of the two ports
  of the site, Proposition 9.2(1)) and the external link
  (`weighted_external_near_transferB`, the external position event, given that
  the site port is not the fixed chart slot);
* `link_split_kept_three_transferB`: at an unselected `{3}` block the link
  factor of two prefix ports is consumed with cost
  `goodThreeRateB + ε^υ · τ · L(γ) = goodThreeOtherCostB` from a near transfer
  of cost `goodThreeRateB` and the literal default;
* `link_split_isolated_transferB`: at an isolated block the link factor of two
  prefix edges is consumed with cost `c_near + ε^υ · badFourCostB` from a near
  transfer of cost `c_near` and the bad `{4}` default;
* `weighted_four_near_transferB`: the near transfer of a link of two edges of a
  one-atom isolated piece (or a piece edge and an edge of the free output),
  with the good `{4}` event mass (Proposition 9.2(2)) for given slot data.

## Nonclaims

No link is assigned to a node here and no classification is read beyond the
block of the node; no rate is proved.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkWeightedEventsB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualCanonicalPrefixJointB2 Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalCThreeNativeEventB
open Section92ActualEventFoldB Section92ActualEventSectorB Section92ActualEventTransfersB
open Section92ActualPrefixBlockReaderB Section92ActualPrefixRestrictionSupportB
open Section92ActualIsolatedEventTransfersB Section92ActualIsolatedGoodEventMass
open Section92ActualGoodThreeTransfersB Section92ActualGoodThreeEventParent
open Section92ActualThirtyThreeAFoldEvent Section92ActualThirtyThreeAFoldEventO
open Section92ActualEventDispatchB
open Section92ActualLinkMajorantB Section92ActualLinkWeightedFoldB
open Section92ActualLinkAssignmentB
open scoped ENNReal

noncomputable section

/-! ## The literal cost does not read the lattice label -/

section LiteralCenter

-- copy of the private keptGaussianCostB_center_eq in Section92ActualCanonicalCThreeNativeEventB
private theorem keptGaussianCostB_center_eq {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (selection : Finset R.data.incidence.Atom)
    (step : KeptStep R.data R.wf selection) (epsilon gamma : ℝ)
    (a b : R.data.incidence.Atom → ℝ)
    (center center' : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ) :
    keptGaussianCostB R selection step epsilon gamma a b center radius =
      keptGaussianCostB R selection step epsilon gamma a b center' radius := by
  cases step with
  | normalThree deletion shape => rfl
  | normalC site kind shape geometry => rfl
  | sameSideTwo deletion shape sameSide => rfl
  | mixedTwo deletion shape upper lower upperSide lowerSide upperFixed lowerFixed => rfl
  | twoC site kind shape side sideShape => rfl
  | isolated selected unaffected =>
      simp only [keptGaussianCostB]
      simp_rw [Measure.addHaar_closedBall_center]

-- copy of the private nodeGaussianCostB_center_eq in Section92ActualCanonicalCThreeNativeEventB
private theorem nodeGaussianCostB_center_eq {target : MoleculeData} {dimension : ℕ}
    (R : FreeRemainder target) (node : PeelNodeB R.data R.wf) (epsilon gamma : ℝ)
    (a b : R.data.incidence.Atom → ℝ)
    (center center' : R.data.incidence.Edge → Position dimension)
    (radius : R.data.incidence.Edge → ℝ) (M cap : ℝ) :
    nodeGaussianCostB R node epsilon gamma a b center radius M cap =
      nodeGaussianCostB R node epsilon gamma a b center' radius M cap := by
  unfold nodeGaussianCostB
  split_ifs with kept
  · exact keptGaussianCostB_center_eq R _ _ epsilon gamma a b center center' radius
  · rfl
  · rfl

variable {d : ℕ} (p : Proposition325Parameters)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

-- copy of the private actualPrefixGaussianStepCostB_alpha_eq in Section92ActualEventSectorB
private theorem actualPrefixGaussianStepCostB_alpha_eq
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma : ℝ) (alpha alpha' : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (Cv M : ℝ) (n : ℕ) :
    actualPrefixGaussianStepCostB p output leaf select noTwo gamma alpha Cv M n =
      actualPrefixGaussianStepCostB p output leaf select noTwo gamma alpha' Cv M n := by
  unfold actualPrefixGaussianStepCostB
  split_ifs with more
  · exact nodeGaussianCostB_center_eq _ _ _ _ _ _ _ _ _ _ _
  · rfl

end LiteralCenter

/-! ## Monotonicity, congruence and uniform transfers -/

section Uniform

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A weighted node transfer is monotone in its cost.** -/
theorem weighted_transfer_monoB
    {output : PerLeafCore constants input} {leaf : Leaf output.word}
    {select : ℕ → Bool} {noTwo : source.molecule.data.incidence.NoTwoOvSegments}
    {choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2}
    {orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2}
    {schedule : source.molecule.data.incidence.Definition73AtomLinearization}
    {theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d}
    {beta Bq gamma : ℝ} {q : TimeDependentDensity d} {ell : ℕ}
    {before : ActualCoveredProposition61Before p hd two f0 finite beta q ell}
    {highest : source.molecule.data.layers.bounds.ellHi ≤ ell}
    {alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)} {Cv : ℝ}
    {H H' : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞}
    {n : ℕ} {more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length}
    {c c' : ℝ≥0∞}
    (transfer : PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq gamma q ell before highest alpha Cv H H' n more c)
    (le : c ≤ c') (finite' : c' ≠ ⊤) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H H' n more c' := by
  intro C previous
  have bound := transfer C previous
  refine ⟨ENNReal.mul_ne_top finite' previous.1, fun scalar state => (bound.2 scalar state).trans ?_⟩
  exact ENNReal.div_le_div_right (mul_le_mul' (mul_le_mul' le le_rfl) le_rfl) _

/-- **A weighted node transfer reads its weights only through the Gaussian
test**: weights with the same products `G₀ · H` have the same transfers. -/
theorem weighted_transfer_congrB
    {output : PerLeafCore constants input} {leaf : Leaf output.word}
    {select : ℕ → Bool} {noTwo : source.molecule.data.incidence.NoTwoOvSegments}
    {choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2}
    {orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2}
    {schedule : source.molecule.data.incidence.Definition73AtomLinearization}
    {theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d}
    {beta Bq gamma : ℝ} {q : TimeDependentDensity d} {ell : ℕ}
    {before : ActualCoveredProposition61Before p hd two f0 finite beta q ell}
    {highest : source.molecule.data.layers.bounds.ellHi ≤ ell}
    {alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)} {Cv : ℝ}
    {H₁ H₁' H₂ H₂' : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞}
    {n : ℕ} {more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length}
    {c : ℝ≥0∞}
    (same : ∀ original, coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original * H₁ original =
      coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv original * H₂ original)
    (same' : ∀ original, coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original * H₁' original =
      coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv original * H₂' original)
    (transfer : PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq gamma q ell before highest alpha Cv H₁ H₁' n more c) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H₂ H₂' n more c := by
  intro C previous
  have first : (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
        H₁ original) =
      (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original * H₂ original) :=
    funext same
  have second : (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
        H₁' original) =
      (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original * H₂' original) :=
    funext same'
  have step := transfer C (by rw [first]; exact previous)
  rw [second] at step
  exact step

/-- **A uniform node transfer** at index `n` with cost `c`: the weighted
transfer from `H` to `H` with cost `c`, for every measurable weight `H ≤ 1`.
All published node steps are generic in their test and give uniform
transfers. -/
def PrefixNodeUniformTransferB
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
  ∀ H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞, Measurable H → (∀ original, H original ≤ 1) →
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H H n more c

/-- A uniform transfer is monotone in its cost. -/
theorem uniform_transfer_monoB
    {output : PerLeafCore constants input} {leaf : Leaf output.word}
    {select : ℕ → Bool} {noTwo : source.molecule.data.incidence.NoTwoOvSegments}
    {choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2}
    {orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2}
    {schedule : source.molecule.data.incidence.Definition73AtomLinearization}
    {theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d}
    {beta Bq gamma : ℝ} {q : TimeDependentDensity d} {ell : ℕ}
    {before : ActualCoveredProposition61Before p hd two f0 finite beta q ell}
    {highest : source.molecule.data.layers.bounds.ellHi ≤ ell}
    {alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)} {Cv : ℝ}
    {n : ℕ} {more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length}
    {c c' : ℝ≥0∞}
    (transfer : PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq gamma q ell before highest alpha Cv n more c)
    (le : c ≤ c') (finite' : c' ≠ ⊤) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv n more c' :=
  fun H measurableH weightOne =>
    weighted_transfer_monoB p hd two f0 finite (transfer H measurableH weightOne) le finite'

/-- A uniform transfer at the unit weight is the unweighted transfer. -/
theorem prefixNodeTransferB_of_uniformB
    {output : PerLeafCore constants input} {leaf : Leaf output.word}
    {select : ℕ → Bool} {noTwo : source.molecule.data.incidence.NoTwoOvSegments}
    {choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2}
    {orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2}
    {schedule : source.molecule.data.incidence.Definition73AtomLinearization}
    {theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d}
    {beta Bq gamma : ℝ} {q : TimeDependentDensity d} {ell : ℕ}
    {before : ActualCoveredProposition61Before p hd two f0 finite beta q ell}
    {highest : source.molecule.data.layers.bounds.ellHi ≤ ell}
    {alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)} {Cv : ℝ}
    {n : ℕ} {more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length}
    {c : ℝ≥0∞}
    (transfer : PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq gamma q ell before highest alpha Cv n more c) :
    PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv n more c := by
  intro C previous
  have step := transfer (fun _ => 1) measurable_const (fun _ => le_rfl) C
    (by simpa only [mul_one] using previous)
  simpa only [mul_one] using step

/-- **The literal node cost is a uniform transfer**, at the label-free center
(the literal cost does not read the lattice label), given the `{33B}` node
masses at the label. -/
theorem uniform_literal_transferB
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
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv index more
      (actualPrefixGaussianStepCostB p output leaf select noTwo gamma (fun _ => 0) Cv M index) := by
  intro H measurableH weightOne
  rw [actualPrefixGaussianStepCostB_alpha_eq p output leaf select noTwo gamma (fun _ => 0) alpha
    Cv M index]
  exact actual_prefix_weighted_default_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before highest
      T horizon Bq BqNonnegative solutionBound alpha Cv M nodeMass H measurableH weightOne index
        more

/-- **The `TimesNear` window at the node of a good `{3}` block**, uniformly
in the weight (the weighted form of `timesNear_block_transferB`). -/
theorem uniform_timesNear_block_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three) (unselected : B.select = false)
    (notPair : ¬ BlockThirtyThreeAB output leaf B) (near : BlockTimesNearB output leaf B) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv n more
      (timesNearCostB d p.epsilon gamma) := by
  intro H measurableH weightOne
  obtain ⟨site, kept, atomsEq⟩ := actual_prefix_node_threeB output leaf select noTwo n more B
    block three unselected
  obtain ⟨X, lookup, a, atomsX, n', e', live, timesNear⟩ := near
  have inX := block_componentB output leaf select n B block X lookup
  obtain ⟨-, shape⟩ := refineComponentB_three inX three
  have blockAtoms : B.atoms = X.atoms := by
    rcases shape with ⟨-, atoms⟩ | ⟨pairA, -⟩
    · exact atoms
    · exact absurd ⟨X, lookup, pairA⟩ notPair
  have siteEq : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site = a :=
    Finset.singleton_injective (atomsEq.symm.trans (blockAtoms.trans atomsX))
  obtain ⟨Y, earlierY, n'In, -, -⟩ := live
  obtain ⟨earlier, earlierEq⟩ := earlier_atom_free_after_nodeB output leaf select noTwo n more B
    block site (by rw [atomsEq]; exact Finset.mem_singleton_self _) Y earlierY n' n'In
  refine actual_prefix_weighted_kept_three_timesNear_transferB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne n
        more site kept earlier ?_
  rw [siteEq, earlierEq]
  exact timesNear

/-- **A kept `{3}` node with a parent event of the WEIGHTED lift.** The
weighted form of `actual_prefix_kept_three_event_transferB`: the support of
the lift of `G₀ · H` lies in the clock window and in the event `E`. -/
theorem weighted_kept_three_event_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H) (weightOne : ∀ original, H original ≤ 1)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (kept : KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo index more) site)
    (a b : ℝ)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence))
    (measurableE : MeasurableSet E)
    (support : ∀ scalar parent,
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest index
          (Or.inl (Nat.lt_of_succ_lt more))).1.lift
        (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
          select noTwo choices orientations schedule theta beta Bq alpha Cv original * H original)
        scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo a b ∧ parent ∈ E)
    (cost : ℝ≥0∞) (finiteCost : cost ≠ ⊤)
    (massC : ∀ (kind : (actualBuildPrefixFreeRemainderB output leaf select noTwo
        index).data.incidence.atomKind site = .C)
      (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
          index).data (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
          (Finset.univ.erase site) false).incidence.PieceIsThree Finset.univ Finset.univ)
      (geometry : ActualMixedNormalAngularPrefix.CGeometry
        (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data site),
      actualPrefixNodeB output leaf select noTwo index more =
        PeelNodeB.ofKept (Finset.univ.erase site) (.normalC site kind shape geometry) →
      ∀ free, canonicalEventMass (actualBuildPrefixFreeRemainderB output leaf select noTwo
          index).data (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf site
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full kind shape geometry
          p.epsilon free E gamma a b ≤ cost)
    (massO : ∀ (child : MoleculeData)
      (deletion : ODeletion (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
        child)
      (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
          index).data (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
          (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ
          Finset.univ),
      deletion.site.atom = site →
      actualPrefixNodeB output leaf select noTwo index more =
        PeelNodeB.ofKept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) →
      ∀ free, normalThreeEventMass deletion
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full shape p.epsilon
          free E gamma a b ≤ cost) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H H index more cost := by
  apply actual_prefix_weighted_transfer_of_node_stepB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne index more
  intro next head afterR afterSpine after sameR sameNext measurableW measurableHead regular
    _dominated liftEq C headInventory readback
  refine kept_three_event_node_inventoryB _ _ next head after sameR sameNext site kept
    (by omega) p.epsilon gamma p.epsilon_positive gammaPositive _ measurableW measurableHead
      regular a b E measurableE ?_ cost finiteCost massC massO C headInventory readback
  rw [liftEq]
  exact support

/-- **A kept `{3}` node with a parent event of the unweighted lift is a
uniform transfer**: the weighted lift is dominated by the unweighted one. -/
theorem uniform_kept_three_event_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (kept : KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo index more) site)
    (a b : ℝ)
    (E : Set (Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence))
    (measurableE : MeasurableSet E)
    (support : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv index
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo a b ∧ parent ∈ E)
    (cost : ℝ≥0∞) (finiteCost : cost ≠ ⊤)
    (massC : ∀ (kind : (actualBuildPrefixFreeRemainderB output leaf select noTwo
        index).data.incidence.atomKind site = .C)
      (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
          index).data (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
          (Finset.univ.erase site) false).incidence.PieceIsThree Finset.univ Finset.univ)
      (geometry : ActualMixedNormalAngularPrefix.CGeometry
        (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data site),
      actualPrefixNodeB output leaf select noTwo index more =
        PeelNodeB.ofKept (Finset.univ.erase site) (.normalC site kind shape geometry) →
      ∀ free, canonicalEventMass (actualBuildPrefixFreeRemainderB output leaf select noTwo
          index).data (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf site
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full kind shape geometry
          p.epsilon free E gamma a b ≤ cost)
    (massO : ∀ (child : MoleculeData)
      (deletion : ODeletion (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
        child)
      (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
          index).data (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
          (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ
          Finset.univ),
      deletion.site.atom = site →
      actualPrefixNodeB output leaf select noTwo index more =
        PeelNodeB.ofKept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) →
      ∀ free, normalThreeEventMass deletion
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full shape p.epsilon
          free E gamma a b ≤ cost) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv index more cost := by
  intro H measurableH weightOne
  refine weighted_kept_three_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before highest
      T horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne index more site kept
        a b E measurableE ?_ cost finiteCost massC massO
  intro scalar parent nonzero
  exact support scalar parent (actual_prefix_weighted_lift_ne_zeroB p hd two f0 finite output leaf
    select noTwo choices orientations schedule theta beta Bq q ell before highest alpha Cv index _ H
      weightOne scalar parent nonzero)

end Uniform

/-! ## The end-pair branch and the bad `{4}` box, uniformly in the weight -/

section Derived

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A good `{3}` through an end pair, uniformly in the weight** (the weighted
form of `goodThree_pair_transferB`, with the same event and mass bounds). -/
theorem uniform_goodThree_pair_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) (CvNonneg : 0 ≤ Cv)
    (small : p.epsilon ≤ 1 / 4)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (three : B.tag = .three) (unselected : B.select = false)
    (pairNear : BlockPairNearB output leaf B) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv n more
      (goodThreeRateB d Cv p.epsilon (input.tau.1 : ℝ)) := by
  set R := actualBuildPrefixFreeRemainderB output leaf select noTwo n with RDef
  have bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 :=
    Or.inl (Nat.lt_of_succ_lt more)
  obtain ⟨site, kept, atomsEq⟩ := actual_prefix_node_threeB output leaf select noTwo n more B
    block three unselected
  obtain ⟨X, lookup, a, atomsX, ei, ej, endPair, near⟩ := pairNear
  have inX := block_componentB output leaf select n B block X lookup
  obtain ⟨-, shape⟩ := refineComponentB_three inX three
  have blockAtoms : B.atoms = X.atoms := by
    rcases shape with ⟨-, atoms⟩ | ⟨pairA, -⟩
    · exact atoms
    · exfalso
      obtain ⟨⟨m, k, different, pairAtoms, -⟩, -⟩ := pairA
      have card := congrArg Finset.card (pairAtoms.symm.trans atomsX)
      rw [Finset.card_pair different, Finset.card_singleton] at card
      norm_num at card
  have siteEq : R.atom site = a :=
    Finset.singleton_injective (atomsEq.symm.trans (blockAtoms.trans atomsX))
  obtain ⟨ati, atj, different, -, -, nonserial⟩ := endPair
  obtain ⟨P₁, hP₁, at₁⟩ := prefix_port_of_target output leaf select noTwo n bound site ei
    (by rw [ati, siteEq])
  obtain ⟨P₂, hP₂, at₂⟩ := prefix_port_of_target output leaf select noTwo n bound site ej
    (by rw [atj, siteEq])
  have distinct : P₁ ≠ P₂ := fun same => different (by rw [← hP₁, ← hP₂, same])
  have nonserialR : R.data.incidence.atomKind site = .O →
      ¬ R.data.incidence.SerialPortsAt P₁ P₂ := by
    intro kindO serial
    obtain ⟨-, faithful⟩ := prefix_remainder_portsB output leaf select noTwo n bound
    have targetKind : (output.word.target leaf.1).incidence.atomKind a = .O := by
      rw [← siteEq, ← R.atomKind]
      exact kindO
    have targetSerial := (faithful P₁ P₂).mp serial
    rw [hP₁, hP₂] at targetSerial
    exact nonserial targetKind targetSerial
  have gammaNonneg : 0 ≤ gamma := gammaPositive.le
  set aSite := (((source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom site))).val : ℝ) - 1) *
      (input.tau.1 : ℝ) with aSiteDef
  set bSite := ((source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom site))).val : ℝ) *
      (input.tau.1 : ℝ) with bSiteDef
  have width : bSite - aSite = (input.tau.1 : ℝ) := by
    rw [aSiteDef, bSiteDef]
    ring
  have common : ∀ scalar parent,
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo aSite bSite ∧
          parent ∈ regularSet R.data R.wf p.epsilon ∩
            speedCapSet R.data.incidence (|Real.log p.epsilon| ^ Cv) := by
    intro scalar parent nonzero
    have nonzero' : (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta q ell before highest n bound).1.lift
          (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              (fun _ _ => (1 : ℝ≥0∞)) b original) scalar parent ≠ 0 := by
      simpa only [mul_one] using nonzero
    have sourceSupport := covered_speed_gaussian_actual_prefix_source_supportB p hd two f0
      finite output leaf select noTwo choices orientations schedule theta tau_same beta
        betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n
          bound _ scalar parent nonzero'
    have capped := covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound _ scalar parent
          nonzero'
    exact ⟨sourceSupport.2 site, sourceSupport.1, capped⟩
  have portPhase := prefix_port_phaseB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv n bound
  rcases near with velocity | position
  · have support : ∀ scalar parent,
        actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
            schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
          parent.2 site ∈ Set.Ioo aSite bSite ∧
            parent ∈ regularSet R.data R.wf p.epsilon ∩
                speedCapSet R.data.incidence (|Real.log p.epsilon| ^ Cv) ∩
              velocityPairEvent R.data.incidence P₁ P₂ (RawIncidence.farThreshold d p.epsilon) := by
      intro scalar parent nonzero
      obtain ⟨clock, inside⟩ := common scalar parent nonzero
      obtain ⟨z, member, read⟩ := portPhase scalar parent nonzero
      refine ⟨clock, inside, ?_⟩
      show dist (parent.1 (R.data.incidence.portEdge P₁)).2
        (parent.1 (R.data.incidence.portEdge P₂)).2 ≤ RawIncidence.farThreshold d p.epsilon
      rw [read P₁, read P₂, hP₁, hP₂]
      exact velocity z member
    refine uniform_transfer_monoB p hd two f0 finite
      (uniform_kept_three_event_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more site kept aSite bSite
      _ (((measurableSet_regularSetB _ _ _).inter (measurableSet_speedCapSetB _ _)).inter
        (measurableSet_velocityPairEventB _ _ _ _)) support _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (fun kind shape geometry _ free => canonicalEventMass_velocityPair_le R.data R.wf site hd
        R.full kind shape geometry CvNonneg p.epsilon_positive small gammaNonneg aSite bSite free
        at₁ at₂ distinct)
      (fun child deletion shape sameSite _ free => by
        subst sameSite
        exact normalThreeEventMass_velocityPair_le deletion R.full shape hd CvNonneg
          p.epsilon_positive small gammaNonneg aSite bSite free at₁ at₂ distinct
          (nonserialR deletion.site.isO)))
      (velocity_rate_le_rateB d Cv p.epsilon width) (goodThreeRateB_ne_top _ _ _ _)
  · have support : ∀ scalar parent,
        actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
            schedule theta beta Bq q ell before highest alpha Cv n bound scalar parent ≠ 0 →
          parent.2 site ∈ Set.Ioo aSite bSite ∧
            parent ∈ regularSet R.data R.wf p.epsilon ∩
                speedCapSet R.data.incidence (|Real.log p.epsilon| ^ Cv) ∩
              positionPairEvent R.data.incidence P₁ P₂ (RawIncidence.nearThreshold d p.epsilon) := by
      intro scalar parent nonzero
      obtain ⟨clock, inside⟩ := common scalar parent nonzero
      obtain ⟨z, member, read⟩ := portPhase scalar parent nonzero
      refine ⟨clock, inside, ?_⟩
      show dist (parent.1 (R.data.incidence.portEdge P₁)).1
        (parent.1 (R.data.incidence.portEdge P₂)).1 ≤ RawIncidence.nearThreshold d p.epsilon
      rw [read P₁, read P₂, hP₁, hP₂]
      exact position z member
    rw [← goodThreeRate_eq_rateB d Cv p.epsilon width]
    exact uniform_kept_three_event_transferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv n more site kept aSite bSite
      _ (((measurableSet_regularSetB _ _ _).inter (measurableSet_speedCapSetB _ _)).inter
        (measurableSet_positionPairEventB _ _ _ _)) support _
      (by rw [goodThreeRate_eq_rateB d Cv p.epsilon width]; exact goodThreeRateB_ne_top _ _ _ _)
      (fun kind shape geometry _ free => canonicalEventMass_positionPair_le R.data R.wf site hd
        R.full kind shape geometry CvNonneg p.epsilon_positive small gammaNonneg aSite bSite free
        at₁ at₂ distinct)
      (fun child deletion shape sameSite _ free => by
        subst sameSite
        exact normalThreeEventMass_positionPair_le deletion R.full shape hd CvNonneg
          p.epsilon_positive small gammaNonneg aSite bSite free at₁ at₂ distinct
          (nonserialR deletion.site.isO))

/-- **Bad `{4}` on the box, uniformly in the weight** (the weighted form of
`actual_prefix_isolated_bad_four_transferB`). -/
theorem uniform_isolated_bad_four_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (one : (prefixPieceB output leaf select noTwo index selection).incidence.atomCount = 1)
    (small : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv index more
      (ENNReal.ofReal (p.epsilon ^ (-((d : ℝ) - 1)) *
        |Real.log p.epsilon| ^ fourLogExponent d Cx Cv)) := by
  intro H measurableH weightOne
  exact actual_prefix_weighted_isolated_event_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne
        index more selection unaffected nodeEq
        (fun _ => boxEvent (prefixPieceB output leaf select noTwo index selection).layers
          input.tau p.epsilon Cx Cv
            (prefixPieceCenterB p output leaf select noTwo alpha index selection unaffected))
        (fun _ => measurableSet_boxEvent _ _ _ _ _ _)
        (fun scalar parent nonzero =>
          covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
              highest T horizon Bq BqNonnegative solutionBound alpha Cv index
                (Or.inl (Nat.lt_of_succ_lt more)) selection unaffected Cx radiusBound scalar parent
                  (actual_prefix_weighted_lift_ne_zeroB p hd two f0 finite output leaf select noTwo
                    choices orientations schedule theta beta Bq q ell before highest alpha Cv index
                      _ H weightOne scalar parent nonzero))
        _ (fun _ boundary => isolated_four_kernel_box_mass_le
          (prefixPieceB output leaf select noTwo index selection)
          (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
          (by omega) (canonicalSchedule (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false))
          (isolated_piece_isFullB _ _
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full selection
              unaffected)
          (canonicalFamily (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false))
          one (fixed_output_single_bottom_shapeB _ _ selection _ _ one)
          (prefixPieceB output leaf select noTwo index selection).layers input.tau
          p.epsilon_positive small Cx Cv _ boundary)

/-- **The one atom of the piece of an isolated `{4}` block**: the piece of
the isolated node has the atoms of the block, one atom. -/
theorem isolated_four_block_oneB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (isolated : B.tag = .isolated) (four : BlockFourB output leaf B) :
    ∃ unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf.linePathWellFormed
        (Finset.univ.filter (fun a =>
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom a ∉ B.atoms))),
      actualPrefixNodeB output leaf select noTwo n more =
          PeelNodeB.ofKept _ (.isolated _ unaffected) ∧
        (prefixPieceB output leaf select noTwo n (Finset.univ.filter (fun atom =>
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom atom ∉
            B.atoms))).incidence.atomCount = 1 := by
  obtain ⟨unaffected, nodeEq, atomsRead⟩ := actual_prefix_node_isolatedB output leaf select noTwo
    n more B block isolated
  obtain ⟨X, lookup, fourX⟩ := four
  have inX := block_componentB output leaf select n B block X lookup
  obtain ⟨-, blockAtoms⟩ := refineComponentB_isolated inX isolated
  obtain ⟨a, atomsA, -⟩ := fourX
  refine ⟨unaffected, nodeEq, ?_⟩
  have card := congrArg Finset.card atomsRead
  have single : B.atoms.card = 1 := by
    rw [blockAtoms, atomsA, Finset.card_singleton]
  rw [Finset.card_map, Finset.card_map, Finset.card_univ, single] at card
  simpa only [Identity.card] using card

/-- **The bad `{4}` box at the node of an isolated `{4}` block, uniformly in
the weight** (the weighted form of `badFour_block_transferB`). -/
theorem uniform_badFour_block_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[n]? = some B)
    (isolated : B.tag = .isolated) (four : BlockFourB output leaf B)
    (small : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) :
    PrefixNodeUniformTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv n more
      (badFourCostB d p.epsilon Cx Cv) := by
  obtain ⟨unaffected, nodeEq, one⟩ := isolated_four_block_oneB p output leaf select noTwo n more B
    block isolated four
  exact uniform_isolated_bad_four_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell before
    highest T horizon Bq BqNonnegative solutionBound alpha Cv n more _ unaffected nodeEq one small
    Cx radiusBound

end Derived

/-! ## The near events of a link and the link splits -/

section Links

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- A kept `{3}` node at `site` is a kept node. -/
theorem keptThreeNodeAt_ofKeptB {data : MoleculeData} {wf : data.WellFormed}
    {node : PeelNodeB data wf} {site : data.incidence.Atom} (kept : KeptThreeNodeAt node site) :
    ∃ (selection : Finset data.incidence.Atom) (step : KeptStep data wf selection),
      node = PeelNodeB.ofKept selection step := by
  rcases kept with ⟨kind, shape, geometry, nodeEq⟩ | ⟨child, deletion, shape, -, nodeEq⟩
  · exact ⟨_, _, nodeEq⟩
  · exact ⟨_, _, nodeEq⟩

/-- **The clock window, regular contact and speed cap of the site** on the
support of the lift of `G₀` times any weight. -/
theorem prefix_site_common_supportB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) :
    ∀ scalar parent,
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest n bound).1.lift
        (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
          select noTwo choices orientations schedule theta beta Bq alpha Cv original * H original)
        scalar parent ≠ 0 →
      parent.2 site ∈ Set.Ioo
          ((((source.molecule.data.layers.atomLayer
            ((output.word.trace leaf.1).retainedAtomEmbedding
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site))).val : ℝ) -
                1) * (input.tau.1 : ℝ))
          (((source.molecule.data.layers.atomLayer
            ((output.word.trace leaf.1).retainedAtomEmbedding
              ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).atom site))).val : ℝ) *
                (input.tau.1 : ℝ)) ∧
        parent ∈ regularSet (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf p.epsilon ∩
          speedCapSet (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence
            (|Real.log p.epsilon| ^ Cv) := by
  intro scalar parent nonzero
  have sourceSupport := covered_speed_gaussian_actual_prefix_source_supportB p hd two f0
    finite output leaf select noTwo choices orientations schedule theta tau_same beta
      betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n
        bound (fun _ original => H original) scalar parent nonzero
  have capped := covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
    leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv n bound
        (fun _ original => H original) scalar parent nonzero
  exact ⟨sourceSupport.2 site, sourceSupport.1, capped⟩

/-- **A near factor of two prefix edges bounds the support of the weighted
lift**: where the lift of `G₀ · H · 1_{|x_e − x_e'| ≤ ε^(1-υ)}` (the edges read
in the target) does not vanish, the prefix state has `|x_e − x_e'| ≤ ε^(1-υ)`. -/
theorem prefix_near_support_of_liftB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (n : ℕ) (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0)
    (e e' : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Edge)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞)
    (scalar : ℝ≥0∞)
    (parent : Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence)
    (nonzero : (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest n bound).1.lift
        (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
          select noTwo choices orientations schedule theta beta Bq alpha Cv original *
            (H original * edgeLinkNearB d p.epsilon
              (actualBuildPrefixOriginalEdgeB output leaf select noTwo n e)
              (actualBuildPrefixOriginalEdgeB output leaf select noTwo n e') original))
        scalar parent ≠ 0) :
    dist (parent.1 e).1 (parent.1 e').1 ≤ RawIncidence.nearThreshold d p.epsilon := by
  have same : (fun (_ : ℝ≥0∞) original => coveredSpeedGaussianGraphRestoredTestB p hd two f0
      finite output leaf select noTwo choices orientations schedule theta beta Bq alpha Cv
        original * (H original * edgeLinkNearB d p.epsilon
          (actualBuildPrefixOriginalEdgeB output leaf select noTwo n e)
          (actualBuildPrefixOriginalEdgeB output leaf select noTwo n e') original)) =
      (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original *
          (edgeLinkNearB d p.epsilon e e'
            (actualBuildPrefixStateB output leaf select noTwo n d original) *
            (fun (_ : ℝ≥0∞) original' => H original') b original)) := by
    funext b original
    rw [edgeLinkNearB_prefix_read p output leaf select noTwo n p.epsilon e e' original]
    ring
  rw [same] at nonzero
  have factor := actual_prefix_lift_factor_ne_zeroB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha Cv n bound (edgeLinkNearB d p.epsilon e e')
        (fun state => ne_top_of_le_ne_top ENNReal.one_ne_top
          (edgeLinkNearB_le_one p.epsilon e e' state))
        (fun _ original => H original) scalar parent nonzero
  unfold edgeLinkNearB at factor
  exact (Set.indicator_apply_ne_zero.mp factor).1

/-- **The near event of an end-pair link at a kept `{3}` node** (Proposition
9.2(1), position pair): the weighted transfer of `H · 1_{|x_P₁ − x_P₂| ≤ ε^(1-υ)}`
for two different ports `P₁ ≠ P₂` of the site (non-serial at an O atom), with
the good `{3}` rate `goodThreeRateB`. -/
theorem weighted_end_pair_near_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) (CvNonneg : 0 ≤ Cv)
    (small : p.epsilon ≤ 1 / 4)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H) (weightOne : ∀ original, H original ≤ 1)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (kept : KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo index more) site)
    (P₁ P₂ : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Port)
    (at₁ : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.portAtom
      P₁ = site)
    (at₂ : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.portAtom
      P₂ = site)
    (distinct : P₁ ≠ P₂)
    (nonserial : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.atomKind
        site = .O →
      ¬ (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.SerialPortsAt
        P₁ P₂) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.portEdge
            P₁))
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.portEdge
            P₂)) original)
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.portEdge
            P₁))
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.portEdge
            P₂)) original)
      index more (goodThreeRateB d Cv p.epsilon (input.tau.1 : ℝ)) := by
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
  have bound : index < (refinePlanB select (outputMolecule output.word leaf)).length ∨
      index = 0 := Or.inl (Nat.lt_of_succ_lt more)
  have gammaNonneg : 0 ≤ gamma := gammaPositive.le
  set aSite := (((source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom site))).val : ℝ) - 1) *
      (input.tau.1 : ℝ) with aSiteDef
  set bSite := ((source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom site))).val : ℝ) *
      (input.tau.1 : ℝ) with bSiteDef
  have width : bSite - aSite = (input.tau.1 : ℝ) := by
    rw [aSiteDef, bSiteDef]
    ring
  let near := fun original => H original * edgeLinkNearB d p.epsilon
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo index (R.data.incidence.portEdge P₁))
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo index (R.data.incidence.portEdge P₂))
      original
  have measurableNear : Measurable near :=
    measurableH.mul (measurable_edgeLinkNearB p.epsilon _ _)
  have nearOne : ∀ original, near original ≤ 1 := fun original =>
    mul_le_one' (weightOne original) (edgeLinkNearB_le_one p.epsilon _ _ original)
  rw [← goodThreeRate_eq_rateB d Cv p.epsilon width]
  refine weighted_kept_three_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before highest
      T horizon Bq BqNonnegative solutionBound alpha Cv near measurableNear nearOne index more site
        kept aSite bSite _ (((measurableSet_regularSetB _ _ _).inter
          (measurableSet_speedCapSetB _ _)).inter (measurableSet_positionPairEventB _ _ _ _)) ?_ _
        (by rw [goodThreeRate_eq_rateB d Cv p.epsilon width]; exact goodThreeRateB_ne_top _ _ _ _)
        (fun kind shape geometry _ free => canonicalEventMass_positionPair_le R.data R.wf site hd
          R.full kind shape geometry CvNonneg p.epsilon_positive small gammaNonneg aSite bSite free
          at₁ at₂ distinct)
        (fun child deletion shape sameSite _ free => by
          subst sameSite
          exact normalThreeEventMass_positionPair_le deletion R.full shape hd CvNonneg
            p.epsilon_positive small gammaNonneg aSite bSite free at₁ at₂ distinct
            (nonserial deletion.site.isO))
  intro scalar parent nonzero
  obtain ⟨clock, inside⟩ := prefix_site_common_supportB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv index bound site near scalar parent nonzero
  exact ⟨clock, inside, prefix_near_support_of_liftB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv index bound _ _ H scalar parent nonzero⟩

/-- Every port of the remainder at an atom other than the site is the decoded
port of a port of the free output of the cut `univ.erase site`. -/
theorem exists_decodePort_free_of_ne_site (data : MoleculeData) (wf : data.WellFormed)
    (site : data.incidence.Atom) (port : data.incidence.Port)
    (away : data.incidence.portAtom port ≠ site) :
    ∃ q : (generalCutOutputData data wf (Finset.univ.erase site) true).incidence.Port,
      decodePort data wf site true q = port := by
  have inside : decide (data.incidence.portAtom port ∈ Finset.univ.erase site) = true := by
    simp [away]
  exact ⟨(generalCutOutputPortEquiv data wf (Finset.univ.erase site) true).symm ⟨port, inside⟩,
    congrArg Subtype.val
      ((generalCutOutputPortEquiv data wf (Finset.univ.erase site) true).apply_symm_apply _)⟩

/-- **The near event of an external link at a kept `{3}` node** (Proposition
9.2(1), external position, Definition 9.4(3a)(i)): the weighted transfer of
`H · 1_{|x_P₁ − x_E₂| ≤ ε^(1-υ)}` for a port `P₁` of the site and the edge `E₂`
of a port of the free output of the node (an earlier component, still free),
with the good `{3}` rate. The port `P₁` must not be the fixed chart slot, and
at an O atom not serial with it (`notFixedC`, `notFixedO`): Definition
9.4(3a)(ii)–(iii) read on the chart of the node. -/
theorem weighted_external_near_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) (CvNonneg : 0 ≤ Cv)
    (small : p.epsilon ≤ 1 / 4)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H) (weightOne : ∀ original, H original ≤ 1)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (site : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (kept : KeptThreeNodeAt (actualPrefixNodeB output leaf select noTwo index more) site)
    (P₁ : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Port)
    (at₁ : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.portAtom
      P₁ = site)
    (q₂ : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
      (Finset.univ.erase site) true).incidence.Port)
    (notFixedC : ∀ (kind : (actualBuildPrefixFreeRemainderB output leaf select noTwo
        index).data.incidence.atomKind site = .C)
      (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
          index).data (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
          (Finset.univ.erase site) false).incidence.PieceIsThree Finset.univ Finset.univ)
      (geometry : ActualMixedNormalAngularPrefix.CGeometry
        (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data site),
      actualPrefixNodeB output leaf select noTwo index more =
        PeelNodeB.ofKept (Finset.univ.erase site) (.normalC site kind shape geometry) →
      P₁ ≠ cSlotPort (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf site
        (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full kind shape geometry 0)
    (notFixedO : ∀ (child : MoleculeData)
      (deletion : ODeletion (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
        child)
      (shape : (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo
          index).data (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
          (Finset.univ.erase deletion.site.atom) false).incidence.PieceIsThree Finset.univ
          Finset.univ),
      deletion.site.atom = site →
      actualPrefixNodeB output leaf select noTwo index more =
        PeelNodeB.ofKept (Finset.univ.erase deletion.site.atom) (.normalThree deletion shape) →
      P₁ ≠ oSlotPort deletion (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full
          shape 0 ∧
        ¬ (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.SerialPortsAt
          P₁ (oSlotPort deletion (actualBuildPrefixFreeRemainderB output leaf select noTwo
            index).full shape 0)) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.portEdge
            P₁))
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.portEdge
            (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf site true q₂)))
          original)
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.portEdge
            P₁))
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index
          ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.portEdge
            (decodePort (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
              (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf site true q₂)))
          original)
      index more (goodThreeRateB d Cv p.epsilon (input.tau.1 : ℝ)) := by
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
  have bound : index < (refinePlanB select (outputMolecule output.word leaf)).length ∨
      index = 0 := Or.inl (Nat.lt_of_succ_lt more)
  have gammaNonneg : 0 ≤ gamma := gammaPositive.le
  set aSite := (((source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom site))).val : ℝ) - 1) *
      (input.tau.1 : ℝ) with aSiteDef
  set bSite := ((source.molecule.data.layers.atomLayer
    ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom site))).val : ℝ) *
      (input.tau.1 : ℝ) with bSiteDef
  have width : bSite - aSite = (input.tau.1 : ℝ) := by
    rw [aSiteDef, bSiteDef]
    ring
  let E₂ := R.data.incidence.portEdge (decodePort R.data R.wf site true q₂)
  let near := fun original => H original * edgeLinkNearB d p.epsilon
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo index (R.data.incidence.portEdge P₁))
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo index E₂) original
  have measurableNear : Measurable near :=
    measurableH.mul (measurable_edgeLinkNearB p.epsilon _ _)
  have nearOne : ∀ original, near original ≤ 1 := fun original =>
    mul_le_one' (weightOne original) (edgeLinkNearB_le_one p.epsilon _ _ original)
  rw [← goodThreeRate_eq_rateB d Cv p.epsilon width]
  refine weighted_kept_three_event_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before highest
      T horizon Bq BqNonnegative solutionBound alpha Cv near measurableNear nearOne index more site
        kept aSite bSite _ (((measurableSet_regularSetB _ _ _).inter
          (measurableSet_speedCapSetB _ _)).inter (measurableSet_externalPositionEventB _ _ _ _)) ?_
        _ (by rw [goodThreeRate_eq_rateB d Cv p.epsilon width]; exact goodThreeRateB_ne_top _ _ _ _)
        (fun kind shape geometry nodeEq free => canonicalEventMass_external_le R.data R.wf site hd
          R.full kind shape geometry CvNonneg p.epsilon_positive small gammaNonneg aSite bSite free
          at₁ (notFixedC kind shape geometry nodeEq) q₂)
        (fun child deletion shape sameSite nodeEq free => by
          obtain ⟨notFixed, notSerial⟩ := notFixedO child deletion shape sameSite nodeEq
          subst sameSite
          exact normalThreeEventMass_external_le deletion R.full shape hd CvNonneg
            p.epsilon_positive small gammaNonneg aSite bSite free at₁ notFixed notSerial q₂)
  intro scalar parent nonzero
  obtain ⟨clock, inside⟩ := prefix_site_common_supportB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv index bound site near scalar parent nonzero
  exact ⟨clock, inside, prefix_near_support_of_liftB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv index bound _ _ H scalar parent nonzero⟩

/-- **The link split at an unselected `{3}` block** (the remark before (9.78)):
at the kept `{3}` node of the block, the majorant of two prefix edges is
consumed with cost `c_near + ε^υ · τ · L(γ)`, from the near transfer of cost
`c_near` and the literal default (`τ · L(γ)` at an unselected `{3}` block). -/
theorem link_split_kept_three_transferB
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
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H) (weightOne : ∀ original, H original ≤ 1)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[index]? = some B)
    (three : B.tag = .three) (unselected : B.select = false)
    (e e' : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Edge)
    (cNear : ℝ≥0∞)
    (nearTransfer : PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e') original)
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e') original)
      index more cNear) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H
      (fun original => H original * edgeLinkMajorantB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e') original)
      index more (cNear + ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) *
        (ENNReal.ofReal (input.tau.1 : ℝ) * collisionLocalizationMass gamma d)) := by
  obtain ⟨site, kept, -⟩ := actual_prefix_node_threeB output leaf select noTwo index more B block
    three unselected
  obtain ⟨selection, step, nodeEq⟩ := keptThreeNodeAt_ofKeptB kept
  have default := uniform_literal_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before highest
      T horizon Bq BqNonnegative solutionBound alpha Cv M nodeMass index more H measurableH
        weightOne
  rw [literal_cost_of_threeB p output leaf select noTwo gamma (fun _ => 0) Cv M index more B block
    three unselected] at default
  exact actual_prefix_link_majorant_split_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv H measurableH index more selection step
        nodeEq e e' cNear _ nearTransfer default

/-- **The link split at an isolated `{4}` block**: at the isolated node of
the block, the majorant of two prefix edges is consumed with cost
`c_near + ε^υ · badFourCostB`, from the near transfer of cost `c_near` and the
bad `{4}` box default. -/
theorem link_split_isolated_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H) (weightOne : ∀ original, H original ≤ 1)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (B : BlockB (output.word.target leaf.1).incidence)
    (block : (refinePlanB select (outputMolecule output.word leaf)).reverse[index]? = some B)
    (isolated : B.tag = .isolated) (four : BlockFourB output leaf B)
    (small : p.epsilon ≤ Real.exp (-(fourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (e e' : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Edge)
    (cNear : ℝ≥0∞)
    (nearTransfer : PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e') original)
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e') original)
      index more cNear) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H
      (fun original => H original * edgeLinkMajorantB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e') original)
      index more (cNear + ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) *
        badFourCostB d p.epsilon Cx Cv) := by
  obtain ⟨unaffected, nodeEq, -⟩ := isolated_four_block_oneB p output leaf select noTwo index more
    B block isolated four
  have default := uniform_badFour_block_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv index more B block isolated
        four small Cx radiusBound H measurableH weightOne
  exact actual_prefix_link_majorant_split_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv H measurableH index more _ _ nodeEq e e' cNear
        _ nearTransfer default

/-- **The near event of an end-pair link at an isolated `{4}` node**
(Proposition 9.2(2), position pair): for a one-atom piece with slot data
`four` and a legal slot pair `(i, j)`, the weighted transfer of
`H · 1_{|x_a − x_b| ≤ ε^(1-υ)}` for the original edges `a`, `b` of the two
slots, with the good `{4}` event mass `ε^υ ε^(-(d-1)) |log ε|^K`. -/
theorem weighted_four_near_pair_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H) (weightOne : ∀ original, H original ≤ 1)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (four : FourShapeB (prefixPieceB output leaf select noTwo index selection))
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : (prefixPieceB output leaf select noTwo index selection).incidence.atomKind
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (fun original => H original * edgeLinkNearB d p.epsilon
        (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected (four.slot i))
        (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected (four.slot j))
        original)
      (fun original => H original * edgeLinkNearB d p.epsilon
        (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected (four.slot i))
        (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected (four.slot j))
        original)
      index more (goodFourCostB d p.epsilon Cx Cv) := by
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
  have bound : index < (refinePlanB select (outputMolecule output.word leaf)).length ∨
      index = 0 := Or.inl (Nat.lt_of_succ_lt more)
  let e₁ := isolatedPieceEdgeB R.data R.wf selection unaffected (four.slot i)
  let e₂ := isolatedPieceEdgeB R.data R.wf selection unaffected (four.slot j)
  let near := fun original => H original * edgeLinkNearB d p.epsilon
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e₁)
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e₂) original
  have measurableNear : Measurable near :=
    measurableH.mul (measurable_edgeLinkNearB p.epsilon _ _)
  have nearOne : ∀ original, near original ≤ 1 := fun original =>
    mul_le_one' (weightOne original) (edgeLinkNearB_le_one p.epsilon _ _ original)
  unfold goodFourCostB
  exact actual_prefix_weighted_isolated_event_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv near measurableNear nearOne
        index more selection unaffected nodeEq
        (fun _ => goodFourEvent (prefixPieceB output leaf select noTwo index selection).layers
          input.tau p.epsilon Cx Cv
            (prefixPieceCenterB p output leaf select noTwo alpha index selection unaffected)
            (four.slot i) (four.slot j) 0)
        (fun _ => measurableSet_goodFourEvent _ _ _ _ _ _ _ _ _)
        (fun scalar parent nonzero => by
          refine ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
              highest T horizon Bq BqNonnegative solutionBound alpha Cv index bound selection
                unaffected Cx radiusBound scalar parent
                  (actual_prefix_weighted_lift_ne_zeroB p hd two f0 finite output leaf select noTwo
                    choices orientations schedule theta beta Bq q ell before highest alpha Cv index
                      _ near nearOne scalar parent nonzero), ?_⟩
          have close := prefix_near_support_of_liftB p hd two f0 finite output leaf select noTwo
            choices orientations schedule theta tau_same beta betaPositive q ell before highest T
              horizon Bq BqNonnegative solutionBound alpha Cv index bound e₁ e₂ H scalar parent
                nonzero
          show _ ∨ _ ∨ _
          left
          rw [isolated_piece_phaseB _ _ _ unaffected, isolated_piece_phaseB _ _ _ unaffected]
          exact close)
        _ (fun free boundary => isolated_good_four_kernel_event_mass_le
          (prefixPieceB output leaf select noTwo index selection)
          (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
          hd four.schedule
          (isolated_piece_isFullB _ _
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full selection
              unaffected)
          four.presentations four.one
          (fixed_output_single_bottom_shapeB _ _ selection four.schedule four.presentations
            four.one) i j hij hlegal
          (prefixPieceB output leaf select noTwo index selection).layers input.tau
          p.epsilon_positive small Cx Cv _ 0 boundary)

/-- **The near event of an external link at an isolated `{4}` node**
(Proposition 9.2(2), external position, Definition 9.4(3e)(i)): the weighted
transfer of `H · 1_{|x_a − x_E| ≤ ε^(1-υ)}` for the original edge `a` of a slot
`i` of the one-atom piece and the original edge `E` of an edge `external` of
the free output (an earlier component, still free), with the good `{4}` event
mass; the second slot `j` only fixes the legal pair of the mass bound. -/
theorem weighted_four_near_external_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ) (gammaNonnegative : 0 ≤ gamma)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H) (weightOne : ∀ original, H original ≤ 1)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (unaffected : IsEmpty (RawIncidence.OvSegment.AffectedSegmentPorts.AffectedOriginalClass
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf.linePathWellFormed
        selection))
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection (.isolated selection unaffected))
    (four : FourShapeB (prefixPieceB output leaf select noTwo index selection))
    (i j : Fin 4) (hij : i ≠ j)
    (hlegal : (prefixPieceB output leaf select noTwo index selection).incidence.atomKind
        (four.schedule.atomAt (Fin.cast four.one.symm (0 : Fin 1))) = .O →
      ({i, j} : Finset (Fin 4)) ≠ {0, 2} ∧ ({i, j} : Finset (Fin 4)) ≠ {1, 3})
    (small : p.epsilon ≤ Real.exp (-(goodFourThreshold d input.tau)))
    (Cx : ℝ)
    (radiusBound : ∀ line : source.molecule.data.incidence.Line,
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv) line ≤
          |Real.log p.epsilon| ^ Cx)
    (external : (generalCutOutputData
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection
        true).incidence.Edge) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (fun original => H original * edgeLinkNearB d p.epsilon
        (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected (four.slot i))
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index
          (isolatedFreeEdgeB (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection unaffected
              external)) original)
      (fun original => H original * edgeLinkNearB d p.epsilon
        (prefixPieceTargetEdgeB output leaf select noTwo index selection unaffected (four.slot i))
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index
          (isolatedFreeEdgeB (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection unaffected
              external)) original)
      index more (goodFourCostB d p.epsilon Cx Cv) := by
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
  have bound : index < (refinePlanB select (outputMolecule output.word leaf)).length ∨
      index = 0 := Or.inl (Nat.lt_of_succ_lt more)
  let e₁ := isolatedPieceEdgeB R.data R.wf selection unaffected (four.slot i)
  let e₂ := isolatedFreeEdgeB R.data R.wf selection unaffected external
  let near := fun original => H original * edgeLinkNearB d p.epsilon
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e₁)
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e₂) original
  have measurableNear : Measurable near :=
    measurableH.mul (measurable_edgeLinkNearB p.epsilon _ _)
  have nearOne : ∀ original, near original ≤ 1 := fun original =>
    mul_le_one' (weightOne original) (edgeLinkNearB_le_one p.epsilon _ _ original)
  unfold goodFourCostB
  exact actual_prefix_weighted_isolated_event_transferB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma gammaNonnegative q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv near measurableNear nearOne
        index more selection unaffected nodeEq
        (fun free => goodFourEvent (prefixPieceB output leaf select noTwo index selection).layers
          input.tau p.epsilon Cx Cv
            (prefixPieceCenterB p output leaf select noTwo alpha index selection unaffected)
            (four.slot i) (four.slot j) (free.1 external).1)
        (fun _ => measurableSet_goodFourEvent _ _ _ _ _ _ _ _ _)
        (fun scalar parent nonzero => by
          refine ⟨covered_speed_gaussian_actual_prefix_piece_boxB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
              highest T horizon Bq BqNonnegative solutionBound alpha Cv index bound selection
                unaffected Cx radiusBound scalar parent
                  (actual_prefix_weighted_lift_ne_zeroB p hd two f0 finite output leaf select noTwo
                    choices orientations schedule theta beta Bq q ell before highest alpha Cv index
                      _ near nearOne scalar parent nonzero), ?_⟩
          have close := prefix_near_support_of_liftB p hd two f0 finite output leaf select noTwo
            choices orientations schedule theta tau_same beta betaPositive q ell before highest T
              horizon Bq BqNonnegative solutionBound alpha Cv index bound e₁ e₂ H scalar parent
                nonzero
          show _ ∨ _ ∨ _
          right
          left
          rw [isolated_piece_phaseB _ _ _ unaffected, isolated_free_phaseB _ _ _ unaffected]
          exact close)
        _ (fun free boundary => isolated_good_four_kernel_event_mass_le
          (prefixPieceB output leaf select noTwo index selection)
          (generalCutOutputData_wellFormed
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
          hd four.schedule
          (isolated_piece_isFullB _ _
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).full selection
              unaffected)
          four.presentations four.one
          (fixed_output_single_bottom_shapeB _ _ selection four.schedule four.presentations
            four.one) i j hij hlegal
          (prefixPieceB output leaf select noTwo index selection).layers input.tau
          p.epsilon_positive small Cx Cv _ (free.1 external).1 boundary)

end Links



end

end Boltzmann.Estimates.Section92ActualLinkWeightedEventsB
