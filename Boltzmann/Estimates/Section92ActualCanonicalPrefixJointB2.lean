module

public import Boltzmann.Estimates.Section92ActualCoveredWordSpeedGaussianB
public import Boltzmann.Estimates.Section92ActualCanonicalPrefixJointB
public import Boltzmann.Estimates.ActualWordRestoredCanonicalClockSupportB
public import Boltzmann.Estimates.Section92ActualCoveredRestoredWordGaussianB
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The same original weighted Covered source through the actual extended prefix

The weighted-source and Gaussian-payment part of
`Section92ActualCanonicalPrefixJoint`, for words whose leaves may carry
`{33B}` components; it continues `Section92ActualCanonicalPrefixJointB`
(cc), whose continuation package `CPSAtB` and SAME recursively chosen
current `actualPrefixB` are used unchanged. Every object reading the
co-spine is read on the extended refined co-spine
`outputCoSpineBCore output leaf select noTwo`; the original weighted Covered
payload, the original cell, the restoration and the original strict clock
domain are the original ones (none of them reads the co-spine).

* the literal weighted graph tests `coveredWeightedGraphOriginalTestB`,
  `coveredWeightedGraphRestoredTestB`, their qualified mask
  `weighted_original_graph_test_eq_maskedB` and the produced regular
  contact `covered_weighted_graph_restored_nonzero_regularB`;
* the SAME actual extended prefix current specialized to that source,
  `coveredWeightedActualPrefixB`;
* the Gaussian payment `coveredSpeedGaussianGraphOriginalTestB`,
  `coveredSpeedGaussianGraphRestoredTestB`, its joint readback on the same
  lift `covered_speed_gaussian_same_lift_jointB`, the reweighting data
  `covered_speed_gaussian_reweight_dataB`, the projected-clock support
  `covered_speed_gaussian_J_zero_outside_projected_clocksB`,
  `measurePreserving_wordSelectedClocksB`,
  `volume_wordSelectedClocks_projected_domainB`;
* the support facts of the SAME prefix lift at every prefix index:
  `actualPrefixSourceEdgeB`, `covered_speed_gaussian_actual_prefix_velocity_capB`,
  `covered_speed_gaussian_actual_prefix_position_boxB`,
  `covered_speed_gaussian_actual_prefix_source_supportB`, and the terminal
  identity `covered_speed_gaussian_actual_terminal_integralB`;
* the unpaid Gaussian bound `covered_speed_gaussian_actual_prefix_unpaid_boundB`,
  ONLY at the zero prefix: the bottom energy is not monotone along a prefix
  through a `{33B}` node, and at the zero prefix the actual reader is the
  identity (`actual_build_prefix_zeroB`).

Nonclaims: no estimate of the remaining CPS kernels, no finite primitive
mass, no integral rate, and no `NoThirtyThreeB`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCanonicalPrefixJointB2

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Boltzmann.Kinetic
open HardSphere.Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MixedFixedRootComposition MixedFixedRootComposition.Reorder
open MixedFixedRootComposition.Reorder.Word ActualNativeFreeSpine
open MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn ChoicesB OrientationsB AnglesB)
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualGeneralFreeFullness
open RawIncidence.OvSegment.GeneralCutRegularContactSupport
open ActualNormalThreeAngularChart
open Section92ActualCoveredOriginalPlusSource ActualODeletionPrefixClockBlock
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualWordReadbackB Section92ActualWordPairingB Section92ActualSelectedAtomsB
open MixedFixedRootCompositionReorderWordB ActualWordRestoredCanonicalClockSupportB
open Section92ActualCoveredWordSpeedGaussianB
open scoped ENNReal BigOperators

noncomputable section

-- copy of the private CPSAtB.good_reindex in Section92ActualCanonicalPrefixJointB
private theorem CPSAtB.good_reindex {target : MoleculeData} {dimension : ℕ}
    {R : FreeRemainder target} {S S' : CoSpineBOn R.data R.wf}
    (same : S = S') (current : CPSAtB dimension R S)
    (epsilon : ℝ)
    (originalIntegral : (ℝ≥0∞ →
      Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞) → ℝ≥0∞)
    (Q : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (reader : Definition73AllEdgeRealAssociatedVariables dimension target.incidence →
      Definition73AllEdgeRealAssociatedVariables dimension R.data.incidence)
    (good : current.Good epsilon originalIntegral Q reader) :
    (current.reindexSpine same).Good epsilon originalIntegral Q reader := by
  cases same
  exact good

-- copy of the private same_lift_supported_joint in Section92ActualCanonicalPrefixJoint.
-- This algebra transfers the already constructed original-Q joint property.
-- Q=0 uses the actual zero mask; otherwise Q is genuinely finite. G may be
-- infinite. No incoming flux or primitive mass is divided by this identity.
private theorem same_lift_supported_joint {Original Current : Type*}
    (Q G : Original → ℝ≥0∞) (finiteQ : ∀ original, Q original ≠ ⊤)
    (supported : ∀ original, Q original = 0 → G original = 0)
    (reader : Original → Current)
    (lift : (ℝ≥0∞ → Original → ℝ≥0∞) → ℝ≥0∞ → Current → ℝ≥0∞)
    (joint : ∀ H : ℝ≥0∞ → Current → Original → ℝ≥0∞,
      ∀ scalar current,
        lift (fun b original => Q original * H b (reader original) original) scalar current =
        lift (fun b original => Q original * H b current original) scalar current) :
    ∀ H : ℝ≥0∞ → Current → Original → ℝ≥0∞, ∀ scalar current,
      lift (fun b original => G original * H b (reader original) original) scalar current =
      lift (fun b original => G original * H b current original) scalar current := by
  have cancel (original : Original) : Q original * (G original / Q original) = G original :=
    ENNReal.mul_div_cancel' (supported original)
      (fun infinite => False.elim (finiteQ original infinite))
  intro H scalar current
  have replace := joint (fun b state original =>
    (G original / Q original) * H b state original) scalar current
  simpa only [← mul_assoc, cancel] using replace

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- The literal Native weighted-Q on its SAME original support, word cell
and fixed-theta extended graph. The single original gain is unchanged. -/
def coveredWeightedGraphOriginalTestB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  (allEdgeCellCore output leaf).indicator fun original =>
    if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, original) ∈
        wordReadbackGraphB output leaf select noTwo choices orientations input.presentations then
      Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload
        p hd two f0 finite input beta original else 0

/-- The actual word restoration of that same weighted source. -/
def coveredWeightedGraphRestoredTestB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞ :=
  restoredObservable (output.word.trace leaf.1) schedule input.presentations p.epsilon
    (coveredWeightedGraphOriginalTestB p hd two f0 finite output leaf select noTwo choices
      orientations theta beta)

private theorem measurable_weighted_original_graph_testB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredWeightedGraphOriginalTestB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta) := by
  have graph : MeasurableSet
      {original : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence |
        (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, original) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations} :=
    (measurableSet_wordReadbackGraphB output leaf select noTwo choices orientations
      input.presentations).preimage (measurable_const.prodMk measurable_id)
  exact ((Section92ActualCoveredWordGaussianAmplitude.measurable_coveredWeightedPlusPayload
    p hd two f0 finite input beta q ell before highest).ite graph measurable_const).indicator
      (measurableSet_allEdgeCellCore output leaf)

/-- The literal weighted original extended graph test keeps its original
qualified support mask. -/
theorem weighted_original_graph_test_eq_maskedB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta : ℝ) :
    coveredWeightedGraphOriginalTestB p hd two f0 finite output leaf select noTwo choices
        orientations theta beta =
      (allEdgeCellCore output leaf).indicator
        (((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
          input.support).indicator fun original =>
          if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta,
              original) ∈
              wordReadbackGraphB output leaf select noTwo choices orientations
                input.presentations then
            ENNReal.ofReal (coveredPlusQ p hd two f0 finite input original) *
              ENNReal.ofReal (Real.exp ((beta / 5) *
                ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
                  ‖(original.1 edge).2‖ ^ 2)) else 0) := by
  funext original
  classical
  simp only [coveredWeightedGraphOriginalTestB,
    Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload,
    coveredPlusPayload, Set.indicator_apply]
  split_ifs <;> simp only [zero_mul]

/-- Nonzero of the actual weighted extended test PRODUCES regularity of its
same restored target; this is not a qualification supplied at a fixed
angular fiber. -/
theorem covered_weighted_graph_restored_nonzero_regularB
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
    ∀ atom, state ∈
      (canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet p.epsilon := by
  have measurableTest := measurable_weighted_original_graph_testB p hd two f0 finite output leaf
    select noTwo choices orientations theta beta q ell before highest
  have mask := weighted_original_graph_test_eq_maskedB p hd two f0 finite output leaf select
    noTwo choices orientations theta beta
  rw [mask] at measurableTest
  unfold coveredWeightedGraphRestoredTestB at nonzero
  rw [mask] at nonzero
  exact (restored_masked_payload_actual_clock_supportB output leaf select noTwo 0 schedule
    (fun original =>
      if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, original) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations then
        ENNReal.ofReal (coveredPlusQ p hd two f0 finite input original) *
          ENNReal.ofReal (Real.exp ((beta / 5) *
            ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
              ‖(original.1 edge).2‖ ^ 2)) else 0)
    state measurableTest nonzero).1

theorem covered_weighted_graph_restored_nonzero_clockB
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
    ∀ atom, state.2 atom ∈ Set.Ioo
      ((((source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding atom)).val : ℝ) - 1) *
          (input.tau.1 : ℝ))
      (((source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding atom)).val : ℝ) *
          (input.tau.1 : ℝ)) := by
  have measurableTest := measurable_weighted_original_graph_testB p hd two f0 finite output leaf
    select noTwo choices orientations theta beta q ell before highest
  have mask := weighted_original_graph_test_eq_maskedB p hd two f0 finite output leaf select
    noTwo choices orientations theta beta
  rw [mask] at measurableTest
  unfold coveredWeightedGraphRestoredTestB at nonzero
  rw [mask] at nonzero
  exact (restored_masked_payload_actual_clock_supportB output leaf select noTwo 0 schedule
    (fun original =>
      if (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d theta, original) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations then
        ENNReal.ofReal (coveredPlusQ p hd two f0 finite input original) *
          ENNReal.ofReal (Real.exp ((beta / 5) *
            ∑ edge ∈ source.molecule.data.incidence.bottomEndEdges,
              ‖(original.1 edge).2‖ ^ 2)) else 0)
    state measurableTest nonzero).2.1

/-- Specialize the SAME actual extended prefix current to the literal
Covered weighted source. Its original regular support is supplied by that
source; the caller does not choose a new continuation or a support
certificate. -/
def coveredWeightedActualPrefixB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (n : ℕ)
    (bound : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    {current : CPSAtB d (actualBuildPrefixFreeRemainderB output leaf select noTwo n)
      (actualBuildPrefixSpineB output leaf select noTwo n) //
      current.Good p.epsilon
        (fun F => unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
          (targetFullCore output leaf) d p.epsilon theta (fun obs => F obs.1 obs.2))
        (coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta)
        (actualBuildPrefixStateB output leaf select noTwo n d)} :=
  actualPrefixB p output leaf select noTwo choices theta
    (coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta)
    (fun original nonzero => covered_weighted_graph_restored_nonzero_regularB p hd two f0
      finite output leaf select noTwo choices orientations schedule theta beta q ell before
        highest original nonzero) n bound

/-- The actual second (9.75) Gaussian payment, with its original leaf cell,
extended parameter graph, sector, velocity cap and original payload nonzero
mask. The selected flux is not divided out or paid again. -/
def coveredSpeedGaussianGraphOriginalTestB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence → ℝ≥0∞ :=
  (allEdgeCellCore output leaf).indicator fun original =>
    Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p hd two f0 finite
      output leaf select noTwo choices orientations theta beta Bq alpha Cv (0, original)

/-- This Gaussian payment uses exactly the original deletion restoration,
not a separately chosen source reader or native kernel. -/
def coveredSpeedGaussianGraphRestoredTestB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞ :=
  restoredObservable (output.word.trace leaf.1) schedule input.presentations p.epsilon
    (coveredSpeedGaussianGraphOriginalTestB p hd two f0 finite output leaf select noTwo choices
      orientations theta beta Bq alpha Cv)

private theorem measurable_speed_gaussian_original_testB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (coveredSpeedGaussianGraphOriginalTestB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta Bq alpha Cv) := by
  have paid := (Section92ActualCoveredWordSpeedGaussianB.measurable_sector_testsB
    p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha Cv
      q ell before highest).2
  exact (paid.comp (measurable_const.prodMk measurable_id)).indicator
    (measurableSet_allEdgeCellCore output leaf)

/-- At the ZERO prefix, the literal restored extended source keeps the
entire unpaid inventory of the actual co-spine. Its trace/selected
inventory is produced by the source bound; the restoration, contact and
leaf cell are unchanged. Stated only at the zero prefix: the bottom energy
is not monotone along a prefix through a `{33B}` node, and at the zero
prefix the actual reader is the identity (`actual_build_prefix_zeroB`). -/
theorem covered_speed_gaussian_actual_prefix_unpaid_boundB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (nonnegative : 0 ≤ beta)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo 0
    let S := actualBuildPrefixSpineB output leaf select noTwo 0
    let read := actualBuildPrefixStateB output leaf select noTwo 0 d state
    let original := ActualODeletionContactReconstruction.prefixContactExpansion
      (output.word.trace leaf.1) input.presentations p.epsilon state
    coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv state ≤
      (ENNReal.ofReal (source.gain.factor d p.epsilon *
          (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        ENNReal.ofReal (Real.exp (-(beta / 40) *
          ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(original.1 edge).2‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(beta / 10) *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2))) /
        ENNReal.ofReal (∏ atom ∈ Finset.univ \ selectedAtomsB S.2,
          (1 + ‖((canonicalFamily R.wf atom).incomingPhasePair read.1).1.2 -
            ((canonicalFamily R.wf atom).incomingPhasePair read.1).2.2‖)) := by
  intro R S read original
  have paidMeas := measurable_speed_gaussian_original_testB p hd two f0 finite output leaf
    select noTwo choices orientations theta beta Bq alpha Cv q ell before highest
  unfold coveredSpeedGaussianGraphRestoredTestB
  rw [restoredObservable_eq_indicator _ schedule input.presentations p.epsilon _ paidMeas]
  by_cases support : state ∈ prefixContactSupport (output.word.trace leaf.1)
      input.presentations p.epsilon
  · rw [Set.indicator_of_mem support]
    unfold coveredSpeedGaussianGraphOriginalTestB
    by_cases cell : original ∈ allEdgeCellCore output leaf
    · change (allEdgeCellCore output leaf).indicator _ original ≤ _
      rw [Set.indicator_of_mem cell]
      have bound :=
        Section92ActualCoveredWordSpeedGaussianB.actual_sector_gaussian_prefix_unpaid_boundB
          p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq
            nonnegative alpha Cv (0, original)
      have recover := ActualODeletionContactReconstruction.stateTransport_prefixContactExpansion
        (output.word.trace leaf.1) input.presentations p.epsilon state
      dsimp only [original] at bound
      rw [recover] at bound
      exact bound
    · change (allEdgeCellCore output leaf).indicator _ original ≤ _
      rw [Set.indicator_of_notMem cell]
      exact bot_le
  · rw [Set.indicator_of_notMem support]
    exact bot_le

private theorem speed_gaussian_original_zero_of_weighted_zeroB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (original : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (zeroQ : coveredWeightedGraphOriginalTestB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta original = 0) :
    coveredSpeedGaussianGraphOriginalTestB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta Bq alpha Cv original = 0 := by
  by_cases cell : original ∈ allEdgeCellCore output leaf
  · unfold coveredSpeedGaussianGraphOriginalTestB
    rw [Set.indicator_of_mem cell]
    unfold Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
    split_ifs with paid
    · have payloadZero : Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload
          p hd two f0 finite input beta original = 0 := by
        simpa only [coveredWeightedGraphOriginalTestB, Set.indicator_of_mem cell,
          ite_eq_left paid.1] using zeroQ
      exact False.elim (paid.2.2 payloadZero)
    · rfl
  · exact Set.indicator_of_notMem cell _

private theorem weighted_restored_test_ne_topB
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
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta state ≠ ⊤ := by
  have amplitude :=
    Section92ActualCoveredRestoredWordGaussianB.restored_coveredWeightedPlusPayload_le_gaussianB
      p hd two f0 finite input tau_same beta betaPositive q ell before highest T horizon
        Bq BqNonnegative solutionBound output leaf select noTwo choices orientations theta
          schedule state
  change coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta state ≤ _ at amplitude
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)) amplitude

theorem speed_gaussian_restored_zero_of_weighted_zeroB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (zeroQ : coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta state = 0) :
    coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq alpha Cv state = 0 := by
  have originalMeas := measurable_weighted_original_graph_testB p hd two f0 finite output leaf
    select noTwo choices orientations theta beta q ell before highest
  have paidMeas := measurable_speed_gaussian_original_testB p hd two f0 finite output leaf
    select noTwo choices orientations theta beta Bq alpha Cv q ell before highest
  unfold coveredWeightedGraphRestoredTestB at zeroQ
  unfold coveredSpeedGaussianGraphRestoredTestB
  rw [restoredObservable_eq_indicator _ schedule input.presentations p.epsilon _ originalMeas]
    at zeroQ
  rw [restoredObservable_eq_indicator _ schedule input.presentations p.epsilon _ paidMeas]
  by_cases support : state ∈ prefixContactSupport (output.word.trace leaf.1)
      input.presentations p.epsilon
  · rw [Set.indicator_of_mem support] at zeroQ ⊢
    exact speed_gaussian_original_zero_of_weighted_zeroB p hd two f0 finite output leaf select
      noTwo choices orientations theta beta Bq alpha Cv _ zeroQ
  · exact Set.indicator_of_notMem support _

/-- The extended Gaussian payment inherits joint readback on the SUPPLIED
original-Q lift. Original-Q pointwise finiteness is produced from the true
strict-earlier Covered bound; the payment's zero support is produced from
its literal masks. There is no new factory and no assumption of finite CPS
or integral rate. -/
theorem covered_speed_gaussian_same_lift_jointB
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
    (lift : (ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞) →
      ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence → ℝ≥0∞)
    (originalJoint : ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence →
        Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
      ∀ scalar state,
        lift (fun b original =>
          coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
            orientations schedule theta beta original *
              H b (actualBuildPrefixStateB output leaf select noTwo n d original) original)
            scalar state =
          lift (fun b original =>
            coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
              orientations schedule theta beta original * H b state original) scalar state) :
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    Measurable G ∧
      (∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence →
          Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence → ℝ≥0∞,
        ∀ scalar state,
          lift (fun b original => G original *
              H b (actualBuildPrefixStateB output leaf select noTwo n d original) original)
              scalar state =
            lift (fun b original => G original * H b state original) scalar state) := by
  constructor
  · exact measurable_restoredObservable _ schedule input.presentations p.epsilon
      (measurable_speed_gaussian_original_testB p hd two f0 finite output leaf select noTwo
        choices orientations theta beta Bq alpha Cv q ell before highest)
  · exact same_lift_supported_joint
      (coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta)
      (coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv)
      (weighted_restored_test_ne_topB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
          BqNonnegative solutionBound)
      (speed_gaussian_restored_zero_of_weighted_zeroB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq alpha Cv q ell before highest)
      (actualBuildPrefixStateB output leaf select noTwo n d) lift originalJoint

/-- Exact reweighting data consumed by the SAME canonical native primitive,
on the extended co-spine. The quotient is of the finite original density Q,
never incoming flux; its support and sector are produced by the literal
Gaussian payment mask. -/
theorem covered_speed_gaussian_reweight_dataB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    let Q := coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    Measurable Q ∧ Measurable G ∧ (∀ state, Q state * (G state / Q state) = G state) ∧
      (∀ state, G state ≠ 0 →
        let original := ActualODeletionContactReconstruction.prefixContactExpansion
          (output.word.trace leaf.1) input.presentations p.epsilon state
        original ∈ Section92ActualCoveredOriginalPlusSpatialBox.plusBottomCellSector input alpha ∧
          ∀ edge, ‖(original.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) := by
  have originalMeas := measurable_weighted_original_graph_testB p hd two f0 finite output leaf
    select noTwo choices orientations theta beta q ell before highest
  have paidMeas := measurable_speed_gaussian_original_testB p hd two f0 finite output leaf
    select noTwo choices orientations theta beta Bq alpha Cv q ell before highest
  refine ⟨measurable_restoredObservable _ schedule input.presentations p.epsilon originalMeas,
    measurable_restoredObservable _ schedule input.presentations p.epsilon paidMeas, ?_, ?_⟩
  · intro state
    exact ENNReal.mul_div_cancel'
      (speed_gaussian_restored_zero_of_weighted_zeroB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta Bq alpha Cv q ell before highest state)
      (fun infinite => False.elim (weighted_restored_test_ne_topB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
          highest T horizon Bq BqNonnegative solutionBound state infinite))
  · intro state nonzero
    unfold coveredSpeedGaussianGraphRestoredTestB at nonzero
    rw [restoredObservable_eq_indicator _ schedule input.presentations p.epsilon _ paidMeas]
      at nonzero
    by_cases support : state ∈ prefixContactSupport (output.word.trace leaf.1)
        input.presentations p.epsilon
    · rw [Set.indicator_of_mem support] at nonzero
      unfold coveredSpeedGaussianGraphOriginalTestB at nonzero
      by_cases cell : ActualODeletionContactReconstruction.prefixContactExpansion
          (output.word.trace leaf.1) input.presentations p.epsilon state ∈ allEdgeCellCore output leaf
      · rw [Set.indicator_of_mem cell] at nonzero
        unfold Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB at nonzero
        split_ifs at nonzero with paid
        · exact paid.2.1
        · exact False.elim (nonzero rfl)
      · exact False.elim (nonzero (Set.indicator_of_notMem cell _))
    · exact False.elim (nonzero (Set.indicator_of_notMem support _))

-- copy of the private covered_weighted_payload_zero_outside_time in
-- Section92ActualCanonicalPrefixJoint
private theorem covered_weighted_payload_zero_outside_time
    (beta : ℝ)
    (original : Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence)
    (outside : original.2 ∉ definition73RealAssociatedTimeDomain
      source.molecule.data.layers input.tau) :
    Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload
      p hd two f0 finite input beta original = 0 := by
  have qZero : coveredPlusQ p hd two f0 finite input original = 0 := by
    unfold coveredPlusQ
    rw [ite_eq_right outside, mul_zero]
  have payloadZero : coveredPlusPayload p hd two f0 finite input original = 0 := by
    unfold coveredPlusPayload
    by_cases member : original ∈
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv input.full).symm ⁻¹'
          input.support
    · rw [Set.indicator_of_mem member, qZero, ENNReal.ofReal_zero]
    · exact Set.indicator_of_notMem member _
  unfold Section92ActualCoveredWordGaussianAmplitude.coveredWeightedPlusPayload
  rw [payloadZero, zero_mul]

/-- The SAME extended Gaussian second-(9.75) pairing is zero outside all
original projected clocks. Its original-payload nonzero mask supplies this
support; no selected flux is cancelled, and the empty-selected/full-omitted
case retains the literal original domain before the common clock payment. -/
theorem covered_speed_gaussian_J_zero_outside_projected_clocksB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (omega : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
      HardSphere.CollisionNormal d)
    (time : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) → ℝ)
    (velocity : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
      Velocity d)
    (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (outside : wordSelectedClocksB output leaf select noTwo time ∉
      ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
        (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) :
    let theta := (terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
      (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB p hd two f0 finite
        output leaf select noTwo choices orientations theta beta Bq alpha Cv) = 0 := by
  intro theta
  have testZero : Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
      p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha Cv =
        fun _ => 0 := by
    funext obs
    unfold Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
    split_ifs with paid
    · have outsideTime : obs.2.2 ∉ definition73RealAssociatedTimeDomain
          source.molecule.data.layers input.tau := by
        intro intime
        exact outside (wordSelectedClocks_mem_projectedDomain_of_graphB output leaf select
          noTwo choices orientations input.presentations omega time velocity obs.2 paid.1
            input.tau intime)
      exact False.elim (paid.2.2 (covered_weighted_payload_zero_outside_time
        p hd two f0 finite beta obs.2 outsideTime))
    · rfl
  rw [testZero]
  have zeroPair := wordPairing_const_mulB output leaf select noTwo choices schedule
    input.presentations theta (0 : ℝ≥0∞) (by simp) (W := fun _ => 1) measurable_const
  simpa only [zero_mul] using zeroPair

private def selected_word_clock_index_equivB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ↥((Finset.univ : Finset source.molecule.data.incidence.Atom) \
      (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) ≃
      ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) :=
  let doubleComplement :
      ↥((Finset.univ : Finset source.molecule.data.incidence.Atom) \
        (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) ≃
        ↥(sourceSelectedAtomsB output leaf select noTwo) :=
    { toFun := fun atom => ⟨atom.val, by
        by_contra absent
        exact (Finset.mem_sdiff.mp atom.property).2
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, absent⟩)⟩
      invFun := fun atom => ⟨atom.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        intro omitted
        exact (Finset.mem_sdiff.mp omitted).2 atom.property⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  (doubleComplement.trans (sourceSelectedEquivB output leaf select noTwo).symm).trans
    (selectedAtomTerminalEquivB (outputCoSpineBCore output leaf select noTwo).2)

/-- The literal extended selected clocks preserve product Lebesgue measure.
This is just the actual retained-atom/terminal bijection, including an
empty selected set; no independent clock domains are introduced. -/
theorem measurePreserving_wordSelectedClocksB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    MeasurePreserving (wordSelectedClocksB output leaf select noTwo) volume volume := by
  let e := selected_word_clock_index_equivB p output leaf select noTwo
  have same : wordSelectedClocksB output leaf select noTwo =
      MeasurableEquiv.piCongrLeft (fun _ :
        ↥((Finset.univ : Finset source.molecule.data.incidence.Atom) \
          (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) => ℝ) e.symm := by
    funext time atom
    change time (e atom) = (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm) time atom
    have reindex :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e.symm time (e atom)
    simpa only [Equiv.symm_apply_apply] using reindex.symm
  rw [same]
  exact volume_measurePreserving_piCongrLeft _ e.symm

/-- The SAME complete projected-clock domain has the same volume under the
actual terminal-named extended clocks used by (9.75). All omitted
coordinates, including the full-omitted zero-dimensional case, remain in
this domain. -/
theorem volume_wordSelectedClocks_projected_domainB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    volume {time | wordSelectedClocksB output leaf select noTwo time ∈
      ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
        (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)} =
      volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
        (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) := by
  exact (measurePreserving_wordSelectedClocksB p output leaf select noTwo).measure_preimage
    (ActualProjectedClockDomain.measurableSet_projectedDomain
      source.molecule.data.layers input.tau
        (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)).nullMeasurableSet

/-- Choose original edges before reading states, through the SAME deletion
trace and literal extended prefix STAR reader. No injectivity or phase law
is inferred merely from this choice. -/
def actualPrefixSourceEdgeB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (edge : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Edge) :
    source.molecule.data.incidence.Edge :=
  Classical.choose ((output.word.trace leaf.1).edgeMap_surjective
    (actualBuildPrefixOriginalEdgeB output leaf select noTwo n edge))

private theorem actual_prefix_original_gaussian_velocity_capB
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
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv state ≠ 0) :
    ∀ edge, ‖((actualBuildPrefixStateB output leaf select noTwo n d state).1 edge).2‖ ≤
      |Real.log p.epsilon| ^ Cv := by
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
  have originalRegular : ∀ atom, original ∈
      (input.presentations atom).definition73RegularContactStateSet p.epsilon := by
    intro atom
    simpa only [MeasurableEquiv.apply_symm_apply] using qualified.1.1.2 atom
  have originalCaps := (covered_speed_gaussian_reweight_dataB p hd two f0 finite output leaf
    select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv).2.2.2 state nonzero
  intro edge
  let originalEdge := actualPrefixSourceEdgeB p output leaf select noTwo n edge
  have mapped : trace.edgeMap originalEdge =
      actualBuildPrefixOriginalEdgeB output leaf select noTwo n edge :=
    Classical.choose_spec (trace.edgeMap_surjective
      (actualBuildPrefixOriginalEdgeB output leaf select noTwo n edge))
  have phase := stateTransport_phase_edgeMap_of_regular trace input.presentations p.epsilon
    original originalRegular originalEdge
  rw [mapped, qualified.2.2] at phase
  rw [actual_build_prefix_all_edge_phase_readbackB output leaf select noTwo n d state edge,
    phase]
  exact originalCaps.2 originalEdge

/-- The same actual extended Gaussian continuation retains the original
ALLedge velocity cap, through its own joint and zero laws. No ambient null
set is restricted to a copied-root fiber and no cap indicator changes the
test. -/
theorem covered_speed_gaussian_actual_prefix_velocity_capB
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
      ∀ edge, ‖(state.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv := by
  intro packet G H scalar state nonzero
  have joint := (covered_speed_gaussian_same_lift_jointB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv n packet.1.lift packet.2.joint).2
  exact packet.1.support packet.2.zero G (actualBuildPrefixStateB output leaf select noTwo n d)
    joint
    (fun current => ∀ edge, ‖(current.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv)
    (fun original sourceNonzero => actual_prefix_original_gaussian_velocity_capB p hd two f0
      finite output leaf select noTwo choices orientations schedule theta tau_same beta
        betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n
          original sourceNonzero)
    H scalar state nonzero

private theorem actual_prefix_original_gaussian_position_boxB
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
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence)
    (nonzero : coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv state ≠ 0) :
    actualBuildPrefixStateB output leaf select noTwo n d state ∈
      ActualFreeSpatialBoxDescent.edgePositionBox
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence
        (fun edge => latticePosition (alpha
          (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
            (source.molecule.data.incidence.lineOfEdge
              (actualPrefixSourceEdgeB p output leaf select noTwo n edge)))))
        (fun edge => ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
          source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
            (source.molecule.data.incidence.lineOfEdge
              (actualPrefixSourceEdgeB p output leaf select noTwo n edge))) := by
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
  have regular : ∀ atom, original ∈
      (input.presentations atom).definition73RegularContactStateSet p.epsilon := by
    intro atom
    simpa only [MeasurableEquiv.apply_symm_apply] using qualified.1.1.2 atom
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
  have sector := (covered_speed_gaussian_reweight_dataB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest
      T horizon Bq BqNonnegative solutionBound alpha Cv).2.2.2 state nonzero
  let representative : (output.word.target leaf.1).incidence.Edge →
      source.molecule.data.incidence.Edge :=
    fun edge => Classical.choose (trace.edgeMap_surjective edge)
  let center : source.molecule.data.incidence.Edge → Position d := fun edge =>
    latticePosition (alpha (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (source.molecule.data.incidence.lineOfEdge edge)))
  let radius : source.molecule.data.incidence.Edge → ℝ := fun edge =>
    ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
      source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
        (source.molecule.data.incidence.lineOfEdge edge)
  have targetBox : state ∈ ActualFreeSpatialBoxDescent.edgePositionBox
      (output.word.target leaf.1).incidence (center ∘ representative)
        (radius ∘ representative) := by
    intro edge
    have mapped : trace.edgeMap (representative edge) = edge :=
      Classical.choose_spec (trace.edgeMap_surjective edge)
    have phase := stateTransport_phase_edgeMap_of_regular trace input.presentations
      p.epsilon original regular (representative edge)
    rw [mapped, qualified.2.2] at phase
    change ‖(state.1 edge).1 - center (representative edge)‖ ≤ radius (representative edge)
    rw [phase]
    exact Section92ActualCoveredOriginalPlusSpatialBox.original_plus_sector_all_edge_box
      input alpha original regular sector.1 domain (|Real.log p.epsilon| ^ Cv)
        (Real.rpow_nonneg (abs_nonneg _) _) sector.2 (representative edge)
  exact actual_build_prefix_position_boxB output leaf select noTwo n d
    (center ∘ representative) (radius ∘ representative) state targetBox

/-- Nonzero extended Gaussian lifts have the actual inherited all-edge
spatial box on THIS literal weighted-prefix current. The support is derived
through its original-Q joint/zero laws; it is not an added primitive
premise. -/
theorem covered_speed_gaussian_actual_prefix_position_boxB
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
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence
        (fun edge => latticePosition (alpha
          (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
            (source.molecule.data.incidence.lineOfEdge
              (actualPrefixSourceEdgeB p output leaf select noTwo n edge)))))
        (fun edge => ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
          source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
            (source.molecule.data.incidence.lineOfEdge
              (actualPrefixSourceEdgeB p output leaf select noTwo n edge))) := by
  intro packet G H scalar state nonzero
  have joint := (covered_speed_gaussian_same_lift_jointB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv n packet.1.lift packet.2.joint).2
  exact packet.1.support packet.2.zero G (actualBuildPrefixStateB output leaf select noTwo n d)
    joint _
    (fun original sourceNonzero => actual_prefix_original_gaussian_position_boxB p hd two f0
      finite output leaf select noTwo choices orientations schedule theta tau_same beta
        betaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv n
          original sourceNonzero)
    H scalar state nonzero

/-- The SAME extended Gaussian prefix current has genuine regular contact
and the ORIGINAL strict physical clock windows. Both properties follow from
the original masked source, this current's joint/zero laws and its actual
frame reader; neither is a new numerical induction premise. -/
theorem covered_speed_gaussian_actual_prefix_source_supportB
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
      ∀ atom, state.2 atom ∈ Set.Ioo
        ((((source.molecule.data.layers.atomLayer
          ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
            (input.tau.1 : ℝ))
        (((source.molecule.data.layers.atomLayer
          ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
            (input.tau.1 : ℝ)) := by
  intro R packet G H scalar state nonzero
  have joint := (covered_speed_gaussian_same_lift_jointB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv n packet.1.lift packet.2.joint).2
  let actualSupport := fun current : Definition73AllEdgeRealAssociatedVariables d
      R.data.incidence =>
    (∀ atom, current ∈
      (canonicalFamily R.wf atom).definition73RegularContactStateSet p.epsilon) ∧
    ∀ atom, current.2 atom ∈ Set.Ioo
      ((((source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) - 1) *
          (input.tau.1 : ℝ))
      (((source.molecule.data.layers.atomLayer
        ((output.word.trace leaf.1).retainedAtomEmbedding (R.atom atom))).val : ℝ) *
          (input.tau.1 : ℝ))
  change actualSupport state
  refine packet.1.support packet.2.zero G (actualBuildPrefixStateB output leaf select noTwo n d)
    joint actualSupport ?_ H scalar state nonzero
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
  have clocks := covered_weighted_graph_restored_nonzero_clockB p hd two f0 finite output leaf
    select noTwo choices orientations schedule theta beta q ell before highest original nonzeroQ
  have readback := actual_build_prefix_frame_source_readbackB output leaf select noTwo n d
    original regular
  refine ⟨readback.1, ?_⟩
  intro atom
  rw [readback.2.2 atom]
  exact clocks (R.atom atom)

/-- The SAME complete extended majorant reaches the original source of its
actual computed base leaf. The scalar and whole original state remain
inside this prefix lift. This is the exact final integral identity consumed
by the numerical fold, including an empty plan; it assumes no target rate
or finite-CPS estimate and selects no other continuation. -/
theorem covered_speed_gaussian_actual_terminal_integralB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
    let valid : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 := by
      dsimp only [n]; omega
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n valid
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    ∀ H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
        (output.word.target leaf.1).incidence → ℝ≥0∞,
      unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices (targetFullCore output leaf) d
          p.epsilon theta (fun obs => G obs.2 * H obs.1 obs.2) =
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
          ∫⁻ state, packet.1.lift (fun b original => G original * H b original) 1 state
            ∂actualSource R.data R.wf d p.epsilon := by
  intro n valid R packet G H
  have terminal := actual_build_prefix_terminal_spineB output leaf select noTwo
  let current := packet.1.reindexSpine terminal
  have good := CPSAtB.good_reindex terminal packet.1 p.epsilon
    (fun F => unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
      (targetFullCore output leaf) d p.epsilon theta (fun obs => F obs.1 obs.2))
    (coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta) (actualBuildPrefixStateB output leaf select noTwo n d)
    packet.2
  have factor := good.factor (fun b original => G original * H b original)
  change unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices (targetFullCore output leaf)
      d p.epsilon theta (fun obs => G obs.2 * H obs.1 obs.2) =
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
      ∫⁻ state, current.lift (fun b original => G original * H b original) 1 state
        ∂actualSource R.data R.wf d p.epsilon at factor
  refine factor.trans ?_
  apply congrArg (fun value =>
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) * value)
  apply lintegral_congr
  intro state
  exact CPSAtB.reindexSpine_lift terminal packet.1 _ 1 state

end
end Boltzmann.Estimates.Section92ActualCanonicalPrefixJointB2
