module

public import Boltzmann.Estimates.Section92ActualCanonicalNodeStepsB
public import Boltzmann.Estimates.Section92ActualCanonicalPrefixJointB2
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The actual Gaussian inventory fold on the extended co-spine

The same-current numerical fold of `Section92ActualCanonicalCThreeNativeEvent`
for words whose leaves may carry `{33B}` components: the initial restored
source starts the inventory, every actual node of the extended build prefix
advances it through `actual_node_gaussian_inventory_at_costB` (kept and
selected nodes through the published one-node steps on the stand-in head,
a `{33B}` node through its own step at the cost `M · exp(2γ · cap²)`), and
the terminal leaf's source box gives the finite word-sector bound.

The `{33B}` nodes enter through the explicit node hypothesis
`ThirtyThreeBNodeMass`: at every `{33B}` node of the actual prefix, a
measurable set carrying the support of the SAME prefix lift on which the
node's step kernel, with its fixed output's epsilon factor, has mass at most
`M`. Its producer is the pointwise Proposition 9.3(2) bound of the leaf
kernel read through the step kernel
(`Section92ThirtyThreeBStepKernelMass.stepKernel_leafReader_preimage`), the
velocity cap, the clock support and the (9.23) separation carried along the
prefix.

Nonclaims: no rate and no uniform-in-epsilon bound; the coefficient is
finite and constructed from the literal prefix costs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEventB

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
open Section92ActualWordPairingB
open scoped ENNReal

noncomputable section

/-! ## The source box Gaussian bound -/

section OriginalBottomMass

attribute [local instance] Fintype.ofFinite

-- copy of the private original_bottom_box_gaussian_mass in
-- Section92ActualCanonicalCThreeNativeEvent
private theorem original_bottom_box_gaussian_mass
    {d : ℕ} (M : RawIncidence) (gamma : ℝ)
    (center : M.BottomEnd → Position d) (radius : M.BottomEnd → ℝ) :
    let factors := fun bottom : M.BottomEnd => fun phase : PhasePoint d =>
      (Metric.closedBall (center bottom) (radius bottom)).indicator
        (fun _ => (1 : ℝ≥0∞)) phase.1 *
          ENNReal.ofReal (Real.exp (-gamma * ‖phase.2‖ ^ 2))
    (∫⁻ bottom : Definition73BottomEndPhaseConfiguration d M,
      ∏ edge : M.BottomEnd, factors edge (bottom edge) ∂volume) =
      ∏ edge : M.BottomEnd,
        (volume : Measure (Position d)) (Metric.closedBall (center edge) (radius edge)) *
          gaussianMass gamma d := by
  intro factors
  have measurableFactors (edge : M.BottomEnd) : Measurable (factors edge) := by
    exact (((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).mul
      (by fun_prop))
  rw [volume_pi, FinitePiDensity.lintegral_pi_prod _ factors measurableFactors]
  apply Finset.prod_congr rfl
  intro edge _
  rw [phasePoint_volume_eq_prod]
  calc
    _ = (∫⁻ position : Position d,
          (Metric.closedBall (center edge) (radius edge)).indicator
            (fun _ => (1 : ℝ≥0∞)) position ∂volume) *
        ∫⁻ velocity : Velocity d,
          ENNReal.ofReal (Real.exp (-gamma * ‖velocity‖ ^ 2)) ∂volume :=
      lintegral_prod_mul
        (measurable_const.indicator measurableSet_closedBall).aemeasurable
        (by fun_prop)
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_closedBall, one_mul]
      rfl

-- copy of the private original_source_box_gaussian_bound in
-- Section92ActualCanonicalCThreeNativeEvent
private theorem original_source_box_gaussian_bound
    {d : ℕ} (data : MoleculeData) (wf : data.WellFormed) (epsilon gamma : ℝ)
    (gammaPositive : 0 < gamma) (C : ℝ≥0∞) (finiteC : C ≠ ⊤)
    (center : data.incidence.Edge → Position d) (radius : data.incidence.Edge → ℝ)
    (U : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (box : ∀ state, U state ≠ 0 →
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox data.incidence center radius)
    (density : ∀ state, U state ≤ C * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, U state ∂actualSource data wf d epsilon) ≤
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (C * ∏ edge : data.incidence.BottomEnd,
          (volume : Measure (Position d)) (Metric.closedBall (center edge.1) (radius edge.1)) *
            gaussianMass gamma d) ∧
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, U state ∂actualSource data wf d epsilon) ≠ ⊤ := by
  let factors := fun edge : data.incidence.BottomEnd => fun phase : PhasePoint d =>
    (Metric.closedBall (center edge.1) (radius edge.1)).indicator
      (fun _ => (1 : ℝ≥0∞)) phase.1 *
        ENNReal.ofReal (Real.exp (-gamma * ‖phase.2‖ ^ 2))
  let weight : Definition73BottomEndPhaseConfiguration d data.incidence → ℝ≥0∞ :=
    fun bottom => ∏ edge : data.incidence.BottomEnd, factors edge (bottom edge)
  have measurableFactor (edge : data.incidence.BottomEnd) : Measurable (factors edge) := by
    dsimp only [factors]
    exact (((measurable_const.indicator measurableSet_closedBall).comp measurable_fst).mul
      (by fun_prop))
  have measurableWeight : Measurable weight :=
    Finset.measurable_prod Finset.univ (fun edge _ =>
      (measurableFactor edge).comp (measurable_pi_apply edge))
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73BottomEndPhaseRestriction state.1
  have measurableReader : Measurable reader :=
    measurable_definition73BottomEndPhaseRestriction.comp measurable_fst
  let extensions := definition73RegularExtensionBottomSet (canonicalFamily wf) epsilon
    (Set.univ : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
  have bottomMap : (actualSource data wf d epsilon).map reader =
      (volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)).restrict
        extensions := by
    have originalMap :=
      (canonicalSchedule wf).definition73ScheduledRegularJointMeasure_restrict_map_bottom
        wf.linePathWellFormed (canonicalFamily wf) epsilon
        (Set.univ : Set (Definition73AllEdgeRealAssociatedVariables d data.incidence))
        MeasurableSet.univ
    have sameFintype : Fintype.ofFinite data.incidence.BottomEnd =
        (inferInstance : Fintype data.incidence.BottomEnd) := Subsingleton.elim _ _
    rw [sameFintype] at originalMap
    simpa only [Measure.restrict_univ, actualSource, reader, extensions] using originalMap
  have pointwise (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
      U state ≤ C * weight (reader state) := by
    by_cases nonzero : U state = 0
    · rw [nonzero]
      exact bot_le
    · have inside := box state nonzero
      have weightEquals : weight (reader state) = ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) := by
        have factorEquals (edge : data.incidence.BottomEnd) :
            factors edge (reader state edge) =
              ENNReal.ofReal (Real.exp (-gamma * ‖(state.1 edge.1).2‖ ^ 2)) := by
          have member : (state.1 edge.1).1 ∈ Metric.closedBall (center edge.1) (radius edge.1) := by
            simpa only [Metric.mem_closedBall, dist_eq_norm] using inside edge.1
          change (Metric.closedBall (center edge.1) (radius edge.1)).indicator
            (fun _ => (1 : ℝ≥0∞)) (state.1 edge.1).1 * _ = _
          rw [Set.indicator_of_mem member, one_mul]
          rfl
        change (∏ edge : data.incidence.BottomEnd, factors edge (reader state edge)) = _
        simp_rw [factorEquals]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
          ← Real.exp_sum, ← Finset.mul_sum]
        have sumEquals : (∑ edge : data.incidence.BottomEnd, ‖(state.1 edge.1).2‖ ^ 2) =
            ∑ edge ∈ data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2 := by
          letI : Fintype data.incidence.BottomEnd :=
            Finset.fintypeCoeSort data.incidence.bottomEndEdges
          calc
            _ = ∑ edge : data.incidence.BottomEnd, ‖(state.1 edge.1).2‖ ^ 2 := by
              apply Finset.sum_congr
              · ext edge
                simp only [Finset.mem_univ]
              · intro edge _
                rfl
            _ = _ := Finset.sum_coe_sort data.incidence.bottomEndEdges
              (fun edge : data.incidence.Edge => ‖(state.1 edge).2‖ ^ 2)
        exact congrArg (fun energy : ℝ => ENNReal.ofReal (Real.exp (-gamma * energy))) sumEquals
      exact (density state).trans_eq (congrArg (C * ·) weightEquals.symm)
  have rawBound : (∫⁻ state, U state ∂actualSource data wf d epsilon) ≤
      C * ∏ edge : data.incidence.BottomEnd,
        (volume : Measure (Position d)) (Metric.closedBall (center edge.1) (radius edge.1)) *
          gaussianMass gamma d := by
    calc
      _ ≤ ∫⁻ state, C * weight (reader state) ∂actualSource data wf d epsilon :=
        lintegral_mono pointwise
      _ = C * ∫⁻ state, weight (reader state) ∂actualSource data wf d epsilon :=
        lintegral_const_mul' C _ finiteC
      _ = C * ∫⁻ bottom, weight bottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)).restrict
            extensions := by
        rw [← bottomMap, lintegral_map measurableWeight measurableReader]
      _ ≤ C * ∫⁻ bottom, weight bottom
          ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d data.incidence)) :=
        mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) C
      _ = _ := congrArg (C * ·) (original_bottom_box_gaussian_mass data.incidence gamma
        (fun edge => center edge.1) (fun edge => radius edge.1))
  have finiteMass : (∏ edge : data.incidence.BottomEnd,
      (volume : Measure (Position d)) (Metric.closedBall (center edge.1) (radius edge.1)) *
        gaussianMass gamma d) ≠ ⊤ := by
    apply ENNReal.prod_ne_top
    intro edge _
    exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (gaussianMass_ne_top gammaPositive d)
  have normalized := mul_le_mul_right rawBound
    (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon))
  exact ⟨normalized, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top finiteC finiteMass)) normalized⟩

end OriginalBottomMass

/-! ## The fold on the extended co-spine -/

section Fold

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The actual masked restored source starts the extended fold** at the
zero prefix, with the unpaid product of the extended word spine. -/
theorem actual_restored_initial_gaussian_inventoryB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq gamma : ℝ)
    (nonnegative : 0 ≤ beta) (gammaUpper : gamma ≤ beta / 10)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (state : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence) :
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo 0
    let S0 := actualBuildPrefixSpineB output leaf select noTwo 0
    let read := actualBuildPrefixStateB output leaf select noTwo 0 d state
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    let C := ENNReal.ofReal (source.gain.factor d p.epsilon *
      (Bq + 1) ^ source.molecule.data.incidence.lineCount)
    G state ≤ (C * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeedB S0.2 d read) ∧ G state ≠ ⊤ := by
  intro R S0 read G C
  let original := ActualODeletionContactReconstruction.prefixContactExpansion
    (output.word.trace leaf.1) input.presentations p.epsilon state
  have initial := covered_speed_gaussian_actual_prefix_unpaid_boundB p hd two f0 finite
    output leaf select noTwo choices orientations schedule theta beta Bq nonnegative alpha Cv q
      ell before highest state
  have endNonnegative : 0 ≤ ∑ edge ∈ source.molecule.data.incidence.endEdges,
      ‖(original.1 edge).2‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have endDecay : ENNReal.ofReal (Real.exp (-(beta / 40) *
      ∑ edge ∈ source.molecule.data.incidence.endEdges, ‖(original.1 edge).2‖ ^ 2)) ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg nonnegative (by norm_num))) endNonnegative
  have energyNonnegative : 0 ≤ ∑ edge ∈ R.data.incidence.bottomEndEdges,
      ‖(read.1 edge).2‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have gammaBound : ENNReal.ofReal (Real.exp (-(beta / 10) *
      ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-gamma *
        ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have scale := mul_le_mul_of_nonneg_right gammaUpper energyNonnegative
    linarith
  have bound : G state ≤ (C * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(read.1 edge).2‖ ^ 2))) /
      ENNReal.ofReal (nativeUnpaidSpeedB S0.2 d read) := by
    apply initial.trans
    apply ENNReal.div_le_div_right
    exact (mul_le_mul' (mul_le_mul' le_rfl endDecay) gammaBound).trans_eq
      (by rw [mul_one])
  refine ⟨bound, ?_⟩
  have tailPositive : 0 < nativeUnpaidSpeedB S0.2 d read :=
    zero_lt_one.trans_le (native_unpaid_speed_oneB S0.2 d read)
  exact ne_top_of_le_ne_top
    (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ne_of_gt (ENNReal.ofReal_pos.mpr tailPositive))) bound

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

/-- The cost of the actual node at prefix `n` (one past the last node). -/
def actualPrefixGaussianStepCostB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma : ℝ) (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ)
    (n : ℕ) : ℝ≥0∞ :=
  if more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length then
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let node := Classical.choose (actual_build_prefix_headB output leaf select noTwo n more)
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
          (actualPrefixSourceEdgeB p output leaf select noTwo n edge))))
    let radius := fun edge : R.data.incidence.Edge =>
      ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
        source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
          (source.molecule.data.incidence.lineOfEdge
            (actualPrefixSourceEdgeB p output leaf select noTwo n edge))
    nodeGaussianCostB R node p.epsilon gamma a b center radius M (|Real.log p.epsilon| ^ Cv)
  else 1

theorem actualPrefixGaussianStepCostB_ne_top
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma : ℝ) (gammaPositive : 0 < gamma)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ) (n : ℕ) :
    actualPrefixGaussianStepCostB p output leaf select noTwo gamma alpha Cv M n ≠ ⊤ := by
  unfold actualPrefixGaussianStepCostB
  split_ifs with more
  · exact nodeGaussianCostB_ne_top _ _ _ _ gammaPositive _ _ _ _ _ _
  · exact ENNReal.one_ne_top

/-- The cost of the actual prefix up to `n`. -/
def actualPrefixGaussianCostB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (Bq gamma : ℝ) (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (Cv M : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (source.gain.factor d p.epsilon *
    (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      ∏ j ∈ Finset.range n, actualPrefixGaussianStepCostB p output leaf select noTwo gamma
        alpha Cv M j

theorem actualPrefixGaussianCostB_ne_top
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (Bq gamma : ℝ) (gammaPositive : 0 < gamma)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ) (n : ℕ) :
    actualPrefixGaussianCostB p output leaf select noTwo Bq gamma alpha Cv M n ≠ ⊤ := by
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ENNReal.prod_ne_top
  intro j _
  exact actualPrefixGaussianStepCostB_ne_top p output leaf select noTwo gamma gammaPositive
    alpha Cv M j

private theorem actualPrefixGaussianCostB_succ
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (Bq gamma : ℝ) (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (Cv M : ℝ) (n : ℕ) :
    actualPrefixGaussianCostB p output leaf select noTwo Bq gamma alpha Cv M (n + 1) =
      actualPrefixGaussianStepCostB p output leaf select noTwo gamma alpha Cv M n *
        actualPrefixGaussianCostB p output leaf select noTwo Bq gamma alpha Cv M n := by
  simp only [actualPrefixGaussianCostB, Finset.prod_range_succ]
  ac_rfl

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

private theorem actualPrefixGaussianCostB_alpha_eq
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (Bq gamma : ℝ) (alpha alpha' : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (Cv M : ℝ) (n : ℕ) :
    actualPrefixGaussianCostB p output leaf select noTwo Bq gamma alpha Cv M n =
      actualPrefixGaussianCostB p output leaf select noTwo Bq gamma alpha' Cv M n := by
  unfold actualPrefixGaussianCostB
  apply congrArg (fun value : ℝ≥0∞ =>
    ENNReal.ofReal (source.gain.factor d p.epsilon *
      (Bq + 1) ^ source.molecule.data.incidence.lineCount) * value)
  apply Finset.prod_congr rfl
  intro j _
  exact actualPrefixGaussianStepCostB_alpha_eq p output leaf select noTwo gamma alpha alpha'
    Cv M j

/-- **The `{33B}` node hypothesis of the extended fold**: at every `{33B}`
node of the actual prefix, a measurable set carrying the support of the SAME
prefix lift of the Gaussian test, on which the node's step kernel, with its
fixed output's epsilon factor, has mass at most `M`. -/
def ThirtyThreeBNodeMass
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ) : Prop :=
  ∀ (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection : Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Atom)
    (leaf33 : TwoSidedLeaf (generalCutOutputData
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false)
      (generalCutOutputData_wellFormed (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection false)),
    Classical.choose (actual_build_prefix_headB output leaf select noTwo n more) =
      ⟨selection, fun free next => .thirtyThreeB selection leaf33 free next⟩ →
    ∃ S : Set (Definition73AllEdgeRealAssociatedVariables d
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence),
      MeasurableSet S ∧
      (∀ scalar parent,
        (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
            orientations schedule theta beta q ell before highest n
            (Or.inl (Nat.lt_of_succ_lt more))).1.lift
          (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output
            leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original)
          scalar parent ≠ 0 → parent ∈ S) ∧
      ∀ free, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
          (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf selection
              false).incidence p.epsilon) *
        leaf33.stepKernel (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full d
          p.epsilon free S ≤ ENNReal.ofReal M

/-- **The extended fold**: the SAME actual weighted prefix current of every
guarded index carries the Gaussian inventory with the literal prefix cost. -/
theorem gaussian_inventory_actual_prefix_costB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ)
    (nodeMass : ThirtyThreeBNodeMass p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq q ell before highest alpha Cv M)
    (n : ℕ)
    (guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0) :
    let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n guard
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    GaussianInventoryAtB packet.1 gamma G
      (actualPrefixGaussianCostB p output leaf select noTwo Bq gamma alpha Cv M n) := by
  intro packet G
  let Q := coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta
  let originalSupport := fun original nonzero =>
    covered_weighted_graph_restored_nonzero_regularB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest original nonzero
  let actualRun := actualPrefixB p output leaf select noTwo choices theta Q originalSupport
  change GaussianInventoryAtB (actualRun n guard).1 gamma G
    (actualPrefixGaussianCostB p output leaf select noTwo Bq gamma alpha Cv M n)
  have allPrefixes : ∀ n bound, GaussianInventoryAtB (actualRun n bound).1 gamma G
      (actualPrefixGaussianCostB p output leaf select noTwo Bq gamma alpha Cv M n) := by
    intro index
    induction index with
    | zero =>
        intro bound
        refine ⟨actualPrefixGaussianCostB_ne_top p output leaf select noTwo Bq gamma
          gammaPositive alpha Cv M 0, ?_⟩
        intro scalar state
        change G state ≤ _
        have initial := (actual_restored_initial_gaussian_inventoryB p hd two f0 finite output
          leaf select noTwo choices orientations schedule theta beta Bq gamma betaPositive.le
            gammaUpper alpha Cv q ell before highest state).1
        rw [(actual_build_prefix_zeroB output leaf select noTwo).2 d state] at initial
        simpa only [actualPrefixGaussianCostB, Finset.range_zero, Finset.prod_empty, mul_one,
          G] using initial
    | succ index previousInventory =>
        intro bound
        have more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length :=
          bound.resolve_right (by omega)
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
        have headInventory : GaussianInventoryAtB head gamma G
            (actualPrefixGaussianCostB p output leaf select noTwo Bq gamma alpha Cv M index) :=
          gaussian_inventory_at_reindexB facts.2.1 previous.1 gamma G
            (actualPrefixGaussianCostB p output leaf select noTwo Bq gamma alpha Cv M index)
              (previousInventory (Or.inl (by omega)))
        have folded := actual_node_gaussian_inventory_at_costB R node next head
          (actualRun (index + 1) (Or.inl more)).1 sameR nodeRead.2.1
            (by omega) p.epsilon gamma p.epsilon_positive gammaPositive G measurableG
              measurableHead (fun scalar state nonzero => (sourceSupport scalar state nonzero).1)
              a b (fun scalar state nonzero => (sourceSupport scalar state nonzero).2)
              center radius boxed (|Real.log p.epsilon| ^ Cv) capped M thirtyThreeBMass
              (actualPrefixGaussianCostB p output leaf select noTwo Bq gamma alpha Cv M index)
                headInventory nodeRead.2.2.2.2
        rw [actualPrefixGaussianCostB_succ]
        simpa only [actualPrefixGaussianStepCostB, dite_eq_left more, R, exposed, node,
          a, b, center, radius] using folded
  exact allPrefixes n guard

/-- The constructed coefficient of one extended word sector: the literal
prefix cost of the terminal index and the terminal bottom box mass. -/
def actualWordSectorGaussianCostB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (Bq gamma Cv M : ℝ) : ℝ≥0∞ :=
  let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let radius := fun edge : R.data.incidence.Edge =>
    ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
      source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdgeB p output leaf select noTwo n edge))
  ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
    (actualPrefixGaussianCostB p output leaf select noTwo Bq gamma (fun _ => 0) Cv M n *
      ∏ edge : R.data.incidence.BottomEnd,
        (volume : Measure (Position d)) (Metric.closedBall 0 (radius edge.1)) *
          gaussianMass gamma d)

theorem actualWordSectorGaussianCostB_ne_top
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (Bq gamma Cv M : ℝ) (gammaPositive : 0 < gamma) :
    actualWordSectorGaussianCostB p output leaf select noTwo Bq gamma Cv M ≠ ⊤ := by
  unfold actualWordSectorGaussianCostB
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ENNReal.mul_ne_top
  · exact actualPrefixGaussianCostB_ne_top p output leaf select noTwo Bq gamma gammaPositive
      (fun _ => 0) Cv M _
  · apply ENNReal.prod_ne_top
    intro edge _
    exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (gaussianMass_ne_top gammaPositive d)

private theorem actual_word_sector_le_constructed_costB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ) :
    ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
        ThirtyThreeBNodeMass p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv M →
        wordPairingB output leaf select noTwo choices schedule input.presentations theta
          (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
            p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
              Cv) ≤ actualWordSectorGaussianCostB p output leaf select noTwo Bq gamma Cv M := by
  let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
  have guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 := by
    dsimp only [n]; omega
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let cost := actualPrefixGaussianCostB p output leaf select noTwo Bq gamma alpha Cv M n
  let center := fun edge : R.data.incidence.Edge => latticePosition (alpha
    (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (source.molecule.data.incidence.lineOfEdge
        (actualPrefixSourceEdgeB p output leaf select noTwo n edge))))
  let radius := fun edge : R.data.incidence.Edge =>
    ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
      source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdgeB p output leaf select noTwo n edge))
  let mass := ∏ edge : R.data.incidence.BottomEnd,
    (volume : Measure (Position d)) (Metric.closedBall (center edge.1) (radius edge.1)) *
      gaussianMass gamma d
  let C := ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
    (cost * mass)
  have finiteCost : cost ≠ ⊤ :=
    actualPrefixGaussianCostB_ne_top p output leaf select noTwo Bq gamma gammaPositive alpha
      Cv M n
  have coefficientSame : C = actualWordSectorGaussianCostB p output leaf select noTwo Bq gamma
      Cv M := by
    dsimp only [C, cost, mass, actualWordSectorGaussianCostB]
    rw [actualPrefixGaussianCostB_alpha_eq p output leaf select noTwo Bq gamma alpha
      (fun _ => 0) Cv M n]
    simp_rw [Measure.addHaar_closedBall_center]
    rfl
  intro choices orientations schedule theta nodeMass
  rw [← coefficientSame]
  let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta q ell before highest n guard
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  have inventory := gaussian_inventory_actual_prefix_costB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive
      gammaUpper q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv M
        nodeMass n guard
  let U := fun state => packet.1.lift (fun _ original => G original) 1 state
  have boxed : ∀ state, U state ≠ 0 →
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius := by
    intro state nonzero
    exact covered_speed_gaussian_actual_prefix_position_boxB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv n guard (fun _ _ => 1)
          1 state (by simpa only [mul_one] using nonzero)
  have density : ∀ state, U state ≤ cost * ENNReal.ofReal (Real.exp (-gamma *
      ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) := by
    intro state
    have inverse : (ENNReal.ofReal
        (nativeUnpaidSpeedB (actualBuildPrefixSpineB output leaf select noTwo n).2 d state))⁻¹ ≤
          1 :=
      ENNReal.inv_le_one.mpr (by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (native_unpaid_speed_oneB (actualBuildPrefixSpineB output leaf select noTwo n).2 d
            state))
    refine (inventory.2 1 state).trans ?_
    rw [div_eq_mul_inv]
    exact (mul_le_mul_right inverse _).trans_eq (mul_one _)
  have normalized := (original_source_box_gaussian_bound R.data R.wf p.epsilon gamma
    gammaPositive cost finiteCost center radius U boxed density).1
  have terminal := covered_speed_gaussian_actual_terminal_integralB p hd two f0 finite
    output leaf select noTwo choices orientations schedule theta beta Bq q ell before highest
      alpha Cv (fun _ _ => 1)
  change unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices (targetFullCore output leaf)
    d p.epsilon theta (fun obs => G obs.2) ≤ C
  have final : unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
      (targetFullCore output leaf) d p.epsilon theta (fun obs => G obs.2 * 1) ≤ C := by
    rw [terminal]
    simpa only [mul_one, U, C, mass] using normalized
  simpa only [mul_one] using final

/-- **One constructed coefficient precedes ALL original lattice labels,
choices, orientations, schedules and angles** for the extended word sector,
given the `{33B}` node masses for all of them. -/
theorem covered_speed_gaussian_actual_word_sector_uniform_lattice_boundB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (Cv M : ℝ)
    (nodeMass : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      ThirtyThreeBNodeMass p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq q ell before highest alpha Cv M) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
        wordPairingB output leaf select noTwo choices schedule input.presentations theta
          (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
            p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
              Cv) ≤ C := by
  refine ⟨actualWordSectorGaussianCostB p output leaf select noTwo Bq gamma Cv M,
    actualWordSectorGaussianCostB_ne_top p output leaf select noTwo Bq gamma Cv M
      gammaPositive, ?_⟩
  intro alpha choices orientations schedule theta
  exact actual_word_sector_le_constructed_costB p hd two f0 finite output leaf select noTwo
    tau_same beta betaPositive gamma gammaPositive gammaUpper q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv M choices orientations schedule theta
        (nodeMass alpha choices orientations schedule theta)

end Fold

end

end Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEventB
