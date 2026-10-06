module

public import Boltzmann.Estimates.Section92ActualEventFoldB

/-!
# The extended word sector for any per-node cost

Locked arXiv:2408.07818v3, (9.75)–(9.80) (printed pp. 88–89), with the local
bounds (9.78) of Propositions 9.1–9.3 (pp. 76–82).

The fold with per-node costs (`Section92ActualEventFoldB`) carries the Gaussian
inventory of the SAME actual weighted prefix current through every node that
has a node transfer. This module closes the extended word sector for an
ARBITRARY per-node cost function: the actual masked restored source starts the
inventory (`actual_restored_initial_gaussian_inventoryB`), the node transfers
fold it to the terminal index, and the terminal source box with the terminal
identity bounds the second (9.75) word pairing of the extended sector test.

* `eventSectorCostB … cost`: the explicit constant, the terminal epsilon
  factor times the restored source constant
  `ofReal (gain · (Bq + 1) ^ lineCount)` times the node costs
  `∏ j < N, cost j` of the actual prefix up to its terminal index `N`, times
  the terminal bottom box Gaussian masses (the box mass of a lattice cell does
  not depend on its center); `eventSectorCostB_ne_top`: it is finite for
  finite node costs.
* `actual_word_sector_le_event_costB`: for ONE cost function whose node
  transfers hold at every original lattice label, choice, orientation,
  schedule and angle, the word pairing of the extended sector test is at most
  `eventSectorCostB … cost` at all of them. The constant is built before all
  of them because the cost function is.
* `actualWordSectorGaussianCostB_eq_eventSectorCostB` and
  `actual_prefix_literal_transferB`: the literal node costs of the extended
  fold, read at the label-free center, are an instance (a node transfer at
  every lattice label).

## The Gaussian parameter

`gamma` in this module is the fold's inventory parameter: the weight
`exp (-γ · bottom energy)` carried through the actual prefix. The restored
source needs only `0 < γ ≤ β / 10`. It is NOT the parameter of Proposition
9.8 (`|log ε|⁻¹ ≤ γ ≤ 1`, p. 90) that pays the full speed product and the
clocks: that payment has already been made pointwise when the extended sector
test `sectorSpeedGaussianTestB` is formed, and the test does not read any
Gaussian parameter. The fold may therefore run at `γ = γ₀ · |log ε| ^ (-2 Cv)`,
where a `{33B}` node's debt `exp (γ · 2 · cap²)` (`cap = |log ε| ^ Cv`) is the
constant `exp (2 γ₀)` and every Gaussian mass `gaussianMass γ d = (π / γ) ^ (d / 2)`
is `(π / γ₀) ^ (d / 2) · |log ε| ^ (Cv · d)`.

Nonclaims: no node transfer is produced here (in particular no event transfer
of the (9.78) gains, and no `{33B}` node mass); no rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualEventSectorB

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
open Section92ActualEventFoldB
open scoped ENNReal

noncomputable section

/-! ## The source box Gaussian bound -/

section OriginalBottomMass

attribute [local instance] Fintype.ofFinite

-- copy of the private original_bottom_box_gaussian_mass in
-- Section92ActualCanonicalCThreeNativeEventB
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
-- Section92ActualCanonicalCThreeNativeEventB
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

/-! ## The literal node costs at the label-free center -/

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

-- copy of the private actualPrefixGaussianStepCostB_alpha_eq in
-- Section92ActualCanonicalCThreeNativeEventB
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

/-! ## The word sector of a per-node cost function -/

section Sector

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **The explicit word-sector constant of a per-node cost function**: the
terminal epsilon factor, times the restored source constant
`ofReal (gain · (Bq + 1) ^ lineCount)` and the node costs `∏ j < N, cost j` of
the actual prefix up to its terminal index `N`, times the terminal bottom box
Gaussian masses. The box radius is the original line tube radius at the cap
`|log ε| ^ Cv`; the box is centered at `0` because its mass does not depend on
the lattice cell. `gamma` is the fold's Gaussian parameter. -/
def eventSectorCostB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (Bq gamma Cv : ℝ) (cost : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let radius := fun edge : R.data.incidence.Edge =>
    ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
      source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdgeB p output leaf select noTwo n edge))
  ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
    ((ENNReal.ofReal (source.gain.factor d p.epsilon *
        (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
      ∏ j ∈ Finset.range n, cost j) *
      ∏ edge : R.data.incidence.BottomEnd,
        (volume : Measure (Position d)) (Metric.closedBall 0 (radius edge.1)) *
          gaussianMass gamma d)

/-- The word-sector constant of finite node costs is finite. -/
theorem eventSectorCostB_ne_top
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (Bq gamma Cv : ℝ) (gammaPositive : 0 < gamma)
    (cost : ℕ → ℝ≥0∞) (finiteCost : ∀ j, cost j ≠ ⊤) :
    eventSectorCostB p output leaf select noTwo Bq gamma Cv cost ≠ ⊤ := by
  unfold eventSectorCostB
  apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  apply ENNReal.mul_ne_top
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.prod_ne_top fun j _ => finiteCost j)
  · apply ENNReal.prod_ne_top
    intro edge _
    exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (gaussianMass_ne_top gammaPositive d)

/-- The constructed coefficient of the extended fold is the word-sector
constant of its literal node costs, read at the label-free center. -/
theorem actualWordSectorGaussianCostB_eq_eventSectorCostB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (Bq gamma Cv M : ℝ) :
    actualWordSectorGaussianCostB p output leaf select noTwo Bq gamma Cv M =
      eventSectorCostB p output leaf select noTwo Bq gamma Cv
        (actualPrefixGaussianStepCostB p output leaf select noTwo gamma (fun _ => 0) Cv M) :=
  rfl

/-- **The literal node cost at the label-free center is a node transfer at
every lattice label**, given the `{33B}` node masses at that label. The cost
does not read the label: a box mass does not depend on its center. -/
theorem actual_prefix_literal_transferB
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
      (actualPrefixGaussianStepCostB p output leaf select noTwo gamma (fun _ => 0) Cv M index) := by
  rw [actualPrefixGaussianStepCostB_alpha_eq p output leaf select noTwo gamma (fun _ => 0) alpha
    Cv M index]
  exact actual_prefix_default_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv M nodeMass index more

/-- **The extended word sector for any per-node cost.** One cost function
`cost` with finite values whose node transfers hold at EVERY original lattice
label, choice, orientation, schedule and angle bounds the second (9.75) word
pairing of the extended sector test at all of them by the ONE explicit
constant `eventSectorCostB … cost`.

`gamma` is the fold's Gaussian parameter (`0 < γ ≤ β / 10`, the restored
source's budget), not the clock-payment parameter of Proposition 9.8: the
sector test `sectorSpeedGaussianTestB` reads no Gaussian parameter. -/
theorem actual_word_sector_le_event_costB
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
    (Cv : ℝ) (cost : ℕ → ℝ≥0∞) (finiteCost : ∀ j, cost j ≠ ⊤)
    (transfer : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
      (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv n more (cost n)) :
    ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      wordPairingB output leaf select noTwo choices schedule input.presentations theta
        (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
          p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
            Cv) ≤ eventSectorCostB p output leaf select noTwo Bq gamma Cv cost := by
  intro alpha choices orientations schedule theta
  let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
  have guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 := by
    dsimp only [n]; omega
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let C₀ := ENNReal.ofReal (source.gain.factor d p.epsilon *
    (Bq + 1) ^ source.molecule.data.incidence.lineCount)
  let total := C₀ * ∏ j ∈ Finset.range n, cost j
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
    (total * mass)
  have finiteTotal : total ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.prod_ne_top fun j _ => finiteCost j)
  have coefficientSame : C = eventSectorCostB p output leaf select noTwo Bq gamma Cv cost := by
    dsimp only [C, total, C₀, mass, eventSectorCostB]
    simp_rw [Measure.addHaar_closedBall_center]
    rfl
  rw [← coefficientSame]
  let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta q ell before highest n guard
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  -- The actual masked restored source starts the fold with the source constant.
  have initial : GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta beta q ell before highest 0
      (Or.inr rfl)).1 gamma G C₀ := by
    refine ⟨ENNReal.ofReal_ne_top, ?_⟩
    intro scalar state
    change G state ≤ _
    have restored := (actual_restored_initial_gaussian_inventoryB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta beta Bq gamma betaPositive.le
        gammaUpper alpha Cv q ell before highest state).1
    rw [(actual_build_prefix_zeroB output leaf select noTwo).2 d state] at restored
    simpa only [G, C₀] using restored
  -- The node transfers fold it to the terminal index.
  have inventory := gaussian_inventory_of_node_transfersB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv cost
      (transfer alpha choices orientations schedule theta) C₀ initial n guard
  let U := fun state => packet.1.lift (fun _ original => G original) 1 state
  have boxed : ∀ state, U state ≠ 0 →
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius := by
    intro state nonzero
    exact covered_speed_gaussian_actual_prefix_position_boxB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv n guard (fun _ _ => 1)
          1 state (by simpa only [mul_one] using nonzero)
  have density : ∀ state, U state ≤ total * ENNReal.ofReal (Real.exp (-gamma *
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
  -- The terminal source box and the terminal identity.
  have normalized := (original_source_box_gaussian_bound R.data R.wf p.epsilon gamma
    gammaPositive total finiteTotal center radius U boxed density).1
  have terminal := covered_speed_gaussian_actual_terminal_integralB p hd two f0 finite
    output leaf select noTwo choices orientations schedule theta beta Bq q ell before highest
      alpha Cv (fun _ _ => 1)
  change unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
    (targetFullCore output leaf) d p.epsilon theta (fun obs => G obs.2) ≤ C
  have final : unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
      (targetFullCore output leaf) d p.epsilon theta (fun obs => G obs.2 * 1) ≤ C := by
    rw [terminal]
    simpa only [mul_one, U, C, mass] using normalized
  simpa only [mul_one] using final

end Sector

end

end Boltzmann.Estimates.Section92ActualEventSectorB
