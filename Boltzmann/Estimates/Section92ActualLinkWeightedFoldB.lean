module

public import Boltzmann.Estimates.Section92ActualEventTransfersB
public import Boltzmann.Estimates.Section92ActualEventSectorB
public import Boltzmann.Estimates.Section92ActualLinkMajorantB

/-!
# The weighted extended fold and the initial-link split at a kept node

Locked arXiv:2408.07818v3: the initial-link factor (3.9) (printed p. 33),
Definition 9.4(3a), (3e) (pp. 83–84), Proposition 9.2(3)–(4) (p. 77), the
fold (9.74)–(9.80) and the remark before (9.78) (pp. 88–89): "in the initial
link case corresponding to Proposition 9.2 (3)–(4), we should extract the
indicator function `1_{e₁∼in e₂}` from `1_L^ε` and bound `I_{M_j} ∘ 1_{e₁∼in e₂}`
instead."

The extended fold (`Section92ActualEventFoldB`) carries the Gaussian
inventory of ONE test, the Gaussian payment `G₀ = coveredSpeedGaussianGraphRestoredTestB`,
whose (9.75) source majorant no longer contains the link factor. To pay an
initial-link gain at the node where the linked component is integrated, the
fold must carry the inventory of `G₀ · H n`, where the weight `H n` keeps the
link factors (majorants) of the links already consumed at the nodes before
`n`. This module provides that weighted fold and the split of one link factor
at its node.

* `PrefixNodeWeightedTransferB … H H' n more c`: the inventory of `G₀ · H` at
  `n` with any finite constant `C` gives the inventory of `G₀ · H'` at `n + 1`
  with `c * C`; `gaussian_inventory_of_weighted_transfersB` folds weighted
  transfers from an initial inventory.
* `actual_prefix_lift_pull_outB`: the prefix lift of `G₀ · (π ∘ read_n) · H`
  is `π(s) ·` the prefix lift of `G₀ · H` at the prefix state `s`, for every
  finite `π` on the prefix states (the joint readback of the SAME current and
  its finite-scalar law). A factor that depends only on variables still present
  at the prefix (`actualBuildPrefixStateB`) leaves the inner integrals.
* `actual_prefix_weighted_transfer_of_node_stepB`: the setup of a weighted node
  transfer from any node-level step that is generic in its test (all the
  published node steps are); the weighted test is dominated by `G₀`
  (`weight ≤ 1`), so every support statement of the unweighted lift applies.
  Instances: the literal default cost (`actual_prefix_weighted_default_transferB`),
  the kept `{3}` window, `TimesNear`, constant and near windows, and the
  isolated event (`actual_prefix_weighted_kept_three_window_transferB`, …,
  `actual_prefix_weighted_isolated_event_transferB`).
* `kept_node_split_liftB`, `gaussian_inventory_at_of_splitB`: a parent bound
  `lift F ≤ lift F₁ + a · lift F₂` passes through a kept node (the node is a
  kernel integral, additive in its integrand), and two inventories combine.
* **`actual_prefix_link_split_transferB`**: at a kept node, a weight
  `π ∘ read_n` with `π ≤ ρ + a` (`ρ` the near indicator, `a = ε^υ`) is consumed
  with cost `c_near + a · c_default`, from a near-event transfer of the test
  `G₀ · H · (ρ ∘ read_n)` (cost `c_near`) and the default transfer of
  `G₀ · H` (cost `c_default`). This is `‖I_{M_j} ∘ 1_{e₁∼in e₂}‖ ≤
  ‖I_{M_j}(1_near ·)‖ + ε^υ ‖I_{M_j}‖`.
* `edgeLinkMajorantB`, `edgeLinkNearB`: the link majorant and the near
  indicator of two edges; `actual_prefix_link_majorant_split_transferB`: the
  split for the majorant of two prefix edges (in the target: of their original
  edges, `edgeLinkMajorantB_prefix_read`), cost `c_near + ε^υ · c_default`.
* `assignedLinkWeightB`: the weight of the links assigned to nodes before `n`
  (one at `0`, gains one factor at the node of exactly one link, the full
  product at the terminal index).
* `actual_word_sector_le_weighted_event_costB`: the weighted fold closes the
  extended word sector of `G₀ · H N` with the same explicit constant
  `eventSectorCostB … cost` as the unweighted sector.

The weighted source, i.e. the (9.75) payment keeping the link majorants, is
`Section92ActualLinkWeightedPaymentB`; the outer integral from the weighted
sector bound is `Section92ActualLinkWeightedOuterB`.

## Nonclaims

No near-event mass is proved here (the near part of a kept `{3}` node is the
position event of Proposition 9.2(1), the near part of an isolated `{4}` node
the event of `Section92ActualIsolatedGoodEventMass`), and no link of a leaf is
assigned to a node. No (9.78) product, (9.54) absorption or Proposition 9.7 is
asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualLinkWeightedFoldB

open Classical MeasureTheory ProbabilityTheory Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.Statistical Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB CoSpineBOn TwoSidedLeaf ChoicesB AnglesB
  OrientationsB)
open GeneralCutRawStateRecovery
open Section92ActualWordBuildPrefixB Section92ActualCanonicalPrefixJointB
open Section92ActualOriginalPrefixTransitionReadbackB Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalPrefixJointB2 Section92ActualSelectedAtomsB
open Section92ActualWordPairingB Section92ActualCanonicalCThreeNativeEventB
open Section92ActualEventFoldB Section92ActualPrefixRestrictionSupportB
open Section92ActualEventTransfersB Section92ActualEventSectorB Section92ActualLinkMajorantB
open scoped ENNReal

noncomputable section

/-! ## Inventories of a split test -/

section Split

variable {target : MoleculeData} {dimension : ℕ}

/-- **Two inventories combine along a split.** If the lift of `F` is at most
the lift of `F₁` plus `a` times the lift of `F₂` at every state, inventories of
`F₁` and `F₂` with constants `C₁`, `C₂` give the inventory of `F` with
`C₁ + a * C₂`. -/
theorem gaussian_inventory_at_of_splitB {R : FreeRemainder target}
    {spine : CoSpineBOn R.data R.wf} (current : CPSAtB dimension R spine) (gamma : ℝ)
    (F F₁ F₂ : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (a C₁ C₂ : ℝ≥0∞) (finiteA : a ≠ ⊤)
    (split : ∀ scalar state, current.lift (fun _ original => F original) scalar state ≤
      current.lift (fun _ original => F₁ original) scalar state +
        a * current.lift (fun _ original => F₂ original) scalar state)
    (first : GaussianInventoryAtB current gamma F₁ C₁)
    (second : GaussianInventoryAtB current gamma F₂ C₂) :
    GaussianInventoryAtB current gamma F (C₁ + a * C₂) := by
  refine ⟨ENNReal.add_ne_top.mpr ⟨first.1, ENNReal.mul_ne_top finiteA second.1⟩, ?_⟩
  intro scalar state
  calc current.lift (fun _ original => F original) scalar state
      ≤ current.lift (fun _ original => F₁ original) scalar state +
          a * current.lift (fun _ original => F₂ original) scalar state := split scalar state
    _ ≤ (C₁ * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) /
          ENNReal.ofReal (nativeUnpaidSpeedB spine.2 dimension state) +
        a * ((C₂ * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) /
          ENNReal.ofReal (nativeUnpaidSpeedB spine.2 dimension state)) :=
        add_le_add (first.2 scalar state) (mul_le_mul_right (second.2 scalar state) a)
    _ = ((C₁ + a * C₂) * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2))) /
          ENNReal.ofReal (nativeUnpaidSpeedB spine.2 dimension state) := by
        simp only [div_eq_mul_inv]
        ring

private theorem split_transportB {R R' : FreeRemainder target}
    {spine : CoSpineBOn R.data R.wf} {spine' : CoSpineBOn R'.data R'.wf}
    {current : CPSAtB dimension R spine} {current' : CPSAtB dimension R' spine'}
    (sameR : R = R') (sameSpine : HEq spine spine') (same : HEq current current')
    (F F₁ F₂ : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (a : ℝ≥0∞)
    (bound : ∀ scalar state, current.lift (fun _ original => F original) scalar state ≤
      current.lift (fun _ original => F₁ original) scalar state +
        a * current.lift (fun _ original => F₂ original) scalar state) :
    ∀ scalar state, current'.lift (fun _ original => F original) scalar state ≤
      current'.lift (fun _ original => F₁ original) scalar state +
        a * current'.lift (fun _ original => F₂ original) scalar state := by
  cases sameR
  cases (eq_of_heq sameSpine)
  cases (eq_of_heq same)
  exact bound

/-- **A split of the parent lift passes through a kept node.** The kept node
integrates the parent against its step kernel at the free state, with the
fixed output's epsilon factor; the integral is monotone and additive in its
integrand (the first part is measurable by joint measurability). -/
theorem kept_node_split_liftB (R : FreeRemainder target) (node : PeelNodeB R.data R.wf)
    (next : CoSpineBOn (R.peel node.selection).data (R.peel node.selection).wf)
    (current : CPSAtB dimension R
      ⟨.cut node.selection next.1 (.leaf _ _), node.node next.1 next.2⟩)
    {afterR : FreeRemainder target} {afterSpine : CoSpineBOn afterR.data afterR.wf}
    (after : CPSAtB dimension afterR afterSpine)
    (sameR : afterR = R.peel node.selection) (sameNext : HEq next afterSpine)
    (selection : Finset R.data.incidence.Atom) (step : KeptStep R.data R.wf selection)
    (nodeEq : node = PeelNodeB.ofKept selection step) (epsilon : ℝ)
    (F F₁ F₂ : Definition73AllEdgeRealAssociatedVariables dimension target.incidence → ℝ≥0∞)
    (measurableFirst : Measurable F₁) (measurableCurrent : current.JointMeasurable)
    (a : ℝ≥0∞) (finiteA : a ≠ ⊤)
    (split : ∀ scalar parent, current.lift (fun _ original => F original) scalar parent ≤
      current.lift (fun _ original => F₁ original) scalar parent +
        a * current.lift (fun _ original => F₂ original) scalar parent)
    (readback : AfterActualNodeReadbackB R node next epsilon current after) :
    ∀ scalar state, after.lift (fun _ original => F original) scalar state ≤
      after.lift (fun _ original => F₁ original) scalar state +
        a * after.lift (fun _ original => F₂ original) scalar state := by
  subst nodeEq
  have afterRead := kept_after_heq_of_readbackB R _ _ next current after epsilon readback
  have bound : ∀ scalar state,
      (current.afterKept R selection step next epsilon).lift (fun _ original => F original)
          scalar state ≤
        (current.afterKept R selection step next epsilon).lift (fun _ original => F₁ original)
            scalar state +
          a * (current.afterKept R selection step next epsilon).lift
            (fun _ original => F₂ original) scalar state := by
    intro scalar state
    let c := ENNReal.ofReal (definition73AssociatedEpsilonFactor dimension
      (generalCutOutputData R.data R.wf selection false).incidence epsilon)
    let K := step.kernel R.full dimension epsilon state
    have measurableOne : Measurable (fun parent =>
        current.lift (fun _ original => F₁ original) scalar parent) :=
      (measurableCurrent (fun _ original => F₁ original)
        (measurableFirst.comp measurable_snd)).comp (measurable_const.prodMk measurable_id)
    change c * ∫⁻ parent, current.lift (fun _ original => F original) scalar parent ∂K ≤
      c * ∫⁻ parent, current.lift (fun _ original => F₁ original) scalar parent ∂K +
        a * (c * ∫⁻ parent, current.lift (fun _ original => F₂ original) scalar parent ∂K)
    calc c * ∫⁻ parent, current.lift (fun _ original => F original) scalar parent ∂K
        ≤ c * ∫⁻ parent, (current.lift (fun _ original => F₁ original) scalar parent +
            a * current.lift (fun _ original => F₂ original) scalar parent) ∂K :=
          mul_le_mul_right (lintegral_mono (split scalar)) c
      _ = c * (∫⁻ parent, current.lift (fun _ original => F₁ original) scalar parent ∂K +
            a * ∫⁻ parent, current.lift (fun _ original => F₂ original) scalar parent ∂K) := by
          rw [lintegral_add_left measurableOne, lintegral_const_mul' a _ finiteA]
      _ = c * ∫⁻ parent, current.lift (fun _ original => F₁ original) scalar parent ∂K +
            a * (c * ∫⁻ parent, current.lift (fun _ original => F₂ original) scalar parent ∂K) := by
          ring
  exact split_transportB sameR.symm sameNext afterRead.symm F F₁ F₂ a bound

end Split

/-! ## The terminal source box -/

section OriginalBottomMass

attribute [local instance] Fintype.ofFinite

-- copy of the private original_bottom_box_gaussian_mass in Section92ActualEventSectorB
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

-- copy of the private original_source_box_gaussian_bound in Section92ActualEventSectorB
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

/-! ## The link majorant of two edges -/

section EdgeMajorant

variable {d : ℕ}

/-- The link majorant of the separation of two edges of an all-edge state: the
factor contributed by a link whose two bottom ends carry the phases of `e` and
`e'`. -/
def edgeLinkMajorantB (d : ℕ) (epsilon : ℝ) {M : RawIncidence} (e e' : M.Edge)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  ENNReal.ofReal (linkMajorant d epsilon (dist (state.1 e).1 (state.1 e').1))

/-- Definition 9.4's near event `|x_e − x_e'| ≤ ε^(1-υ)` of two edges, as an
indicator. -/
def edgeLinkNearB (d : ℕ) (epsilon : ℝ) {M : RawIncidence} (e e' : M.Edge)
    (state : Definition73AllEdgeRealAssociatedVariables d M) : ℝ≥0∞ :=
  (Set.Iic (RawIncidence.nearThreshold d epsilon)).indicator 1 (dist (state.1 e).1 (state.1 e').1)

theorem edgeLinkMajorantB_ne_top (epsilon : ℝ) {M : RawIncidence} (e e' : M.Edge)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    edgeLinkMajorantB d epsilon e e' state ≠ ⊤ :=
  ENNReal.ofReal_ne_top

theorem edgeLinkMajorantB_le_one {epsilon : ℝ} (positive : 0 < epsilon) (small : epsilon ≤ 1)
    {M : RawIncidence} (e e' : M.Edge) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    edgeLinkMajorantB d epsilon e e' state ≤ 1 := by
  unfold edgeLinkMajorantB
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (linkMajorant_le_one positive small _)

theorem edgeLinkNearB_le_one (epsilon : ℝ) {M : RawIncidence} (e e' : M.Edge)
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    edgeLinkNearB d epsilon e e' state ≤ 1 := by
  unfold edgeLinkNearB
  by_cases near : dist (state.1 e).1 (state.1 e').1 ∈ Set.Iic (RawIncidence.nearThreshold d epsilon)
  · rw [Set.indicator_of_mem near]
    exact le_rfl
  · rw [Set.indicator_of_notMem near]
    exact zero_le_one

/-- The near/far split of the majorant of two edges. -/
theorem edgeLinkMajorantB_le_near_add_far {epsilon : ℝ} (positive : 0 < epsilon)
    {M : RawIncidence} (e e' : M.Edge) (state : Definition73AllEdgeRealAssociatedVariables d M) :
    edgeLinkMajorantB d epsilon e e' state ≤
      edgeLinkNearB d epsilon e e' state + ENNReal.ofReal (RawIncidence.farThreshold d epsilon) :=
  ofReal_linkMajorant_le_near_add_far positive _

private theorem measurable_edge_distance {M : RawIncidence} (e e' : M.Edge) :
    Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      dist (state.1 e).1 (state.1 e').1) :=
  Continuous.measurable (by fun_prop)

theorem measurable_edgeLinkMajorantB (epsilon : ℝ) {M : RawIncidence} (e e' : M.Edge) :
    Measurable (edgeLinkMajorantB d epsilon e e') :=
  ENNReal.measurable_ofReal.comp ((measurable_linkMajorant d epsilon).comp
    (measurable_edge_distance e e'))

theorem measurable_edgeLinkNearB (epsilon : ℝ) {M : RawIncidence} (e e' : M.Edge) :
    Measurable (edgeLinkNearB d epsilon e e') :=
  (measurable_one.indicator measurableSet_Iic).comp (measurable_edge_distance e e')

end EdgeMajorant

/-! ## The weights of an assignment of links to nodes -/

section Assignment

variable {ι X : Type*}

/-- **The weight of the links consumed before `n`**: for a finite set `A` of
links, each assigned to the node `node l` where it is consumed, the product of
the factors `factor l` of the links with `node l < n`. The weighted fold runs
from `assignedLinkWeightB … 0 = 1` to the full product at the terminal index;
at the node of exactly one link it gains that link's factor (a link split), at
any other node it is unchanged. -/
def assignedLinkWeightB (A : Finset ι) (node : ι → ℕ) (factor : ι → X → ℝ≥0∞) (n : ℕ)
    (x : X) : ℝ≥0∞ :=
  ∏ l ∈ A.filter (fun l => node l < n), factor l x

theorem assignedLinkWeightB_zero (A : Finset ι) (node : ι → ℕ) (factor : ι → X → ℝ≥0∞)
    (x : X) : assignedLinkWeightB A node factor 0 x = 1 := by
  unfold assignedLinkWeightB
  rw [Finset.filter_false_of_mem (fun l _ => Nat.not_lt_zero (node l)), Finset.prod_empty]

theorem assignedLinkWeightB_succ_of_none (A : Finset ι) (node : ι → ℕ)
    (factor : ι → X → ℝ≥0∞) (n : ℕ) (none : ∀ l ∈ A, node l ≠ n) :
    assignedLinkWeightB A node factor (n + 1) = assignedLinkWeightB A node factor n := by
  funext x
  unfold assignedLinkWeightB
  congr 1
  ext l
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨member, before⟩
    exact ⟨member, lt_of_le_of_ne (Nat.lt_succ_iff.mp before) (none l member)⟩
  · rintro ⟨member, before⟩
    exact ⟨member, Nat.lt_succ_of_lt before⟩

theorem assignedLinkWeightB_succ_of_unique (A : Finset ι) (node : ι → ℕ)
    (factor : ι → X → ℝ≥0∞) (n : ℕ) (consumed : ι) (member : consumed ∈ A)
    (atNode : node consumed = n) (unique : ∀ l ∈ A, node l = n → l = consumed) :
    assignedLinkWeightB A node factor (n + 1) =
      fun x => assignedLinkWeightB A node factor n x * factor consumed x := by
  funext x
  unfold assignedLinkWeightB
  have split : A.filter (fun l => node l < n + 1) =
      insert consumed (A.filter (fun l => node l < n)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨inA, before⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp before with earlier | equal
      · exact Or.inr ⟨inA, earlier⟩
      · exact Or.inl (unique l inA equal)
    · rintro (same | ⟨inA, earlier⟩)
      · subst same
        exact ⟨member, atNode ▸ Nat.lt_succ_self _⟩
      · exact ⟨inA, Nat.lt_succ_of_lt earlier⟩
  have fresh : consumed ∉ A.filter (fun l => node l < n) := by
    simp only [Finset.mem_filter, atNode, lt_irrefl, and_false, not_false_eq_true]
  rw [split, Finset.prod_insert fresh, mul_comm]

theorem assignedLinkWeightB_of_all_before (A : Finset ι) (node : ι → ℕ)
    (factor : ι → X → ℝ≥0∞) (N : ℕ) (all : ∀ l ∈ A, node l < N) (x : X) :
    assignedLinkWeightB A node factor N x = ∏ l ∈ A, factor l x := by
  unfold assignedLinkWeightB
  rw [Finset.filter_true_of_mem all]

theorem assignedLinkWeightB_le_one (A : Finset ι) (node : ι → ℕ) (factor : ι → X → ℝ≥0∞)
    (factorOne : ∀ l x, factor l x ≤ 1) (n : ℕ) (x : X) :
    assignedLinkWeightB A node factor n x ≤ 1 :=
  Finset.prod_le_one fun l _ => factorOne l x

theorem measurable_assignedLinkWeightB [MeasurableSpace X] (A : Finset ι) (node : ι → ℕ)
    (factor : ι → X → ℝ≥0∞) (measurableFactor : ∀ l, Measurable (factor l)) (n : ℕ) :
    Measurable (assignedLinkWeightB A node factor n) :=
  Finset.measurable_prod _ fun l _ => measurableFactor l

end Assignment

/-! ## The weighted fold -/

section Fold

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A weighted node transfer of the actual extended prefix** at index `n`
with cost `c`: the inventory of the Gaussian test times the weight `H` at `n`,
with any finite constant `C`, gives the inventory of the Gaussian test times
the weight `H'` at `n + 1` with constant `c * C`. With `H = H' = 1` it is
`PrefixNodeTransferB` (`prefixNodeWeightedTransferB_one`). -/
def PrefixNodeWeightedTransferB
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
    (H H' : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞)
    (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (c : ℝ≥0∞) : Prop :=
  ∀ C : ℝ≥0∞,
    GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta q ell before highest n
        (Or.inl (Nat.lt_of_succ_lt more))).1 gamma
      (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original * H original)
      C →
    GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output leaf select
        noTwo choices orientations schedule theta beta q ell before highest (n + 1)
        (Or.inl more)).1 gamma
      (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original * H' original)
      (c * C)

/-- An unweighted node transfer is the weighted transfer of the unit weight. -/
theorem prefixNodeWeightedTransferB_one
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
    (c : ℝ≥0∞)
    (transfer : PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices
      orientations schedule theta beta Bq gamma q ell before highest alpha Cv n more c) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv (fun _ => 1) (fun _ => 1) n
      more c := by
  intro C inventory
  simp only [mul_one] at inventory ⊢
  exact transfer C inventory

/-- **The weighted fold.** Weighted node transfers from the weight `weight j`
to `weight (j + 1)` with costs `cost j` fold an initial inventory of the
weighted test with constant `C₀` to the inventory of the test weighted by
`weight n` at every guarded index, with constant `C₀ * ∏ j < n, cost j`. -/
theorem gaussian_inventory_of_weighted_transfersB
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
    (weight : ℕ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (cost : ℕ → ℝ≥0∞)
    (transfer : ∀ n (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv (weight n) (weight (n + 1)) n
        more (cost n))
    (C₀ : ℝ≥0∞)
    (initial : GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta q ell before highest 0
        (Or.inr rfl)).1 gamma
      (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original *
          weight 0 original) C₀) :
    ∀ (n : ℕ) (guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0),
      GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output leaf select
          noTwo choices orientations schedule theta beta q ell before highest n guard).1 gamma
        (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
          select noTwo choices orientations schedule theta beta Bq alpha Cv original *
            weight n original)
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

/-! ## The pull-out of a factor read at the prefix -/

/-- **The pull-out.** On the SAME actual prefix current at `n`, a finite factor
`π` of the prefix state, composed with the prefix reader, leaves the lift:
`lift (G₀ · (π ∘ read_n) · H) (s) = π s · lift (G₀ · H) (s)`. This is the joint
readback of the current (the inner integrals keep the prefix state) and its
finite-scalar law; `π` may depend on every variable still present at the
prefix. -/
theorem actual_prefix_lift_pull_outB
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
    (factor : Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence → ℝ≥0∞)
    (finiteFactor : ∀ state, factor state ≠ ⊤)
    (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (scalar : ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence) :
    (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta q ell before highest n bound).1.lift
      (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original *
          (factor (actualBuildPrefixStateB output leaf select noTwo n d original) * H b original))
      scalar state =
    factor state * (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta q ell before highest n bound).1.lift
      (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original * H b original)
      scalar state := by
  let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta q ell before highest n bound
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  have joint := (covered_speed_gaussian_same_lift_jointB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv n packet.1.lift packet.2.joint).2
  have read := joint (fun b current original => factor current * H b original) scalar state
  change packet.1.lift (fun b original => G original *
      (factor (actualBuildPrefixStateB output leaf select noTwo n d original) * H b original))
      scalar state = factor state * packet.1.lift (fun b original => G original * H b original)
        scalar state
  rw [read]
  have reorder : (fun b original => G original * (factor state * H b original)) =
      (fun b original => factor state * (G original * H b original)) := by
    funext b original
    ring
  rw [reorder]
  exact packet.2.finite_mul (factor state) (finiteFactor state) _ scalar state

/-- A factor read at the prefix bounds the support of the weighted lift: where
the lift of `G₀ · (π ∘ read_n) · H` does not vanish, `π` does not vanish. -/
theorem actual_prefix_lift_factor_ne_zeroB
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
    (factor : Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence → ℝ≥0∞)
    (finiteFactor : ∀ state, factor state ≠ ⊤)
    (H : ℝ≥0∞ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (scalar : ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence)
    (nonzero : (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta q ell before highest n bound).1.lift
      (fun b original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original *
          (factor (actualBuildPrefixStateB output leaf select noTwo n d original) * H b original))
      scalar state ≠ 0) :
    factor state ≠ 0 := by
  rw [actual_prefix_lift_pull_outB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive q ell before highest T horizon Bq
      BqNonnegative solutionBound alpha Cv n bound factor finiteFactor H scalar state] at nonzero
  exact left_ne_zero_of_mul nonzero

/-- A weight at most one keeps the support of the unweighted lift. -/
theorem actual_prefix_weighted_lift_ne_zeroB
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
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (weightOne : ∀ original, H original ≤ 1)
    (scalar : ℝ≥0∞)
    (state : Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence)
    (nonzero : (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta q ell before highest n bound).1.lift
      (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original * H original)
      scalar state ≠ 0) :
    actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq q ell before highest alpha Cv n bound scalar state ≠ 0 := by
  intro zero
  apply nonzero
  have dominated := (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta q ell before highest n bound).2.mono
      (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original * H original)
      (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
        select noTwo choices orientations schedule theta beta Bq alpha Cv original)
      (fun _ original => mul_le_of_le_one_right' (weightOne original)) scalar state
  exact le_antisymm (dominated.trans_eq zero) bot_le

/-! ## Weighted node transfers from node-level steps -/

/-- **A weighted node transfer from a step at the actual node.** The setup of
`actual_prefix_transfer_of_node_stepB` for the weighted test `G₀ · H`, with a
measurable weight `H ≤ 1`: the previous inventory, the head (the SAME prefix
current reindexed to the node's spine), its measurability and regular support,
the domination of the weighted lift by the unweighted one, and the node
readback. A node-level step for the weighted test with cost `c` at the actual
node is then a weighted node transfer with cost `c`. -/
theorem actual_prefix_weighted_transfer_of_node_stepB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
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
    (c : ℝ≥0∞)
    (nodeStep : ∀ (next : CoSpineBOn
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
          (actualPrefixNodeB output leaf select noTwo index more).selection).data
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
          (actualPrefixNodeB output leaf select noTwo index more).selection).wf)
      (head : CPSAtB d (actualBuildPrefixFreeRemainderB output leaf select noTwo index)
        ⟨.cut (actualPrefixNodeB output leaf select noTwo index more).selection next.1
          (.leaf _ _), (actualPrefixNodeB output leaf select noTwo index more).node next.1
            next.2⟩)
      {afterR : FreeRemainder (output.word.target leaf.1)}
      {afterSpine : CoSpineBOn afterR.data afterR.wf} (after : CPSAtB d afterR afterSpine),
      afterR = (actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
        (actualPrefixNodeB output leaf select noTwo index more).selection →
      HEq next afterSpine →
      Measurable (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite
        output leaf select noTwo choices orientations schedule theta beta Bq alpha Cv original *
          H original) →
      head.JointMeasurable →
      (∀ scalar parent, head.lift (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd
          two f0 finite output leaf select noTwo choices orientations schedule theta beta Bq alpha
            Cv original * H original) scalar parent ≠ 0 →
        ∀ atom, parent ∈ (canonicalFamily
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
            atom).definition73RegularContactStateSet p.epsilon) →
      (∀ scalar parent, head.lift (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd
          two f0 finite output leaf select noTwo choices orientations schedule theta beta Bq alpha
            Cv original * H original) scalar parent ≠ 0 →
        actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq q ell before highest alpha Cv index
          (Or.inl (Nat.lt_of_succ_lt more)) scalar parent ≠ 0) →
      head.lift = (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
        choices orientations schedule theta beta q ell before highest index
          (Or.inl (Nat.lt_of_succ_lt more))).1.lift →
      ∀ C : ℝ≥0∞, GaussianInventoryAtB head gamma
          (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              H original) C →
        AfterActualNodeReadbackB (actualBuildPrefixFreeRemainderB output leaf select noTwo index)
          (actualPrefixNodeB output leaf select noTwo index more) next p.epsilon head after →
        GaussianInventoryAtB after gamma
          (fun original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
            select noTwo choices orientations schedule theta beta Bq alpha Cv original *
              H original) (c * C)) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H H index more c := by
  intro C previousInventory
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  let W := fun original => G original * H original
  let Q := coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta
  let originalSupport := fun original nonzero =>
    covered_weighted_graph_restored_nonzero_regularB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest original nonzero
  let actualRun := actualPrefixB p output leaf select noTwo choices theta Q originalSupport
  change GaussianInventoryAtB (actualRun index (Or.inl (Nat.lt_of_succ_lt more))).1 gamma W C
    at previousInventory
  change GaussianInventoryAtB (actualRun (index + 1) (Or.inl more)).1 gamma W (_ * C)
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
  have regular : ∀ scalar state,
      head.lift (fun _ original => W original) scalar state ≠ 0 →
      ∀ atom, state ∈ (canonicalFamily R.wf atom).definition73RegularContactStateSet
        p.epsilon := by
    intro scalar state nonzero
    rw [liftEq] at nonzero
    exact (covered_speed_gaussian_actual_prefix_source_supportB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q
        ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
          (Or.inl (by omega)) (fun _ original => H original) scalar state nonzero).1
  have dominated : ∀ scalar state,
      head.lift (fun _ original => W original) scalar state ≠ 0 →
      actualPrefixGaussianLiftB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq q ell before highest alpha Cv index
        (Or.inl (Nat.lt_of_succ_lt more)) scalar state ≠ 0 := by
    intro scalar state nonzero
    rw [liftEq] at nonzero
    exact actual_prefix_weighted_lift_ne_zeroB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq q ell before highest alpha Cv index _ H
        weightOne scalar state nonzero
  have headInventory : GaussianInventoryAtB head gamma W C :=
    gaussian_inventory_at_reindexB facts.2.1 previous.1 gamma W C previousInventory
  exact nodeStep next head (actualRun (index + 1) (Or.inl more)).1 sameR nodeRead.2.1
    (measurableG.mul measurableH) measurableHead regular dominated liftEq C headInventory
    nodeRead.2.2.2.2

/-- **The literal node cost is a weighted node transfer**, for every measurable
weight `H ≤ 1`: the inductive step of the extended fold applied to the weighted
test. The clock, box, velocity-cap and regular supports of the weighted lift are
those of the actual prefix lift (with `H` inside); the `{33B}` node mass carries
over by domination. -/
theorem actual_prefix_weighted_default_transferB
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
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H H index more
      (actualPrefixGaussianStepCostB p output leaf select noTwo gamma alpha Cv M index) := by
  apply actual_prefix_weighted_transfer_of_node_stepB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne index more
  intro next head afterR afterSpine after sameR sameNext measurableW measurableHead regular
    dominated liftEq C headInventory readback
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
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
  have clock : ∀ scalar parent,
      head.lift (fun _ original => G original * H original) scalar parent ≠ 0 →
      ∀ atom, parent.2 atom ∈ Set.Ioo (a atom) (b atom) := by
    intro scalar parent nonzero
    rw [liftEq] at nonzero
    exact (covered_speed_gaussian_actual_prefix_source_supportB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q
        ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
          (Or.inl (by omega)) (fun _ original => H original) scalar parent nonzero).2
  have boxed : ∀ scalar parent,
      head.lift (fun _ original => G original * H original) scalar parent ≠ 0 →
      parent ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius := by
    intro scalar parent nonzero
    rw [liftEq] at nonzero
    exact covered_speed_gaussian_actual_prefix_position_boxB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q
        ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
          (Or.inl (by omega)) (fun _ original => H original) scalar parent nonzero
  have capped : ∀ scalar parent,
      head.lift (fun _ original => G original * H original) scalar parent ≠ 0 →
      ∀ edge, ‖(parent.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv := by
    intro scalar parent nonzero
    rw [liftEq] at nonzero
    exact covered_speed_gaussian_actual_prefix_velocity_capB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q
        ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv index
          (Or.inl (by omega)) (fun _ original => H original) scalar parent nonzero
  have thirtyThreeBMass : ∀ (selection : Finset R.data.incidence.Atom)
      (leaf33 : TwoSidedLeaf (generalCutOutputData R.data R.wf selection false)
        (generalCutOutputData_wellFormed R.data R.wf selection false)),
      actualPrefixNodeB output leaf select noTwo index more =
        ⟨selection, fun free next => .thirtyThreeB selection leaf33 free next⟩ →
      ∃ S : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence),
        MeasurableSet S ∧
        (∀ scalar parent, head.lift (fun _ original => G original * H original) scalar parent ≠ 0 →
          parent ∈ S) ∧
        ∀ free, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
            (generalCutOutputData R.data R.wf selection false).incidence p.epsilon) *
          leaf33.stepKernel R.full d p.epsilon free S ≤ ENNReal.ofReal M := by
    intro selection leaf33 nodeEq
    obtain ⟨S, measurableS, inS, mass⟩ := nodeMass index more selection leaf33 nodeEq
    exact ⟨S, measurableS, fun scalar parent nonzero =>
      inS scalar parent (dominated scalar parent nonzero), mass⟩
  have folded := actual_node_gaussian_inventory_at_costB R
    (actualPrefixNodeB output leaf select noTwo index more) next head after sameR sameNext
      (by omega) p.epsilon gamma p.epsilon_positive gammaPositive _ measurableW measurableHead
        regular a b clock center radius boxed (|Real.log p.epsilon| ^ Cv) capped M
          thirtyThreeBMass C headInventory readback
  simpa only [actualPrefixGaussianStepCostB, dite_eq_left more, R, a, b, center, radius] using folded

/-! ## The initial-link split at a kept node -/

/-- **The initial-link split at a kept node** (the remark before (9.78),
Proposition 9.2(3)–(4)). At an index whose actual node is a kept step
(`nodeEq`), a finite factor `weight` of the prefix state with
`weight ≤ near + a` (for a link with one end at the node: `near` the indicator
of Definition 9.4's near event `|x_e − x_e'| ≤ ε^(1-υ)`, `a = ε^υ`) is consumed:
the weighted transfer from `H` to `H · (weight ∘ read_n)` has cost
`c_near + a · c_default`, from the transfer of the near-weighted test
`H · (near ∘ read_n)` with cost `c_near` (the near event at the node, whose
support is given by `actual_prefix_lift_factor_ne_zeroB`) and the default
transfer of `H` with cost `c_default`. -/
theorem actual_prefix_link_split_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (step : KeptStep (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection)
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection step)
    (weight near : Definition73AllEdgeRealAssociatedVariables d
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence → ℝ≥0∞)
    (finiteWeight : ∀ state, weight state ≠ ⊤) (nearOne : ∀ state, near state ≤ 1)
    (measurableNear : Measurable (fun original =>
      near (actualBuildPrefixStateB output leaf select noTwo index d original)))
    (a : ℝ≥0∞) (finiteA : a ≠ ⊤) (split : ∀ state, weight state ≤ near state + a)
    (cNear cDefault : ℝ≥0∞)
    (nearTransfer : PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv
      (fun original => H original *
        near (actualBuildPrefixStateB output leaf select noTwo index d original))
      (fun original => H original *
        near (actualBuildPrefixStateB output leaf select noTwo index d original))
      index more cNear)
    (defaultTransfer : PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv H H index
      more cDefault) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H
      (fun original => H original *
        weight (actualBuildPrefixStateB output leaf select noTwo index d original))
      index more (cNear + a * cDefault) := by
  intro C previousInventory
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  let read := actualBuildPrefixStateB output leaf select noTwo index d
  let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta q ell before highest index (Or.inl (Nat.lt_of_succ_lt more))
  -- The near part starts from the same inventory, the near indicator being at most one.
  have nearPrevious : GaussianInventoryAtB packet.1 gamma
      (fun original => G original * (H original * near (read original))) C := by
    refine ⟨previousInventory.1, fun scalar state => ?_⟩
    refine le_trans ?_ (previousInventory.2 scalar state)
    exact packet.2.mono _ _ (fun _ original =>
      mul_le_mul_right (mul_le_of_le_one_right' (nearOne (read original))) (G original))
        scalar state
  have nearNext := nearTransfer C nearPrevious
  have defaultNext := defaultTransfer C previousInventory
  -- The split at the prefix: the pull-out of both factors and `weight ≤ near + a`.
  have splitIndex : ∀ scalar state,
      packet.1.lift (fun _ original => G original * (H original * weight (read original)))
          scalar state ≤
        packet.1.lift (fun _ original => G original * (H original * near (read original)))
            scalar state +
          a * packet.1.lift (fun _ original => G original * H original) scalar state := by
    intro scalar state
    have pullWeight := actual_prefix_lift_pull_outB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive q ell before highest T
        horizon Bq BqNonnegative solutionBound alpha Cv index (Or.inl (Nat.lt_of_succ_lt more))
          weight finiteWeight (fun _ original => H original) scalar state
    have pullNear := actual_prefix_lift_pull_outB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta tau_same beta betaPositive q ell before highest T
        horizon Bq BqNonnegative solutionBound alpha Cv index (Or.inl (Nat.lt_of_succ_lt more))
          near (fun state => ne_top_of_le_ne_top ENNReal.one_ne_top (nearOne state))
            (fun _ original => H original) scalar state
    have reorderWeight : (fun (_ : ℝ≥0∞) original => G original * (H original *
        weight (read original))) =
        (fun _ original => G original * (weight (read original) * H original)) := by
      funext b original
      ring
    have reorderNear : (fun (_ : ℝ≥0∞) original => G original * (H original *
        near (read original))) =
        (fun _ original => G original * (near (read original) * H original)) := by
      funext b original
      ring
    rw [reorderWeight, reorderNear]
    change packet.1.lift (fun _ original => G original * (weight (read original) * H original))
        scalar state ≤
      packet.1.lift (fun _ original => G original * (near (read original) * H original))
          scalar state +
        a * packet.1.lift (fun _ original => G original * H original) scalar state
    rw [pullWeight, pullNear]
    calc weight state * packet.1.lift (fun _ original => G original * H original) scalar state
        ≤ (near state + a) * packet.1.lift (fun _ original => G original * H original)
            scalar state := mul_le_mul_of_nonneg_right (split state) zero_le
      _ = _ := add_mul _ _ _
  -- The split passes through the actual kept node.
  let Q := coveredWeightedGraphRestoredTestB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta
  let originalSupport := fun original nonzero =>
    covered_weighted_graph_restored_nonzero_regularB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest original nonzero
  let actualRun := actualPrefixB p output leaf select noTwo choices theta Q originalSupport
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
  have headSplit : ∀ scalar parent,
      head.lift (fun _ original => G original * (H original * weight (read original)))
          scalar parent ≤
        head.lift (fun _ original => G original * (H original * near (read original)))
            scalar parent +
          a * head.lift (fun _ original => G original * H original) scalar parent := by
    rw [liftEq]
    exact splitIndex
  have nextSplit := kept_node_split_liftB R node next head (actualRun (index + 1) (Or.inl more)).1
    sameR nodeRead.2.1 selection step nodeEq p.epsilon
    (fun original => G original * (H original * weight (read original)))
    (fun original => G original * (H original * near (read original)))
    (fun original => G original * H original)
    (measurableG.mul (measurableH.mul measurableNear)) measurableHead a finiteA headSplit
    nodeRead.2.2.2.2
  have combined := gaussian_inventory_at_of_splitB (actualRun (index + 1) (Or.inl more)).1 gamma
    (fun original => G original * (H original * weight (read original)))
    (fun original => G original * (H original * near (read original)))
    (fun original => G original * H original) a (cNear * C) (cDefault * C) finiteA nextSplit
    nearNext defaultNext
  have constantEq : cNear * C + a * (cDefault * C) = (cNear + a * cDefault) * C := by ring
  rw [constantEq] at combined
  exact combined

/-! ## The link split of two prefix edges -/

/-- The majorant of two prefix edges, read at the prefix, is the majorant of
their original edges in the target state. -/
theorem edgeLinkMajorantB_prefix_read
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (epsilon : ℝ)
    (e e' : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Edge)
    (original : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
    edgeLinkMajorantB d epsilon e e' (actualBuildPrefixStateB output leaf select noTwo n d original) =
      edgeLinkMajorantB d epsilon (actualBuildPrefixOriginalEdgeB output leaf select noTwo n e)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n e') original := by
  unfold edgeLinkMajorantB
  rw [actual_build_prefix_all_edge_phase_readbackB output leaf select noTwo n d original e,
    actual_build_prefix_all_edge_phase_readbackB output leaf select noTwo n d original e']

/-- The near indicator of two prefix edges, read at the prefix, is the near
indicator of their original edges in the target state. -/
theorem edgeLinkNearB_prefix_read
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ)
    (epsilon : ℝ)
    (e e' : (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.Edge)
    (original : Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence) :
    edgeLinkNearB d epsilon e e' (actualBuildPrefixStateB output leaf select noTwo n d original) =
      edgeLinkNearB d epsilon (actualBuildPrefixOriginalEdgeB output leaf select noTwo n e)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo n e') original := by
  unfold edgeLinkNearB
  rw [actual_build_prefix_all_edge_phase_readbackB output leaf select noTwo n d original e,
    actual_build_prefix_all_edge_phase_readbackB output leaf select noTwo n d original e']

/-- **The initial-link split of a link read on two edges of the prefix.** At a
kept node, the majorant of two prefix edges `e`, `e'` (in the target: of their
original edges) is consumed with cost `c_near + ε^υ · c_default`: from the
near-event transfer of `G₀ · H · 1_{|x_e − x_e'| ≤ ε^(1-υ)}` (cost `c_near`) and
the default transfer of `G₀ · H` (cost `c_default`). -/
theorem actual_prefix_link_majorant_split_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (tau_same : input.tau = p.tau)
    (beta : ℝ) (betaPositive : 0 < beta) (gamma : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (T : ℝ) (horizon : (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T)
    (Bq : ℝ) (BqNonnegative : 0 ≤ Bq)
    (solutionBound : ∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (H : Definition73AllEdgeRealAssociatedVariables d (output.word.target leaf.1).incidence →
      ℝ≥0∞) (measurableH : Measurable H)
    (index : ℕ) (more : index + 1 < (refinePlanB select (outputMolecule output.word leaf)).length)
    (selection :
      Finset (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Atom)
    (step : KeptStep (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
      (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection)
    (nodeEq : actualPrefixNodeB output leaf select noTwo index more =
      PeelNodeB.ofKept selection step)
    (e e' : (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data.incidence.Edge)
    (cNear cDefault : ℝ≥0∞)
    (nearTransfer : PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e') original)
      (fun original => H original * edgeLinkNearB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e') original)
      index more cNear)
    (defaultTransfer : PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv H H index
      more cDefault) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H
      (fun original => H original * edgeLinkMajorantB d p.epsilon
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e)
        (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e') original)
      index more (cNear + ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon) * cDefault) := by
  let read := actualBuildPrefixStateB output leaf select noTwo index d
  have weightRead : (fun original => H original * edgeLinkMajorantB d p.epsilon
      (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e)
      (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e') original) =
      (fun original => H original * edgeLinkMajorantB d p.epsilon e e' (read original)) := by
    funext original
    rw [edgeLinkMajorantB_prefix_read]
  have nearRead : (fun original => H original * edgeLinkNearB d p.epsilon
      (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e)
      (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e') original) =
      (fun original => H original * edgeLinkNearB d p.epsilon e e' (read original)) := by
    funext original
    rw [edgeLinkNearB_prefix_read]
  have measurableNear : Measurable (fun original => edgeLinkNearB d p.epsilon e e' (read original)) := by
    have same : (fun original => edgeLinkNearB d p.epsilon e e' (read original)) =
        edgeLinkNearB d p.epsilon
          (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e)
          (actualBuildPrefixOriginalEdgeB output leaf select noTwo index e') := by
      funext original
      exact edgeLinkNearB_prefix_read p output leaf select noTwo index p.epsilon e e' original
    rw [same]
    exact measurable_edgeLinkNearB p.epsilon _ _
  rw [weightRead]
  rw [nearRead] at nearTransfer
  exact actual_prefix_link_split_transferB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta tau_same beta betaPositive gamma q ell before highest T horizon
      Bq BqNonnegative solutionBound alpha Cv H measurableH index more selection step nodeEq
        (edgeLinkMajorantB d p.epsilon e e') (edgeLinkNearB d p.epsilon e e')
        (fun state => edgeLinkMajorantB_ne_top p.epsilon e e' state)
        (fun state => edgeLinkNearB_le_one p.epsilon e e' state) measurableNear
        (ENNReal.ofReal (RawIncidence.farThreshold d p.epsilon)) ENNReal.ofReal_ne_top
        (fun state => edgeLinkMajorantB_le_near_add_far p.epsilon_positive e e' state)
        cNear cDefault nearTransfer defaultTransfer

/-! ## Weighted event transfers -/

/-- **Item 1, weighted: a kept `{3}` node with a window read at the free
state**, for the weighted test `G₀ · H`. The window's support statement is
about the weighted lift; one about the unweighted lift
(`actualPrefixGaussianLiftB`) gives it by `actual_prefix_weighted_lift_ne_zeroB`. -/
theorem actual_prefix_weighted_kept_three_window_transferB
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
    (lower : Definition73AllEdgeRealAssociatedVariables d
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
        (Finset.univ.erase site)).data.incidence → ℝ) (width : ℝ)
    (window : ∀ scalar parent,
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest index
          (Or.inl (Nat.lt_of_succ_lt more))).1.lift
        (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
          select noTwo choices orientations schedule theta beta Bq alpha Cv original * H original)
        scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo
          (lower (ActualNativeKeptFreeReadback.freeReader
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
            (Finset.univ.erase site) d parent))
          (lower (ActualNativeKeptFreeReadback.freeReader
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf
            (Finset.univ.erase site) d parent) + width)) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H H index more
      (ENNReal.ofReal width * collisionLocalizationMass gamma d) := by
  apply actual_prefix_weighted_transfer_of_node_stepB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne index more
  intro next head afterR afterSpine after sameR sameNext measurableW measurableHead regular
    dominated liftEq C headInventory readback
  refine kept_three_window_node_inventoryB _ _ next head after sameR sameNext site kept
    (by omega) p.epsilon gamma p.epsilon_positive gammaPositive _ measurableW measurableHead
      regular lower width ?_ C headInventory readback
  rw [liftEq]
  exact window

/-- **Item 2, weighted: the `TimesNear` window** of the goodness restriction
(Definition 9.4(3a)), cost `4ε^υ · collisionLocalizationMass γ d`. -/
theorem actual_prefix_weighted_kept_three_timesNear_transferB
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
    (earlier : ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
      (Finset.univ.erase site)).data.incidence.Atom)
    (timesNear : (goodnessContext input output.word leaf).TimesNear
      ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).atom site)
      (((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
        (Finset.univ.erase site)).atom earlier)) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H H index more
      (ENNReal.ofReal (4 * RawIncidence.farThreshold d p.epsilon) *
        collisionLocalizationMass gamma d) := by
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo index
  let parentEarlier := ActualProfileCutTree.P818.outputAtomEmbedding R.data R.wf
    (Finset.univ.erase site) true earlier
  refine actual_prefix_weighted_kept_three_window_transferB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne
        index more site kept
        (fun free => free.2 earlier - 2 * RawIncidence.farThreshold d p.epsilon)
        (4 * RawIncidence.farThreshold d p.epsilon) ?_
  intro scalar parent nonzero
  have near := covered_speed_gaussian_actual_prefix_timesNearB p hd two f0 finite output leaf
    select noTwo choices orientations schedule theta tau_same beta betaPositive q ell before
      highest T horizon Bq BqNonnegative solutionBound alpha Cv index
        (Or.inl (Nat.lt_of_succ_lt more)) site parentEarlier timesNear
          (fun _ original => H original) scalar parent nonzero
  have positiveThreshold : 0 < RawIncidence.farThreshold d p.epsilon :=
    initialLinkFarFactor_pos p.epsilon_positive
  rw [abs_le] at near
  show parent.2 site ∈ Set.Ioo (parent.2 parentEarlier - 2 * RawIncidence.farThreshold d p.epsilon)
    (parent.2 parentEarlier - 2 * RawIncidence.farThreshold d p.epsilon +
      4 * RawIncidence.farThreshold d p.epsilon)
  constructor <;> linarith [near.1, near.2]

/-- **Item 3, weighted: a window fixed in advance**, cost
`(b − a) · collisionLocalizationMass γ d`. -/
theorem actual_prefix_weighted_kept_three_constant_window_transferB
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
    (window : ∀ scalar parent,
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest index
          (Or.inl (Nat.lt_of_succ_lt more))).1.lift
        (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
          select noTwo choices orientations schedule theta beta Bq alpha Cv original * H original)
        scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo a b) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H H index more
      (ENNReal.ofReal (b - a) * collisionLocalizationMass gamma d) := by
  refine actual_prefix_weighted_kept_three_window_transferB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive q ell
      before highest T horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne
        index more site kept (fun _ => a) (b - a) ?_
  intro scalar parent nonzero
  have upper : a + (b - a) = b := by ring
  simp only [upper]
  exact window scalar parent nonzero

/-- **Item 3, weighted: the near window** `(c − ε^υ, c + ε^υ)` fixed in
advance, cost `2ε^υ · collisionLocalizationMass γ d`. -/
theorem actual_prefix_weighted_kept_three_near_window_transferB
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
    (center : ℝ)
    (window : ∀ scalar parent,
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest index
          (Or.inl (Nat.lt_of_succ_lt more))).1.lift
        (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
          select noTwo choices orientations schedule theta beta Bq alpha Cv original * H original)
        scalar parent ≠ 0 →
        parent.2 site ∈ Set.Ioo (center - RawIncidence.farThreshold d p.epsilon)
          (center + RawIncidence.farThreshold d p.epsilon)) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H H index more
      (ENNReal.ofReal (2 * RawIncidence.farThreshold d p.epsilon) *
        collisionLocalizationMass gamma d) := by
  have transfer := actual_prefix_weighted_kept_three_constant_window_transferB p hd two f0 finite
    output leaf select noTwo choices orientations schedule theta tau_same beta betaPositive gamma
      gammaPositive q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv H
        measurableH weightOne index more site kept _ _ window
  have width : center + RawIncidence.farThreshold d p.epsilon -
      (center - RawIncidence.farThreshold d p.epsilon) =
      2 * RawIncidence.farThreshold d p.epsilon := by ring
  rwa [width] at transfer

/-- **Item 4, weighted: an isolated node with an event**, for the weighted
test `G₀ · H`; the event's support statement is about the weighted lift (for
the near part of a link split, it comes from the near factor through
`actual_prefix_lift_factor_ne_zeroB`). -/
theorem actual_prefix_weighted_isolated_event_transferB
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
    (E : Definition73AllEdgeRealAssociatedVariables d
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo index).peel
          selection).data.incidence →
      Set (Definition73AllEdgeRealAssociatedVariables d
        (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection
            false).incidence))
    (measurableE : ∀ free, MeasurableSet (E free))
    (event : ∀ scalar parent,
      (coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
          orientations schedule theta beta q ell before highest index
          (Or.inl (Nat.lt_of_succ_lt more))).1.lift
        (fun _ original => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf
          select noTwo choices orientations schedule theta beta Bq alpha Cv original * H original)
        scalar parent ≠ 0 →
        ThirtyThreeB.leafReader (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection d
              parent ∈
          E (ActualNativeKeptFreeReadback.freeReader
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
            (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection d
              parent))
    (m : ℝ)
    (mass : ∀ free boundary, ENNReal.ofReal (definition73AssociatedEpsilonFactor d
        (generalCutOutputData (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection
            false).incidence p.epsilon) *
      isolatedKernel (generalCutOutputData
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
        (generalCutOutputData_wellFormed
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).data
          (actualBuildPrefixFreeRemainderB output leaf select noTwo index).wf selection false)
        d p.epsilon boundary (E free) ≤ ENNReal.ofReal m) :
    PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv H H index more
      (ENNReal.ofReal m) := by
  apply actual_prefix_weighted_transfer_of_node_stepB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta tau_same beta betaPositive gamma q ell before highest T
      horizon Bq BqNonnegative solutionBound alpha Cv H measurableH weightOne index more
  intro next head afterR afterSpine after sameR sameNext measurableW measurableHead regular
    dominated liftEq C headInventory readback
  refine isolated_event_node_inventoryB _ _ next head after sameR sameNext selection unaffected
    nodeEq p.epsilon gamma gammaNonnegative _ measurableW measurableHead regular E measurableE ?_
      m mass C headInventory readback
  rw [liftEq]
  exact event

/-! ## The weighted word sector -/

/-- **The weighted extended word sector.** One cost function `cost` with
finite values whose weighted node transfers, from `weight j` to
`weight (j + 1)`, hold at EVERY original lattice label, choice, orientation,
schedule and angle, with an initial weight at most one, bounds the second
(9.75) word pairing of the Gaussian test times the terminal weight
`weight N` (`N` the terminal index) by the SAME explicit constant
`eventSectorCostB … cost` as the unweighted sector
(`actual_word_sector_le_event_costB`). The weights consumed by link splits
(`actual_prefix_link_split_transferB`) are kept in `weight N`; their gains are in
`cost`. -/
theorem actual_word_sector_le_weighted_event_costB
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
    (Cv : ℝ)
    (weight : ℕ → Definition73AllEdgeRealAssociatedVariables d
      (output.word.target leaf.1).incidence → ℝ≥0∞)
    (initialOne : ∀ original, weight 0 original ≤ 1)
    (cost : ℕ → ℝ≥0∞) (finiteCost : ∀ j, cost j ≠ ⊤)
    (transfer : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
      (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeWeightedTransferB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq gamma q ell before highest alpha Cv (weight n)
        (weight (n + 1)) n more (cost n)) :
    ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
          (targetFullCore output leaf) d p.epsilon theta
          (fun obs => coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select
            noTwo choices orientations schedule theta beta Bq alpha Cv obs.2 *
              weight ((refinePlanB select (outputMolecule output.word leaf)).length - 1) obs.2) ≤
        eventSectorCostB p output leaf select noTwo Bq gamma Cv cost := by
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
  -- The actual masked restored source starts the weighted fold: the initial weight is at most one.
  have initial : GaussianInventoryAtB (coveredWeightedActualPrefixB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta beta q ell before highest 0
      (Or.inr rfl)).1 gamma (fun original => G original * weight 0 original) C₀ := by
    refine ⟨ENNReal.ofReal_ne_top, ?_⟩
    intro scalar state
    change G state * weight 0 state ≤ _
    have restored := (actual_restored_initial_gaussian_inventoryB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta beta Bq gamma betaPositive.le
        gammaUpper alpha Cv q ell before highest state).1
    rw [(actual_build_prefix_zeroB output leaf select noTwo).2 d state] at restored
    exact (mul_le_of_le_one_right' (initialOne state)).trans
      (by simpa only [G, C₀] using restored)
  -- The weighted node transfers fold it to the terminal index.
  have inventory := gaussian_inventory_of_weighted_transfersB p hd two f0 finite output leaf
    select noTwo choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv
      weight cost (transfer alpha choices orientations schedule theta) C₀ initial n guard
  let U := fun state => packet.1.lift (fun _ original => G original * weight n original) 1 state
  have boxed : ∀ state, U state ≠ 0 →
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius := by
    intro state nonzero
    exact covered_speed_gaussian_actual_prefix_position_boxB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv n guard
          (fun _ original => weight n original) 1 state nonzero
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
      alpha Cv (fun _ original => weight n original)
  change unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
    (targetFullCore output leaf) d p.epsilon theta (fun obs => G obs.2 * weight n obs.2) ≤ C
  rw [terminal]
  simpa only [U, C, mass] using normalized

end Fold

end

end Boltzmann.Estimates.Section92ActualLinkWeightedFoldB
