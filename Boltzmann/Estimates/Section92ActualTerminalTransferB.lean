module

public import Boltzmann.Estimates.Section92ActualEventSectorB
public import Boltzmann.Molecule.ActualDeletedFreeCutEdges

/-!
# The terminal transfer of the extended fold

Locked arXiv:2408.07818v3, (9.74)–(9.80) (printed pp. 88–89), with the local
bounds (9.78) of Propositions 9.1–9.3 (pp. 75–83) and Definition 9.4(2b)
(p. 83).

`Section92ActualEventSectorB` closes the extended word sector with node
transfers at every node and the LITERAL terminal: the epsilon factor of the
terminal remainder times the box Gaussian masses of its bottom ends. This
module separates the terminal from the fold, as `Section92ActualEventFoldB`
separates the nodes.

## The terminal remainder

The terminal remainder `R_N = actualBuildPrefixFreeRemainderB … N`, with
`N = (refinePlanB select mol).length - 1`, is the free output left after the
`N` peels of the reversed plan: the node at index `n` peels the `n`-th block
of the reversed plan (`walk_drop` in `Section92ActualWordBuildPrefixB`), so
the atoms of `R_N` are those of the FIRST block of the plan, the block cut
first. It is read in the full target, where every atom has degree four, so it
is an isolated `{4}` or `{44}` block (compare `head_not_three` in
`MixedFixedRootCompositionReorderWordSelect`). Its empty edges are exactly the
empty ends of the leaf target (`prefix_emptyEndCountB`: a free output keeps
exactly the empty edges of its input), and its epsilon factor is
`ε ^ (-(d-1) · #lines(R_N))` (`prefix_epsilonFactor_eq_particleLinesB`): one
`ε ^ (-(d-1))` per empty end, the bad factor of Definition 9.4(2b), and
`ε ^ (-(d-1) · #lines of the first block)` for the first block.

The literal box bound of `eventSectorCostB` drops the restriction of the
actual source to its regular extensions, i.e. the collision constraint of the
first block's atoms. Its first-block part is therefore
`ε ^ (-(d-1) · #lines)` times box Gaussian masses (`ε ^ (-2(d-1))` for a
`{4}`), not the (9.78) bound (`ε ^ (-(d-1))` for a bad `{4}`, `ε ^ υ` for a
good `{44}`). The terminal needs an event bound of its own, exactly as the
isolated nodes.

## What is proved

* `PrefixTerminalTransferB … t`: the inventory at the terminal index with
  any finite constant `C` bounds the normalized source integral of the SAME
  prefix lift over the terminal remainder by `t * C`.
* `actual_word_sector_le_terminal_costB`: node transfers with costs `cost j`
  and a terminal transfer with cost `t` bound the second (9.75) word pairing
  of the extended sector test by
  `ofReal (gain · (Bq + 1) ^ lineCount) * (∏ j < N, cost j) * t`.
* `literal_terminal_transferB` and `eventSectorCostB_eq_literal`: the literal
  terminal box cost `literalTerminalCostB` is a terminal transfer, and
  `eventSectorCostB` is the constant above with that cost, so the statement
  generalizes `actual_word_sector_le_event_costB`.
* `terminal_event_transferB`: a measurable event carrying the support of the
  terminal lift, with normalized actual-source mass at most `m`, gives a
  terminal transfer of cost `m` (the terminal analog of the isolated-node
  event masses).

Nonclaims: no terminal event mass is produced here, and no rate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualTerminalTransferB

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
open Section92ActualEventFoldB Section92ActualEventSectorB
open scoped ENNReal

noncomputable section

/-! ## The terminal remainder -/

section TerminalRemainder

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

-- copy of `emptyEndCount_freeOutput` in MixedFixedRootCompositionReorderWordTerminalCount
private theorem emptyEndCount_freeOutput (data : MoleculeData) (wf : data.WellFormed)
    (selection : Finset data.incidence.Atom) :
    RawIncidence.GoodnessContext.emptyEndCount
        (generalCutOutputData data wf selection true).incidence =
      RawIncidence.GoodnessContext.emptyEndCount data.incidence := by
  have card (M : RawIncidence) : RawIncidence.GoodnessContext.emptyEndCount M =
      Fintype.card {edge : M.Edge // M.edgeForm edge = .emptyEnd} := by
    unfold RawIncidence.GoodnessContext.emptyEndCount
    rw [Fintype.card_subtype]
    rfl
  rw [card, card]
  exact Fintype.card_congr (ActualDeletedFreeCutEdges.freeCutEmptyOriginalEquiv data wf selection)

/-- **Every prefix remainder keeps the empty ends of the leaf target.** Each
peel of the actual extended build is a free output, which keeps exactly the
empty edges of its input; in particular the terminal remainder carries every
empty end of the leaf target, and only those. -/
theorem prefix_emptyEndCountB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    ∀ n : ℕ, n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 →
      RawIncidence.GoodnessContext.emptyEndCount
          (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence =
        RawIncidence.GoodnessContext.emptyEndCount (output.word.target leaf.1).incidence := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k previous =>
      intro guard
      have more : k + 1 < (refinePlanB select (outputMolecule output.word leaf)).length :=
        guard.resolve_right (by omega)
      obtain ⟨node, remainderEq, -⟩ := actual_build_prefix_headB output leaf select noTwo k more
      rw [remainderEq, FreeRemainder.peel_data, emptyEndCount_freeOutput]
      exact previous (Or.inl (Nat.lt_of_succ_lt more))

/-- **The epsilon factor of a prefix remainder counts its particle lines.** The
remainder is full and well formed, so its Definition 7.3 exponent is
`-(d-1) · #lines`; at the terminal index the lines are those of the first
block of the plan and one per empty end of the leaf target. -/
theorem prefix_epsilonFactor_eq_particleLinesB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (n : ℕ) :
    definition73AssociatedEpsilonFactor d
        (actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence epsilon =
      epsilon ^ (-((d - 1 : ℕ) : ℤ) *
        ((actualBuildPrefixFreeRemainderB output leaf select noTwo n).data.incidence.particleLineNumber
          : ℤ)) := by
  unfold definition73AssociatedEpsilonFactor
  rw [definition73AssociatedEpsilonExponent_eq_particleLines_of_full d _
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n).wf
    (actualBuildPrefixFreeRemainderB output leaf select noTwo n).full]

end TerminalRemainder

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

/-! ## The terminal transfer and the generalized word sector -/

section Terminal

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

/-- **A terminal transfer of the actual extended prefix** with cost `t`: the
inventory at the terminal index `N = (refinePlanB select mol).length - 1` with
any finite constant `C` bounds the normalized source integral of the SAME
prefix lift over the terminal remainder by `t * C`. -/
def PrefixTerminalTransferB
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
    (t : ℝ≥0∞) : Prop :=
  let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
  let guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 := by
    dsimp only [n]; omega
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta q ell before highest n guard
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  ∀ C : ℝ≥0∞, GaussianInventoryAtB packet.1 gamma G C →
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
        ∫⁻ state, packet.1.lift (fun _ original => G original) 1 state
          ∂actualSource R.data R.wf d p.epsilon ≤
      t * C

/-- **The extended word sector for node costs and a terminal cost.** Node
transfers with costs `cost j` at every node and a terminal transfer with cost
`t`, all at every original lattice label, choice, orientation, schedule and
angle, bound the second (9.75) word pairing of the extended sector test at
all of them by the restored source constant times the node costs times `t`.

`gamma` is the fold's Gaussian parameter (`γ ≤ β / 10`, the restored
source's budget). -/
theorem actual_word_sector_le_terminal_costB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta : ℝ) (betaNonnegative : 0 ≤ beta) (gamma : ℝ) (gammaUpper : gamma ≤ beta / 10)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (Bq Cv : ℝ) (cost : ℕ → ℝ≥0∞)
    (transfer : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
      (n : ℕ) (more : n + 1 < (refinePlanB select (outputMolecule output.word leaf)).length),
      PrefixNodeTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv n more (cost n))
    (t : ℝ≥0∞)
    (terminal : ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      PrefixTerminalTransferB p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq gamma q ell before highest alpha Cv t) :
    ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      wordPairingB output leaf select noTwo choices schedule input.presentations theta
        (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
          p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
            Cv) ≤
        ENNReal.ofReal (source.gain.factor d p.epsilon *
            (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
          (∏ j ∈ Finset.range ((refinePlanB select (outputMolecule output.word leaf)).length - 1),
            cost j) * t := by
  intro alpha choices orientations schedule theta
  let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
  have guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 := by
    dsimp only [n]; omega
  let C₀ := ENNReal.ofReal (source.gain.factor d p.epsilon *
    (Bq + 1) ^ source.molecule.data.incidence.lineCount)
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
      leaf select noTwo choices orientations schedule theta beta Bq gamma betaNonnegative
        gammaUpper alpha Cv q ell before highest state).1
    rw [(actual_build_prefix_zeroB output leaf select noTwo).2 d state] at restored
    simpa only [G, C₀] using restored
  -- The node transfers fold it to the terminal index; the terminal transfer closes it.
  have inventory := gaussian_inventory_of_node_transfersB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta beta Bq gamma q ell before highest alpha Cv cost
      (transfer alpha choices orientations schedule theta) C₀ initial n guard
  have final := terminal alpha choices orientations schedule theta
    (C₀ * ∏ j ∈ Finset.range n, cost j) inventory
  have identity := covered_speed_gaussian_actual_terminal_integralB p hd two f0 finite
    output leaf select noTwo choices orientations schedule theta beta Bq q ell before highest
      alpha Cv (fun _ _ => 1)
  change unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
    (targetFullCore output leaf) d p.epsilon theta (fun obs => G obs.2) ≤ _
  have bound : unweightedB (outputCoSpineBCore output leaf select noTwo).2 choices
      (targetFullCore output leaf) d p.epsilon theta (fun obs => G obs.2 * 1) ≤
      C₀ * (∏ j ∈ Finset.range n, cost j) * t := by
    rw [identity]
    simp only [mul_one]
    refine final.trans_eq ?_
    rw [mul_comm]
  simpa only [mul_one] using bound

/-- The literal terminal cost of `eventSectorCostB`: the epsilon factor of the
terminal remainder times the box Gaussian masses of its bottom ends, with the
original line tube radius at the cap `|log ε| ^ Cv` (a box mass does not
depend on its center). -/
def literalTerminalCostB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (gamma Cv : ℝ) : ℝ≥0∞ :=
  let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let radius := fun edge : R.data.incidence.Edge =>
    ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
      source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdgeB p output leaf select noTwo n edge))
  ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
    ∏ edge : R.data.incidence.BottomEnd,
      (volume : Measure (Position d)) (Metric.closedBall 0 (radius edge.1)) *
        gaussianMass gamma d

/-- `eventSectorCostB` is the restored source constant times the node costs
times the literal terminal cost. -/
theorem eventSectorCostB_eq_literal
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (Bq gamma Cv : ℝ) (cost : ℕ → ℝ≥0∞) :
    eventSectorCostB p output leaf select noTwo Bq gamma Cv cost =
      ENNReal.ofReal (source.gain.factor d p.epsilon *
          (Bq + 1) ^ source.molecule.data.incidence.lineCount) *
        (∏ j ∈ Finset.range ((refinePlanB select (outputMolecule output.word leaf)).length - 1),
          cost j) *
        literalTerminalCostB p output leaf select noTwo gamma Cv := by
  unfold eventSectorCostB literalTerminalCostB
  dsimp only
  ring

/-- **The literal terminal box cost is a terminal transfer.** With
`eventSectorCostB_eq_literal`, `actual_word_sector_le_terminal_costB` at this
cost is `actual_word_sector_le_event_costB`. -/
theorem literal_terminal_transferB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    PrefixTerminalTransferB p hd two f0 finite output leaf select noTwo choices orientations
      schedule theta beta Bq gamma q ell before highest alpha Cv
      (literalTerminalCostB p output leaf select noTwo gamma Cv) := by
  intro C inventory
  let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
  have guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 := by
    dsimp only [n]; omega
  let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
  let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta q ell before highest n guard
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  change GaussianInventoryAtB packet.1 gamma G C at inventory
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
      ∫⁻ state, packet.1.lift (fun _ original => G original) 1 state
        ∂actualSource R.data R.wf d p.epsilon ≤ _
  let center := fun edge : R.data.incidence.Edge => latticePosition (alpha
    (source.molecule.wellFormed.linePathWellFormed.lineEnds.bottomEndOf
      (source.molecule.data.incidence.lineOfEdge
        (actualPrefixSourceEdgeB p output leaf select noTwo n edge))))
  let radius := fun edge : R.data.incidence.Edge =>
    ActualOriginalClockHorizon.originalLineTubeRadius d source.molecule.data
      source.molecule.wellFormed.linePathWellFormed input.tau (|Real.log p.epsilon| ^ Cv)
        (source.molecule.data.incidence.lineOfEdge
          (actualPrefixSourceEdgeB p output leaf select noTwo n edge))
  let U := fun state => packet.1.lift (fun _ original => G original) 1 state
  have boxed : ∀ state, U state ≠ 0 →
      state ∈ ActualFreeSpatialBoxDescent.edgePositionBox R.data.incidence center radius := by
    intro state nonzero
    exact covered_speed_gaussian_actual_prefix_position_boxB p hd two f0 finite output
      leaf select noTwo choices orientations schedule theta tau_same beta betaPositive q ell
        before highest T horizon Bq BqNonnegative solutionBound alpha Cv n guard (fun _ _ => 1)
          1 state (by simpa only [mul_one] using nonzero)
  have density : ∀ state, U state ≤ C * ENNReal.ofReal (Real.exp (-gamma *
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
    gammaPositive C inventory.1 center radius U boxed density).1
  refine normalized.trans_eq ?_
  simp_rw [Measure.addHaar_closedBall_center]
  unfold literalTerminalCostB
  dsimp only
  ring

/-- **A terminal event mass is a terminal transfer.** A measurable event of
the terminal remainder carrying the support of the terminal lift, with
normalized actual-source mass at most `m`, gives a terminal transfer of cost
`m`: on the support, the inventory bounds the lift by its constant, since the
bottom Gaussian is at most one and the unpaid speed at least one. This is the
terminal analog of the isolated-node event masses. -/
theorem terminal_event_transferB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (beta Bq gamma : ℝ) (gammaNonnegative : 0 ≤ gamma) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ) :
    let n := (refinePlanB select (outputMolecule output.word leaf)).length - 1
    let guard : n < (refinePlanB select (outputMolecule output.word leaf)).length ∨ n = 0 := by
      dsimp only [n]; omega
    let R := actualBuildPrefixFreeRemainderB output leaf select noTwo n
    let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta q ell before highest n guard
    let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
      choices orientations schedule theta beta Bq alpha Cv
    ∀ E : Set (Definition73AllEdgeRealAssociatedVariables d R.data.incidence),
      MeasurableSet E →
      (∀ state, packet.1.lift (fun _ original => G original) 1 state ≠ 0 → state ∈ E) →
      ∀ m : ℝ, ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
          actualSource R.data R.wf d p.epsilon E ≤ ENNReal.ofReal m →
        PrefixTerminalTransferB p hd two f0 finite output leaf select noTwo choices orientations
          schedule theta beta Bq gamma q ell before highest alpha Cv (ENNReal.ofReal m) := by
  intro n guard R packet G E measurableE support m mass C inventory
  change GaussianInventoryAtB packet.1 gamma G C at inventory
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
      ∫⁻ state, packet.1.lift (fun _ original => G original) 1 state
        ∂actualSource R.data R.wf d p.epsilon ≤ _
  have bounded : ∀ state,
      packet.1.lift (fun _ original => G original) 1 state ≤ E.indicator (fun _ => C) state := by
    intro state
    by_cases nonzero : packet.1.lift (fun _ original => G original) 1 state = 0
    · rw [nonzero]
      exact bot_le
    · rw [Set.indicator_of_mem (support state nonzero)]
      have gaussian : ENNReal.ofReal (Real.exp (-gamma *
          ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) ≤ 1 := by
        apply ENNReal.ofReal_le_one.mpr
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr gammaNonnegative)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have inverse : (ENNReal.ofReal
          (nativeUnpaidSpeedB (actualBuildPrefixSpineB output leaf select noTwo n).2 d state))⁻¹ ≤
            1 :=
        ENNReal.inv_le_one.mpr (by
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
            (native_unpaid_speed_oneB (actualBuildPrefixSpineB output leaf select noTwo n).2 d
              state))
      refine (inventory.2 1 state).trans ?_
      rw [div_eq_mul_inv]
      calc
        C * ENNReal.ofReal (Real.exp (-gamma *
            ∑ edge ∈ R.data.incidence.bottomEndEdges, ‖(state.1 edge).2‖ ^ 2)) *
            (ENNReal.ofReal
              (nativeUnpaidSpeedB (actualBuildPrefixSpineB output leaf select noTwo n).2 d
                state))⁻¹ ≤ C * 1 * 1 := mul_le_mul' (mul_le_mul' le_rfl gaussian) inverse
        _ = C := by rw [mul_one, mul_one]
  calc
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
        ∫⁻ state, packet.1.lift (fun _ original => G original) 1 state
          ∂actualSource R.data R.wf d p.epsilon ≤
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
          ∫⁻ state, E.indicator (fun _ => C) state ∂actualSource R.data R.wf d p.epsilon :=
      mul_le_mul' le_rfl (lintegral_mono bounded)
    _ = C * (ENNReal.ofReal (definition73AssociatedEpsilonFactor d R.data.incidence p.epsilon) *
          actualSource R.data R.wf d p.epsilon E) := by
      rw [lintegral_indicator_const measurableE]
      ring
    _ ≤ C * ENNReal.ofReal m := mul_le_mul' le_rfl mass
    _ = ENNReal.ofReal m * C := mul_comm _ _

end Terminal

end

end Boltzmann.Estimates.Section92ActualTerminalTransferB
