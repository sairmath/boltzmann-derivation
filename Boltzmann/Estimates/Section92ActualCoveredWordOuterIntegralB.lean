module

public import Boltzmann.Estimates.Section92ActualCanonicalCThreeNativeEventB
public import Boltzmann.Estimates.Section92ActualWordVelocityImageB
public import Boltzmann.Molecule.ActualMixedClockPartnerVolume
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# Original end radii and the same complete extended word's outer integral

`Section92ActualCoveredWordOuterIntegral`, for words whose leaves may carry
`{33B}` components. Every object reading the co-spine is read on the
extended refined co-spine `outputCoSpineBCore output leaf select noTwo`: the
leaf pairing `wordPairingB`, the selected-angle law `selectedAngleMeasureB`
and its terminal chart `terminalCoordinatesB`, the selected terminals
`selectedTerminalComponentsB`, the source selected atoms
`sourceSelectedAtomsB` and clocks `wordSelectedClocksB`, the extended P9.9
velocity image `exists_actual_word_velocity_imageB` and the extended second
(9.75) tests `sectorSpeedGaussianTestB`, `sectorOriginalTestB`. The original
end-radius sector, projected clock domain, lattice modulation
`latticeModulation` and reference constants are the original ones (none of
them reads the co-spine).

The only new premise is the `{33B}` node hypothesis `ThirtyThreeBNodeMass`
of the extended Gaussian fold (`Section92ActualCanonicalCThreeNativeEventB`)
with its constant `M`. It is stated for every choice, orientation, schedule
and angle, and for every lattice label the outer integral quantifies over
(the fixed label otherwise), before the constructed coefficient; it is
carried, not discharged.

* the selected angular charts of the extended co-spine (a `{33B}` node adds
  no coordinate): `measurePreserving_angularCoordinatesB`,
  `measurePreserving_terminalCoordinatesB`,
  `lintegral_selectedAngleMeasure_eq_terminalB`;
* the outer integrals: `exists_actual_word_end_radius_outer_boundB` (one
  original lattice label), `exists_actual_word_end_radius_outer_uniform_lattice_boundB`
  (all labels) and `exists_actual_word_lattice_radius_source_outer_boundB`
  (the labels summed with their produced lattice coefficients);
* the same outer integrals from a GIVEN word-sector bound,
  `actual_word_end_radius_outer_uniform_lattice_bound_of_sectorB` and
  `exists_actual_word_lattice_radius_source_outer_bound_of_sectorB`: the
  premises `(M, nodeMass)` are replaced by a finite constant `Csec` with its
  word-sector bound at every lattice label, choice, orientation, schedule and
  angle, and the outer coefficient is `Csec` literally. The two all-label
  theorems above are these, applied to the literal fold's constant.

The fixed-label outer bound consumes the fixed-label word-sector bound, the
extended analog of `covered_speed_gaussian_actual_word_sector_uniform_bound`,
which the extended fold module does not publish (only its all-label form
`covered_speed_gaussian_actual_word_sector_uniform_lattice_boundB`). It is read
here from the published extended fold `gaussian_inventory_actual_prefix_costB`
and the terminal identity, with the node hypothesis at that label only.

Two Gaussian parameters are separable. The clock payment of Proposition 9.8
(locked p. 90; `|log ε|⁻¹ ≤ γ ≤ 1`, `γ ≤ β / 40`) pays the full speed product
pointwise and leaves the second (9.75) test `sectorSpeedGaussianTestB`, which
reads no Gaussian parameter; the extended fold integrates that test with its
own inventory parameter (`0 < γ ≤ β / 10`). In the `…_of_sectorB` theorems
the fold's parameter enters only through `Csec`. The theorems with
`(M, nodeMass)` use one `gamma` for both.

Nonclaims: no sharp cost absorption, no velocity tail, no complete
two-family rate, no producer of `ThirtyThreeBNodeMass`, and no
`NoThirtyThreeB`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualCoveredWordOuterIntegralB

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.Statistical
open Kinetic Proposition97Qualified BlueprintActualCoveredNativeLayerRecursion
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents ActualNativeFreeSpine
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder MixedFixedRootComposition.Reorder.Word
open MixedFixedRootComposition.ThirtyThreeB (CoSpineB ChoicesB OrientationsB AnglesB
  IncomingWitnessB selectedAngleMeasureB)
open ActualProfileCutTree ActualCutTreeFinalComponentOrder ActualNormalThreeAngularChart
open Section92ActualWordBuildPrefixB Section92ActualCanonicalNodeStepsB
open Section92ActualCanonicalPrefixJointB2 Section92ActualCanonicalCThreeNativeEventB
open Section92ActualSelectedAtomsB Section92ActualWordPairingB Section92ActualWordReadbackB
open MixedFixedRootCompositionReorderWordB
open scoped ENNReal BigOperators

noncomputable section

/-! ## The selected angular charts of the extended co-spine

Mirrors `measurePreserving_angularCoordinates`,
`measurePreserving_terminalCoordinates` and
`lintegral_selectedAngleMeasure_eq_terminal` of
`MixedFixedRootCompositionReorderStatement`. -/

section Charts

variable {data : MoleculeData} {wf : data.WellFormed} {tree : CutTree data wf}

/-- The recursive selected-angle law of the extended co-spine is the finite
product of the unnormalized angular measures; a `{33B}` node, like a kept
node, adds no factor. -/
theorem measurePreserving_angularCoordinatesB (spine : CoSpineB tree) (d : ℕ) :
    MeasurePreserving (angularCoordinatesB spine d) (selectedAngleMeasureB spine d)
      (Measure.pi (fun _ : Fin (selectedCountB spine) => angularMeasure d)) := by
  letI : SigmaFinite (angularMeasure d) := by
    unfold angularMeasure
    infer_instance
  induction spine with
  | leaf _ _ =>
      change MeasurePreserving
        (MeasurableEquiv.ofUniqueOfUnique PUnit (Fin 0 → AngularVariables d))
        (Measure.dirac PUnit.unit)
        (Measure.pi (fun _ : Fin 0 => angularMeasure d))
      refine ⟨MeasurableEquiv.measurable _, ?_⟩
      rw [Measure.map_dirac' (MeasurableEquiv.measurable _)]
      exact (Measure.pi_of_empty _ _).symm
  | kept _ _ _ next ih => exact ih
  | thirtyThreeB _ _ _ next ih => exact ih
  | normalSelect _ _ _ next ih =>
      exact ((measurePreserving_piFinSuccAbove
        (fun _ : Fin (selectedCountB next + 1) => angularMeasure d) 0).symm).comp
          ((MeasurePreserving.id (angularMeasure d)).prod ih)
  | collisionSelect _ _ _ _ _ next ih =>
      exact ((measurePreserving_piFinSuccAbove
        (fun _ : Fin (selectedCountB next + 1) => angularMeasure d) 0).symm).comp
          ((MeasurePreserving.id (angularMeasure d)).prod ih)

/-- `dΩ_{N{3}}` of the extended co-spine is the product of `dt dω dv` over
its actual selected terminals. -/
theorem measurePreserving_terminalCoordinatesB (spine : CoSpineB tree) (d : ℕ) :
    MeasurePreserving (terminalCoordinatesB spine d) (selectedAngleMeasureB spine d)
      (Measure.pi (fun _ : ↥(selectedTerminalComponentsB spine) => angularMeasure d)) := by
  letI : SigmaFinite (angularMeasure d) := by
    unfold angularMeasure
    infer_instance
  exact (measurePreserving_piCongrLeft
    (fun _ : ↥(selectedTerminalComponentsB spine) => angularMeasure d)
    (selectedTerminalEquivB spine)).comp (measurePreserving_angularCoordinatesB spine d)

theorem lintegral_selectedAngleMeasure_eq_terminalB (spine : CoSpineB tree) (d : ℕ)
    (F : AnglesB spine d → ℝ≥0∞) :
    (∫⁻ theta, F theta ∂selectedAngleMeasureB spine d) =
      ∫⁻ named, F ((terminalCoordinatesB spine d).symm named)
        ∂Measure.pi (fun _ : ↥(selectedTerminalComponentsB spine) => angularMeasure d) :=
  (measurePreserving_terminalCoordinatesB spine d).symm.lintegral_map_equiv F

end Charts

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

/-! ## The outer integral of the extended word -/

section OuterIntegral

variable {d : ℕ} (p : Proposition325Parameters) (hd : 2 ≤ d)
  (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
  {source : InitialGainMolecule} {family : Family} {constants : Constants}
  {input : QualifiedSourceInput source family d p.epsilon}

-- The fixed-label extended word-sector bound, the extended analog of
-- `covered_speed_gaussian_actual_word_sector_uniform_bound`: the published extended fold at
-- the terminal index, the terminal source box and the terminal identity, with the `{33B}` node
-- hypothesis at THIS lattice label only.
private theorem actual_word_sector_fixed_label_boundB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ)
    (nodeMass : ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      ThirtyThreeBNodeMass p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq q ell before highest alpha Cv M) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
        wordPairingB output leaf select noTwo choices schedule input.presentations theta
          (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
            p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
              Cv) ≤ C := by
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
  have finiteMass : mass ≠ ⊤ := by
    apply ENNReal.prod_ne_top
    intro edge _
    exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne
      (gaussianMass_ne_top gammaPositive d)
  refine ⟨C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top finiteCost finiteMass),
    ?_⟩
  intro choices orientations schedule theta
  let packet := coveredWeightedActualPrefixB p hd two f0 finite output leaf select noTwo choices
    orientations schedule theta beta q ell before highest n guard
  let G := coveredSpeedGaussianGraphRestoredTestB p hd two f0 finite output leaf select noTwo
    choices orientations schedule theta beta Bq alpha Cv
  have inventory := gaussian_inventory_actual_prefix_costB p hd two f0 finite output leaf select
    noTwo choices orientations schedule theta tau_same beta betaPositive gamma gammaPositive
      gammaUpper q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv M
        (nodeMass choices orientations schedule theta) n guard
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

-- copy of the private originalEndRadiusSector in Section92ActualCoveredWordOuterIntegral
private def originalEndRadiusSector
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :=
  {raw | ∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge}

-- copy of the private measurableSet_originalEndRadiusSector in
-- Section92ActualCoveredWordOuterIntegral
private theorem measurableSet_originalEndRadiusSector
    (X : ↥source.molecule.data.incidence.endEdges → ℝ) :
    MeasurableSet (originalEndRadiusSector (d := d) X) := by
  unfold originalEndRadiusSector
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro edge
  apply measurableSet_le _ measurable_const
  fun_prop

private def radiusSectorTestB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    ℝ≥0∞ :=
  if obs.2 ∈ originalEndRadiusSector X then
    Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
      p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha Cv obs
  else 0

private theorem radiusSectorTest_leB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (obs : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) :
    radiusSectorTestB p hd two f0 finite output leaf select noTwo choices orientations
      theta beta Bq alpha Cv X obs ≤
        Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
          p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
            Cv obs := by
  unfold radiusSectorTestB
  split_ifs
  · exact le_rfl
  · exact bot_le

private theorem measurable_radiusSectorTest_jointB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    Measurable (fun point : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d ×
        (ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d source.molecule.data.incidence) =>
      radiusSectorTestB p hd two f0 finite output leaf select noTwo choices orientations
        point.1 beta Bq alpha Cv X point.2) := by
  have base := Section92ActualCoveredWordSpeedGaussianB.measurable_sector_speed_gaussian_jointB
    p hd two f0 finite output leaf select noTwo choices orientations beta Bq alpha Cv
      q ell before highest
  exact base.ite ((measurableSet_originalEndRadiusSector X).preimage measurable_snd.snd)
    measurable_const

private theorem radius_pairing_le_sectorB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) :
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
      (radiusSectorTestB p hd two f0 finite output leaf select noTwo choices orientations
        theta beta Bq alpha Cv X) ≤
      wordPairingB output leaf select noTwo choices schedule input.presentations theta
        (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
          p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
            Cv) := by
  have tests := Section92ActualCoveredWordSpeedGaussianB.measurable_sector_testsB
    p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha Cv
      q ell before highest
  have radiusMeasurable : Measurable (radiusSectorTestB p hd two f0 finite output leaf select
      noTwo choices orientations theta beta Bq alpha Cv X) :=
    tests.2.ite ((measurableSet_originalEndRadiusSector X).preimage measurable_snd)
      measurable_const
  exact wordPairing_monoB output leaf select noTwo choices schedule input.presentations theta
    radiusMeasurable tests.2 (radiusSectorTest_leB p hd two f0 finite output leaf select noTwo
      choices orientations theta beta Bq alpha Cv X)

private theorem radius_pairing_zero_of_test_zeroB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d)
    (test : ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d
      source.molecule.data.incidence → ℝ≥0∞) (zero : test = fun _ => 0) :
    wordPairingB output leaf select noTwo choices schedule input.presentations theta test =
      0 := by
  rw [zero]
  have result := wordPairing_const_mulB output leaf select noTwo choices schedule
    input.presentations theta (0 : ℝ≥0∞) (by simp) (W := fun _ => 1) measurable_const
  simpa only [zero_mul] using result

private theorem radius_pairing_zero_outside_YB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
    (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
    (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
    (omega : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
      CollisionNormal d)
    (time : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) → ℝ)
    (velocity : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
      Velocity d)
    (beta Bq : ℝ)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (X : ↥source.molecule.data.incidence.endEdges → ℝ)
    (name : Fin d × ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) ≃
      Fin (d * (selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card))
    (Y : Set (EuclideanSpace ℝ
      (Fin (d * (selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card))))
    (includes : ∀ (raw : Definition73AllEdgeRealAssociatedVariables d
        source.molecule.data.incidence),
      (parameterProjectionB (outputCoSpineBCore output leaf select noTwo).2 d
        ((terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
          (fun terminal => (time terminal, (omega terminal, velocity terminal)))), raw) ∈
          wordReadbackGraphB output leaf select noTwo choices orientations input.presentations →
      (∀ edge : ↥source.molecule.data.incidence.endEdges, ‖(raw.1 edge.1).2‖ ≤ X edge) →
      (∀ edge, ‖(raw.1 edge).2‖ ≤ |Real.log p.epsilon| ^ Cv) →
      WithLp.toLp 2 (fun i => velocity (name.symm i).2 (name.symm i).1) ∈ Y)
    (outside : WithLp.toLp 2
      (fun i => velocity (name.symm i).2 (name.symm i).1) ∉ Y) :
    let theta := (terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
      (fun terminal => (time terminal, (omega terminal, velocity terminal)))
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
      (radiusSectorTestB p hd two f0 finite output leaf select noTwo choices orientations
        theta beta Bq alpha Cv X) = 0 := by
  intro theta
  apply radius_pairing_zero_of_test_zeroB
  funext obs
  unfold radiusSectorTestB
  split_ifs with endBound
  · unfold Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
    split_ifs with paid
    · exact False.elim (outside (includes obs.2 paid.1 endBound paid.2.1.2))
    · rfl
  · rfl

private theorem measurePreserving_wordPartnerCoordinatesB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (name : Fin d × ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) ≃
      Fin (d * (selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card)) :
    MeasurePreserving
      (fun velocity : ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2) →
          Velocity d =>
        WithLp.toLp 2 (fun i => velocity (name.symm i).2 (name.symm i).1)) volume volume := by
  let I := ↥(selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2)
  let scalarName : I × Fin d ≃
      Fin (d * (selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card) :=
    (Equiv.prodComm I (Fin d)).trans name
  have scalarize : MeasurePreserving
      (fun velocity : I → Velocity d => fun terminal => WithLp.ofLp (velocity terminal))
      volume volume :=
    volume_preserving_pi (fun _ : I => PiLp.volume_preserving_ofLp (Fin d))
  have flatten :=
    (ActualMixedClockPartnerVolume.volume_preserving_finite_uncurry I (Fin d)).comp scalarize
  have permute := volume_measurePreserving_piCongrLeft
    (fun _ : Fin (d *
      (selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card) => ℝ)
      scalarName
  have assembled := (PiLp.volume_preserving_toLp
    (Fin (d * (selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card))).comp
      (permute.comp flatten)
  convert! assembled using 1
  funext velocity
  apply congrArg (WithLp.toLp 2)
  funext i
  simp [Function.comp_def, scalarName, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft, Equiv.piCongrLeft']
  rfl

private theorem actual_word_end_radius_outer_of_sector_boundB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (beta Bq : ℝ)
    (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell)
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv : ℝ)
    (large : 3 ≤ |Real.log p.epsilon|)
    (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log p.epsilon|)
    (C : ℝ≥0∞)
    (bound : ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      wordPairingB output leaf select noTwo choices schedule input.presentations theta
        (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
          p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
            Cv) ≤ C) :
      ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
        IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
        ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
          (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
          (∫⁻ theta, wordPairingB output leaf select noTwo choices schedule input.presentations
            theta
            (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                ‖(obs.2.1 edge.1).2‖ ≤ X edge then
              Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
                p hd two f0 finite output leaf select noTwo choices orientations
                  theta beta Bq alpha Cv obs else 0)
            ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤
          C * ENNReal.ofReal
            (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
              |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                ((Finset.univ \
                  selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card :
                    ℝ)) *
              ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
            volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
              (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) *
            (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
              (outputCoSpineBCore output leaf select noTwo).2) =>
                collisionSphereMeasure d)) Set.univ := by
  intro choices orientations incoming schedule X one
  let selected := selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2
  let name : Fin d × ↥selected ≃ Fin (d * selected.card) :=
    (Fintype.equivFin (Fin d × ↥selected)).trans
      (finCongr (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]))
  let F := fun theta => wordPairingB output leaf select noTwo choices schedule
    input.presentations theta (fun obs => radiusSectorTestB p hd two f0 finite output leaf
      select noTwo choices orientations theta beta Bq alpha Cv X obs)
  have FMeasurable : Measurable F := measurable_wordPairingB output leaf select noTwo choices
    schedule input.presentations (measurable_radiusSectorTest_jointB p hd two f0 finite output
      leaf select noTwo choices orientations beta Bq alpha Cv X q ell before highest)
  let named := fun slots : ↥selected → AngularVariables d =>
    F ((terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm slots)
  have namedMeasurable : Measurable named :=
    FMeasurable.comp
      (terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm.measurable
  let Ybound := ENNReal.ofReal
    (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
      |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
        ((Finset.univ \ selected).card : ℝ)) *
      ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d)
  have testEquality (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) :
      radiusSectorTestB p hd two f0 finite output leaf select noTwo choices orientations
        theta beta Bq alpha Cv X =
      fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
          ‖(obs.2.1 edge.1).2‖ ≤ X edge then
        Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
          p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
            Cv obs
      else 0 := by
    funext obs
    by_cases inside : ∀ edge : ↥source.molecule.data.incidence.endEdges,
        ‖(obs.2.1 edge.1).2‖ ≤ X edge
    · simp only [radiusSectorTestB, originalEndRadiusSector, Set.mem_ofPred_eq, inside]
    · simp only [radiusSectorTestB, originalEndRadiusSector, Set.mem_ofPred_eq, inside, ite_false]
  suffices normalized :
      (∫⁻ theta, F theta ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤
        C * Ybound * volume (ActualProjectedClockDomain.projectedDomain
          source.molecule.data.layers input.tau
            (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) *
          (Measure.pi (fun _ : ↥selected => collisionSphereMeasure d)) Set.univ by
    simpa only [F, testEquality, Ybound, selected] using normalized
  rw [lintegral_selectedAngleMeasure_eq_terminalB (outputCoSpineBCore output leaf select noTwo).2 d F]
  change (∫⁻ slots, named slots ∂Measure.pi (fun _ : ↥selected => angularMeasure d)) ≤ _
  rw [lintegral_pi_angularMeasure ↥selected d named namedMeasurable]
  let timeMeasure := Measure.pi (fun _ : ↥selected => (volume : Measure ℝ))
  let partnerMeasure := Measure.pi (fun _ : ↥selected => (volume : Measure (Velocity d)))
  let clockDomain := {time : ↥selected → ℝ | wordSelectedClocksB output leaf select noTwo time ∈
    ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
      (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)}
  have measurableClocks : MeasurableSet clockDomain :=
    (ActualProjectedClockDomain.measurableSet_projectedDomain source.molecule.data.layers
      input.tau (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)).preimage
        (measurePreserving_wordSelectedClocksB p output leaf select noTwo).measurable
  have clockVolume : timeMeasure clockDomain =
      volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
        (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) :=
    volume_wordSelectedClocks_projected_domainB p output leaf select noTwo
  have atNormal (omega : ↥selected → CollisionNormal d) :
      (∫⁻ time, ∫⁻ velocity, named (fun terminal => (time terminal, (omega terminal,
        velocity terminal))) ∂partnerMeasure ∂timeMeasure) ≤
      C * Ybound * volume (ActualProjectedClockDomain.projectedDomain
        source.molecule.data.layers input.tau
          (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) := by
    obtain ⟨Y, measurableY, volumeY, includes⟩ :=
      Section92ActualWordVelocityImageB.exists_actual_word_velocity_imageB output leaf select
        noTwo choices orientations incoming omega Cv |Real.log p.epsilon| large threshold X one
    let velocityDomain := {velocity : ↥selected → Velocity d | WithLp.toLp 2
      (fun i => velocity (name.symm i).2 (name.symm i).1) ∈ Y}
    have partnerCoordinates :=
      measurePreserving_wordPartnerCoordinatesB p output leaf select noTwo name
    have measurablePartners : MeasurableSet velocityDomain :=
      measurableY.preimage partnerCoordinates.measurable
    have partnerVolume : partnerMeasure velocityDomain = volume Y :=
      partnerCoordinates.measure_preimage measurableY.nullMeasurableSet
    have dominated (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d) :
        named (fun terminal => (time terminal, (omega terminal, velocity terminal))) ≤ C := by
      let theta := (terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))
      exact (radius_pairing_le_sectorB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv X q ell before highest).trans
          (bound choices orientations schedule theta)
    have outsideClock (time : ↥selected → ℝ) (absent : time ∉ clockDomain)
        (velocity : ↥selected → Velocity d) :
        named (fun terminal => (time terminal, (omega terminal, velocity terminal))) = 0 := by
      have zero := covered_speed_gaussian_J_zero_outside_projected_clocksB p hd two f0 finite
        output leaf select noTwo choices orientations schedule omega time velocity beta Bq alpha
          Cv absent
      let theta := (terminalCoordinatesB (outputCoSpineBCore output leaf select noTwo).2 d).symm
        (fun terminal => (time terminal, (omega terminal, velocity terminal)))
      apply le_antisymm _ bot_le
      exact (radius_pairing_le_sectorB p hd two f0 finite output leaf select noTwo choices
        orientations schedule theta beta Bq alpha Cv X q ell before highest).trans_eq zero
    have outsideVelocity (time : ↥selected → ℝ) (velocity : ↥selected → Velocity d)
        (absent : velocity ∉ velocityDomain) :
        named (fun terminal => (time terminal, (omega terminal, velocity terminal))) = 0 := by
      exact radius_pairing_zero_outside_YB p hd two f0 finite output leaf select noTwo choices
        orientations schedule omega time velocity beta Bq alpha Cv X name Y
          (fun raw graph ends cap => includes input.presentations time velocity raw graph ends
            cap) absent
    have inner (time : ↥selected → ℝ) :
        (∫⁻ velocity, named (fun terminal => (time terminal, (omega terminal, velocity terminal)))
          ∂partnerMeasure) ≤
            clockDomain.indicator (fun _ => C * partnerMeasure velocityDomain) time := by
      by_cases clock : time ∈ clockDomain
      · rw [Set.indicator_of_mem clock]
        calc
          _ ≤ ∫⁻ velocity, velocityDomain.indicator (fun _ => C) velocity ∂partnerMeasure := by
            apply lintegral_mono
            intro velocity
            by_cases inside : velocity ∈ velocityDomain
            · rw [Set.indicator_of_mem inside]
              exact dominated time velocity
            · rw [Set.indicator_of_notMem inside]
              exact le_of_eq (outsideVelocity time velocity inside)
          _ = _ := (lintegral_indicator measurablePartners _).trans (setLIntegral_const _ _)
      · rw [Set.indicator_of_notMem clock]
        simpa only [outsideClock time clock, lintegral_zero] using (le_refl (0 : ℝ≥0∞))
    calc
      _ ≤ ∫⁻ time, clockDomain.indicator (fun _ => C * partnerMeasure velocityDomain) time
          ∂timeMeasure := lintegral_mono inner
      _ = (C * partnerMeasure velocityDomain) * timeMeasure clockDomain :=
        (lintegral_indicator measurableClocks _).trans (setLIntegral_const _ _)
      _ = C * volume Y * volume (ActualProjectedClockDomain.projectedDomain
          source.molecule.data.layers input.tau
            (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) := by
        rw [partnerVolume, clockVolume]
      _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl volumeY) le_rfl
  calc
    _ ≤ ∫⁻ _omega, C * Ybound * volume (ActualProjectedClockDomain.projectedDomain
        source.molecule.data.layers input.tau
          (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo))
        ∂Measure.pi (fun _ : ↥selected => collisionSphereMeasure d) := lintegral_mono atNormal
    _ = _ := lintegral_const _

/-- The actual complete extended Gaussian pairing, restricted to genuine
ORIGINAL end radii, has one outer-angle bound constructed before all
selected choices, given the `{33B}` node masses at this lattice label for
all of them. The original projected domain and the full original radius
product remain literal; no Gaussian/end cost is discarded into C^m. -/
theorem exists_actual_word_end_radius_outer_boundB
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
    (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) (Cv M : ℝ)
    (nodeMass : ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
      (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
      (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
      ThirtyThreeBNodeMass p hd two f0 finite output leaf select noTwo choices orientations
        schedule theta beta Bq q ell before highest alpha Cv M)
    (large : 3 ≤ |Real.log p.epsilon|)
    (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log p.epsilon|) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
        IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
        ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
          (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
          (∫⁻ theta, wordPairingB output leaf select noTwo choices schedule input.presentations
            theta
            (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                ‖(obs.2.1 edge.1).2‖ ≤ X edge then
              Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
                p hd two f0 finite output leaf select noTwo choices orientations
                  theta beta Bq alpha Cv obs else 0)
            ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤
          C * ENNReal.ofReal
            (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
              |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                ((Finset.univ \
                  selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card :
                    ℝ)) *
              ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
            volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
              (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) *
            (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
              (outputCoSpineBCore output leaf select noTwo).2) =>
                collisionSphereMeasure d)) Set.univ := by
  obtain ⟨C, finiteC, bound⟩ := actual_word_sector_fixed_label_boundB
    p hd two f0 finite output leaf select noTwo tau_same beta betaPositive gamma gammaPositive
      gammaUpper q ell before highest T horizon Bq BqNonnegative solutionBound alpha Cv M nodeMass
  exact ⟨C, finiteC, actual_word_end_radius_outer_of_sector_boundB p hd two f0 finite
    output leaf select noTwo beta Bq q ell before highest alpha Cv large threshold C bound⟩

/-- **The outer integral of a given word-sector bound, at all lattice labels.**
The outer coefficient is literally the given finite constant `Csec` of a
word-sector bound that holds at EVERY original lattice label, choice,
orientation, schedule and angle; the identical original end-radius product and
projected-clock domain are retained. The finiteness premise records that the
coefficient is a genuine constant; the bound itself does not use it.

No Gaussian parameter enters this statement: the extended fold's Gaussian
parameter is read only through `Csec` (one producer is
`Section92ActualEventSectorB.actual_word_sector_le_event_costB`), and the
second (9.75) test `sectorSpeedGaussianTestB` reads none. -/
theorem actual_word_end_radius_outer_uniform_lattice_bound_of_sectorB
    (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (beta Bq : ℝ) (q : TimeDependentDensity d) (ell : ℕ)
    (before : ActualCoveredProposition61Before p hd two f0 finite beta q ell)
    (highest : source.molecule.data.layers.bounds.ellHi ≤ ell) (Cv : ℝ)
    (large : 3 ≤ |Real.log p.epsilon|)
    (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log p.epsilon|) :
    ∀ (Csec : ℝ≥0∞), Csec ≠ ⊤ →
      (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
        (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
        wordPairingB output leaf select noTwo choices schedule input.presentations theta
          (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
            p hd two f0 finite output leaf select noTwo choices orientations theta beta Bq alpha
              Cv) ≤ Csec) →
    ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
      (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
      (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
      IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
      ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
        (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
        (∫⁻ theta, wordPairingB output leaf select noTwo choices schedule input.presentations
          theta
          (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
              ‖(obs.2.1 edge.1).2‖ ≤ X edge then
            Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
              p hd two f0 finite output leaf select noTwo choices orientations
                theta beta Bq alpha Cv obs else 0)
          ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤
        Csec * ENNReal.ofReal
          (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
            |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
              ((Finset.univ \
                selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card :
                  ℝ)) *
            ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
          volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
            (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) *
          (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
            (outputCoSpineBCore output leaf select noTwo).2) =>
              collisionSphereMeasure d)) Set.univ := by
  intro Csec _finiteSec sector alpha
  exact actual_word_end_radius_outer_of_sector_boundB p hd two f0 finite output leaf select noTwo
    beta Bq q ell before highest alpha Cv large threshold Csec (sector alpha)

/-- The actual finite outer coefficient is constructed BEFORE all original
lattice labels as well as choices, orientations and angles, given the
`{33B}` node masses for all of them. The identical original end-radius
product and projected-clock domain are retained. -/
theorem exists_actual_word_end_radius_outer_uniform_lattice_boundB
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
        schedule theta beta Bq q ell before highest alpha Cv M)
    (large : 3 ≤ |Real.log p.epsilon|)
    (threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log p.epsilon|) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
        (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
        (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
        IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
        ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
          (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
          (∫⁻ theta, wordPairingB output leaf select noTwo choices schedule input.presentations
            theta
            (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                ‖(obs.2.1 edge.1).2‖ ≤ X edge then
              Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
                p hd two f0 finite output leaf select noTwo choices orientations
                  theta beta Bq alpha Cv obs else 0)
            ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤
          C * ENNReal.ofReal
            (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
              |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                ((Finset.univ \
                  selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card :
                    ℝ)) *
              ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
            volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
              (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) *
            (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
              (outputCoSpineBCore output leaf select noTwo).2) =>
                collisionSphereMeasure d)) Set.univ := by
  obtain ⟨C, finiteC, bound⟩ := covered_speed_gaussian_actual_word_sector_uniform_lattice_boundB
    p hd two f0 finite output leaf select noTwo tau_same beta betaPositive gamma gammaPositive
      gammaUpper q ell before highest T horizon Bq BqNonnegative solutionBound Cv M nodeMass
  exact ⟨C, finiteC, actual_word_end_radius_outer_uniform_lattice_bound_of_sectorB p hd two f0
    finite output leaf select noTwo beta Bq q ell before highest Cv large threshold C finiteC
      bound⟩

/-- **The same-radius original source pieces of the extended word, from a
given word-sector bound.** One `epsilon0` and one SAME
full-speed/projected-clock `B` precede every source, word leaf and physical
time, and precede the word-sector constant: `Csec`, with its bound at every
lattice label, choice, orientation, schedule and angle, is a hypothesis
introduced after the solution bound, and the outer coefficient is `Csec`
literally. The original radius product, clocks and unselected terminal count
are literal; this is not the final sharp word rate or an estimate for an
uncut velocity tail.

The Gaussian parameter: `gamma` (with `gammaPositive`, `gammaUpper`,
`gammaReserve`) is the clock-payment parameter of Proposition 9.8 (locked
p. 90): `epsilon0 ≤ exp (-γ⁻¹)` gives `|log ε|⁻¹ ≤ γ ≤ 1`, the full speed
product is at most `B · exp (γ · bottom energy)`, which `γ ≤ β / 40` absorbs
into the original end Gaussian pointwise, and `B` times every omitted clock
domain is at most the `(Real.sqrt γ)⁻¹` bound. This is
`Section92ActualCoveredWordSpeedGaussianB.exists_sector_word_lattice_radius_speed_gaussian_paymentB`;
it leaves the second (9.75) test `sectorSpeedGaussianTestB`, which reads no
Gaussian parameter. The extended fold's Gaussian parameter enters only
through `Csec` and is independent of `gamma`. -/
theorem exists_actual_word_lattice_radius_source_outer_bound_of_sectorB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * (Gamma : ℝ))
                 Real.exp (64 * A ^ 3) * c) * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  ((max (max 0 Cv + 2)
                    (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)) *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : PerLeafCore constants input) (leaf : Leaf output.word)
          (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          input.tau = p.tau →
        ∀ (q : TimeDependentDensity d) (ell : ℕ),
          ActualCoveredProposition61Before p dimension two f0 finite beta q ell →
          source.molecule.data.layers.bounds.ellHi ≤ ell →
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (Csec : ℝ≥0∞), Csec ≠ ⊤ →
          (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
            wordPairingB output leaf select noTwo choices schedule input.presentations theta
              (Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
                p dimension two f0 finite output leaf select noTwo choices orientations theta
                  beta Bq alpha Cv) ≤ Csec) →
          ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
          ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            (∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
              ∫⁻ theta, wordPairingB output leaf select noTwo choices schedule
                input.presentations theta
                (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                    ‖(obs.2.1 edge.1).2‖ ≤ X edge then
                  Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB
                    p dimension two f0 finite output leaf select noTwo choices orientations
                      theta beta alpha Cv obs else 0)
                ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤
            ENNReal.ofReal B * Csec * ENNReal.ofReal
              (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                  source.molecule.data.incidence.atomCount *
                |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                  ((Finset.univ \
                    selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card :
                      ℝ)) *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf select noTwo).2) =>
                  collisionSphereMeasure d)) Set.univ := by
  obtain ⟨epsilon0, positive, payments⟩ :=
    Section92ActualCoveredWordSpeedGaussianB.exists_sector_word_lattice_radius_speed_gaussian_paymentB
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  let geometricThreshold := max (3 : ℝ) ((6 * Real.exp (2 * Real.pi)) ^ (9 * d))
  let epsilon1 := min epsilon0 (Real.exp (-geometricThreshold))
  refine ⟨epsilon1, lt_min positive (Real.exp_pos _), ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  have logSmall := Real.log_le_log p.epsilon_positive (small.trans (min_le_right _ _))
  rw [Real.log_exp] at logSmall
  have largeLog : geometricThreshold ≤ |Real.log p.epsilon| := by
    calc
      _ ≤ -Real.log p.epsilon := by linarith
      _ ≤ _ := neg_le_abs _
  have large : 3 ≤ |Real.log p.epsilon| := (le_max_left _ _).trans largeLog
  have threshold : (6 * Real.exp (2 * Real.pi)) ^ (9 * d) ≤ |Real.log p.epsilon| :=
    (le_max_right _ _).trans largeLog
  obtain ⟨B, bOne, clocks, payment⟩ := payments p dimensionEq layersEq GammaEq
    (small.trans (min_le_left _ _))
    two f0 finite source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output leaf select noTwo tau_same q ell before highest T horizon Bq BqNonnegative
    solutionBound Csec finiteSec sector
  have bound := actual_word_end_radius_outer_uniform_lattice_bound_of_sectorB
    p dimension two f0 finite output leaf select noTwo beta Bq q ell before highest Cv large
      threshold Csec finiteSec sector
  intro choices orientations incoming schedule X one
  let F := fun (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) =>
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
      (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
          ‖(obs.2.1 edge.1).2‖ ≤ X edge then
        Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB
          p dimension two f0 finite output leaf select noTwo choices orientations
            theta beta alpha Cv obs else 0)
  let G := fun (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
    (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d) =>
    wordPairingB output leaf select noTwo choices schedule input.presentations theta
      (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
          ‖(obs.2.1 edge.1).2‖ ≤ X edge then
        Section92ActualCoveredWordSpeedGaussianB.sectorSpeedGaussianTestB
          p dimension two f0 finite output leaf select noTwo choices orientations
            theta beta Bq alpha Cv obs else 0)
  let weight := Section92ActualCoveredWordSpeedGaussian.latticeModulation
    (source := source) p dimension two f0 finite beta Bq q
  let rest := ENNReal.ofReal
    (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^ source.molecule.data.incidence.atomCount *
      |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
        ((Finset.univ \
          selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card : ℝ)) *
      ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
    volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers input.tau
      (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) *
    (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
      (outputCoSpineBCore output leaf select noTwo).2) => collisionSphereMeasure d)) Set.univ
  have weightSpec := Section92ActualCoveredWordSpeedGaussian.lattice_modulation_spec
    p dimension two f0 finite input beta betaPositive q ell before highest T horizon
      Bq BqNonnegative solutionBound
  have outer (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ)) :
      (∫⁻ theta, F alpha theta
        ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤
        (ENNReal.ofReal B * weight alpha) * (Csec * rest) := by
    calc
      _ ≤ ∫⁻ theta, (ENNReal.ofReal B * weight alpha) * G alpha theta
          ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d := by
        apply lintegral_mono
        intro theta
        exact payment output leaf select noTwo choices orientations theta schedule tau_same
          q ell before highest T horizon Bq BqNonnegative solutionBound alpha X
      _ = (ENNReal.ofReal B * weight alpha) *
          (∫⁻ theta, G alpha theta
            ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (weightSpec.2 alpha))
      _ ≤ (ENNReal.ofReal B * weight alpha) * (Csec * rest) := by
        apply mul_le_mul' le_rfl
        exact (bound alpha choices orientations incoming schedule X one).trans_eq (by
          dsimp only [rest]
          ac_rfl)
  change (∑' alpha, ∫⁻ theta, F alpha theta
      ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤ _
  calc
    _ ≤ ∑' alpha, (ENNReal.ofReal B * weight alpha) * (Csec * rest) :=
      ENNReal.tsum_le_tsum outer
    _ = ∑' alpha, weight alpha * (ENNReal.ofReal B * (Csec * rest)) :=
      tsum_congr fun _ => by ac_rfl
    _ = (∑' alpha, weight alpha) * (ENNReal.ofReal B * (Csec * rest)) :=
      ENNReal.tsum_mul_right
    _ ≤ 1 * (ENNReal.ofReal B * (Csec * rest)) := mul_le_mul' weightSpec.1 le_rfl
    _ = _ := by dsimp only [rest]; ac_rfl

/-- The actual same-radius original source pieces of the extended word are
summed with their produced lattice coefficients. One SAME
full-speed/projected-clock B and one actual Gaussian CPS C precede all
lattice labels; C is constructed after the `{33B}` node constant M, given
its node masses for every label. The original radius product, clocks and
unselected terminal count are literal; this is not the final sharp word rate
or an estimate for an uncut velocity tail. -/
theorem exists_actual_word_lattice_radius_source_outer_boundB
    (layers Gamma : ℕ) (Delta : PositiveLayerWidth) (Cv beta gamma : ℝ)
    (dimension : 2 ≤ d) (betaPositive : 0 < beta)
    (gammaPositive : 0 < gamma) (gammaUpper : gamma ≤ 1)
    (gammaReserve : gamma ≤ beta / 40) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (p : Proposition325Parameters) (_dimensionEq : p.scaleDimension = d)
        (_layersEq : p.L = layers) (_GammaEq : p.Gamma = Gamma), p.epsilon ≤ epsilon0 →
      ∀ (two : ∀ k, 1 ≤ k → k ≤ p.L → 2 ≤ p.Lambda k)
        (f0 : OneParticleProbabilityDensity d) (finite : ∀ phase, f0 phase ≠ ⊤)
        (source : InitialGainMolecule) (family : Family) (constants : Constants)
        (input : QualifiedSourceInput source family d p.epsilon)
        (capLayer : PositiveCumulantLayerIndex p.L),
      (source.ExactIsFRepresentative (p.fParameters capLayer) ∨
        source.ExactIsFErrorRepresentativeBounded (p.fParameters capLayer)) →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ (tau : PositiveLayerWidth), tau.1 ≤ Delta.1 →
          ∀ omitted : Finset source.molecule.data.incidence.Atom,
            ENNReal.ofReal B * volume (ActualProjectedClockDomain.projectedDomain
              source.molecule.data.layers tau omitted) ≤
              ENNReal.ofReal (((Real.sqrt gamma)⁻¹ *
                (let c := 4 + ActualAncestorWeightSummability.ancestorWeightConstant
                 let A := c * (1 + 8 * (Gamma : ℝ))
                 Real.exp (64 * A ^ 3) * c) * (Delta.1 : ℝ)) ^
                source.molecule.data.incidence.atomCount * |Real.log p.epsilon| ^
                  ((max (max 0 Cv + 2)
                    (((2 * (((10 * d) ^ 2) ^ layers * (10 * d)) + 3 : ℕ) : ℝ) + 1)) *
                    ((source.definition71Rho : ℝ) + (omitted.card : ℝ))))) ∧
        ∀ (output : PerLeafCore constants input) (leaf : Leaf output.word)
          (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments),
          input.tau = p.tau →
        ∀ (q : TimeDependentDensity d) (ell : ℕ)
          (before : ActualCoveredProposition61Before p dimension two f0 finite beta q ell)
          (highest : source.molecule.data.layers.bounds.ellHi ≤ ell),
        ∀ (T : ℝ), (p.L : ℝ) * (p.tau.1 : ℝ) ≤ T →
        ∀ (Bq : ℝ), 0 ≤ Bq →
          (∀ time ∈ Set.Icc 0 T, BolNormBounded beta (q time) Bq) →
        ∀ (M : ℝ), (∀ (alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ))
            (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2)
            (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (theta : AnglesB (outputCoSpineBCore output leaf select noTwo).2 d),
            ThirtyThreeBNodeMass p dimension two f0 finite output leaf select noTwo choices
              orientations schedule theta beta Bq q ell before highest alpha Cv M) →
        ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
          ∀ (choices : ChoicesB (outputCoSpineBCore output leaf select noTwo).2)
            (orientations : OrientationsB (outputCoSpineBCore output leaf select noTwo).2),
            IncomingWitnessB (outputCoSpineBCore output leaf select noTwo).2 choices orientations →
          ∀ (schedule : source.molecule.data.incidence.Definition73AtomLinearization)
            (X : ↥source.molecule.data.incidence.endEdges → ℝ), (∀ edge, 1 ≤ X edge) →
            (∑' alpha : source.molecule.data.incidence.BottomEnd → (Fin d → ℤ),
              ∫⁻ theta, wordPairingB output leaf select noTwo choices schedule
                input.presentations theta
                (fun obs => if ∀ edge : ↥source.molecule.data.incidence.endEdges,
                    ‖(obs.2.1 edge.1).2‖ ≤ X edge then
                  Section92ActualCoveredWordSpeedGaussianB.sectorOriginalTestB
                    p dimension two f0 finite output leaf select noTwo choices orientations
                      theta beta alpha Cv obs else 0)
                ∂selectedAngleMeasureB (outputCoSpineBCore output leaf select noTwo).2 d) ≤
            ENNReal.ofReal B * C * ENNReal.ofReal
              (((6 * Real.exp (2 * Real.pi)) ^ (5 * d)) ^
                  source.molecule.data.incidence.atomCount *
                |Real.log p.epsilon| ^ ((1 + 8 * (d : ℝ) * max 0 Cv) *
                  ((Finset.univ \
                    selectedTerminalComponentsB (outputCoSpineBCore output leaf select noTwo).2).card :
                      ℝ)) *
                ∏ edge : ↥source.molecule.data.incidence.endEdges, X edge ^ d) *
              volume (ActualProjectedClockDomain.projectedDomain source.molecule.data.layers
                input.tau (Finset.univ \ sourceSelectedAtomsB output leaf select noTwo)) *
              (Measure.pi (fun _ : ↥(selectedTerminalComponentsB
                (outputCoSpineBCore output leaf select noTwo).2) =>
                  collisionSphereMeasure d)) Set.univ := by
  obtain ⟨epsilon0, positive, outer⟩ :=
    exists_actual_word_lattice_radius_source_outer_bound_of_sectorB
      layers Gamma Delta Cv beta gamma dimension betaPositive gammaPositive gammaUpper gammaReserve
  refine ⟨epsilon0, positive, ?_⟩
  intro p dimensionEq layersEq GammaEq small two f0 finite source family constants input capLayer
    member
  obtain ⟨B, bOne, clocks, perLeaf⟩ := outer p dimensionEq layersEq GammaEq small two f0 finite
    source family constants input capLayer member
  refine ⟨B, bOne, clocks, ?_⟩
  intro output leaf select noTwo tau_same q ell before highest T horizon Bq BqNonnegative
    solutionBound M nodeMass
  -- The literal extended fold at the SAME `gamma` gives the word-sector bound.
  have gammaTerminal : gamma ≤ beta / 10 := gammaReserve.trans (by linarith)
  obtain ⟨C, finiteC, bound⟩ := covered_speed_gaussian_actual_word_sector_uniform_lattice_boundB
    p dimension two f0 finite output leaf select noTwo tau_same beta betaPositive gamma
      gammaPositive gammaTerminal q ell before highest T horizon Bq BqNonnegative solutionBound
        Cv M nodeMass
  exact ⟨C, finiteC, perLeaf output leaf select noTwo tau_same q ell before highest T horizon Bq
    BqNonnegative solutionBound C finiteC bound⟩

end OuterIntegral

end

end Boltzmann.Estimates.Section92ActualCoveredWordOuterIntegralB
