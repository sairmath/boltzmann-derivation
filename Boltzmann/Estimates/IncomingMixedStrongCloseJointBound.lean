module

public import Boltzmann.Estimates.IncomingMixedCrudeSourceBound
public import Boltzmann.Molecule.Definition93IncomingOMixedBoundaryDensity
public import Boltzmann.Molecule.Definition93IncomingOMixedFiberReadback
public import Boltzmann.Estimates.StrongClosePhasePairVolume

/-!
# Strong-close original incoming-mixed endpoints in the actual joint source

Locked arXiv:2408.07818v3, Proposition 9.3(3), equation (9.24),
printed pages 78--79, and its proof on printed page 83.

The original fixed labels remain F.top0/G.bottom1, with F=C and G=O,
and either literal F bottom bond slot is allowed. The source at each
mixed tuple is ordinary free PhasePoint volume bound to the existing
complete backward raw kernel. It is not the retained-top kernel.

The proved every-input mixed readback gives the original ALL-fixed tuple
inside each actual backward fiber. Consequently the SAME Q vanishes on
each fiber outside its literal mixed endpoint pairRegion. The existing
actual mixed joint disintegration, native fixed-pair chart and crude
reflected-clock coefficient give K times the scalar-one four-ball volume.
Finiteness proves raw joint L1 before the normalized signed estimate.

The original strict time domain and speeds are unchanged. No supplied
source identity, readback, integrability, finite mass, gained case, or
physical conditional measure is used. Other kinds/orientations, marking
normalization and the completed {44} gain are not claimed.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingMixedStrongCloseJointBound

open Classical MeasureTheory ProbabilityTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume RegularJointBackwardAssembly
open StrongClosePhasePairVolume
open scoped ENNReal

noncomputable section

/-- The actual incoming-mixed JOINT source has the strong-close finite
volume bound for the SAME signed original test. The bound retains both
kind restrictions, either original F bond slot, and the true backward law. -/
theorem integrable_and_abs_normalized_jointIntegral_le_pair_volume
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot slot = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).bottomEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hC : data.incidence.atomKind F = .C) (hO : data.incidence.atomKind G = .O)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (center : Position d) (Rbox r Rv B : ℝ)
    (hRv : 0 ≤ Rv)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ Rv ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ Rv)
    (pairSupport : ∀ state, Q state ≠ 0 →
      (state.1 ((presentations F).topEdgeAtSlot 0),
        state.1 ((presentations G).bottomEdgeAtSlot 1)) ∈ pairRegion d center Rbox r) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
    let regionVolume := (volume : Measure (PhasePoint d × PhasePoint d))
      (pairRegion d center Rbox r)
    Integrable Q source ∧
      ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤
        K * regionVolume ∧
      |factor * ∫ state, Q state ∂source| ≤ (K * regionVolume).toReal := by
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d)
    presentations epsilon
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
  let region := pairRegion d center Rbox r
  let regionVolume := (volume : Measure (PhasePoint d × PhasePoint d)) region
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let pairChart := fixedPairChart data wellFormed F G presentations fixed_shape d
  let backward := backwardRegularStateKernel (d := d) schedule
    wellFormed.linePathWellFormed presentations epsilon
  let input := fun (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (free : PhasePoint d) =>
    topChart.symm ((pairChart fixed).1, (free, (pairChart fixed).2))
  have inputMeasurable (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      Measurable (input fixed) :=
    topChart.symm.measurable.comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  let fiber := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
    (volume : Measure (PhasePoint d)).bind (fun free => backward (input fixed free))
  let P := fun state => ENNReal.ofReal |Q state|
  have hP : Measurable P := hQ.abs.ennreal_ofReal
  let density := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ free : PhasePoint d, ∫⁻ state, P state ∂backward (input fixed free)
      ∂(volume : Measure (PhasePoint d))
  have bindDensity (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      (∫⁻ state, P state ∂fiber fixed) = density fixed :=
    Measure.lintegral_bind (backward.measurable.comp (inputMeasurable fixed)).aemeasurable
      hP.aemeasurable
  have densityMeasurable : Measurable density :=
    (IncomingOMixedBoundaryDensity.measurable_map_withDensity_and_rnDeriv_eq_backward_density
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      secondBond fixed_shape noEmpty schedule hO hd he hP).1
  have fiberBound (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      ENNReal.ofReal factor * density fixed ≤ K := by
    have crude := (IncomingMixedCrudeSourceBound.integrable_and_abs_normalizedIntegral_le_original_layer
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hC hO hd he tau fixed
      Q hQ B Rv hRv bound support).2.2.1
    change ENNReal.ofReal factor * (∫⁻ state, P state ∂fiber fixed) ≤ K at crude
    rw [bindDensity fixed] at crude
    exact crude
  have outsideZero (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (outside : pairChart fixed ∉ region) : density fixed = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    apply Filter.Eventually.of_forall
    intro free
    change (∫⁻ state, P state ∂backward (input fixed free)) = 0
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [IncomingOMixedFiberReadback.backward_ae_original_fixed_readback
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      secondBond fixed_shape noEmpty schedule hO he fixed free] with state reads
    change P state = 0
    have pairRead :
        (state.1 ((presentations F).topEdgeAtSlot 0),
          state.1 ((presentations G).bottomEdgeAtSlot 1)) = pairChart fixed := by
      change pairChart (definition73RestrictFixedPhase d data.incidence state.1) = pairChart fixed
      exact congrArg pairChart reads
    have qZero : Q state = 0 := by
      by_contra nonzero
      have inside := pairSupport state nonzero
      rw [pairRead] at inside
      exact outside inside
    simp only [P, qZero, abs_zero, ENNReal.ofReal_zero]
  let fixedRegion := pairChart ⁻¹' region
  have regionMeasurable : MeasurableSet region := measurableSet_pairRegion d center Rbox r
  have fixedRegionMeasurable : MeasurableSet fixedRegion :=
    regionMeasurable.preimage pairChart.measurable
  have pointwise (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      ENNReal.ofReal factor * density fixed ≤ fixedRegion.indicator (fun _ => K) fixed := by
    by_cases inside : fixed ∈ fixedRegion
    · rw [Set.indicator_of_mem inside]
      exact fiberBound fixed
    · rw [outsideZero fixed inside, mul_zero]
      exact bot_le
  have fixedRegionVolume :
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) fixedRegion =
        regionVolume := by
    exact (measurePreserving_fixedPairChart
      data wellFormed F G presentations fixed_shape d).measure_preimage
        regionMeasurable.nullMeasurableSet
  have jointLaw :=
    IncomingOMixedNativeFixedDisintegration.lintegral_joint_allFixed_test_eq_native_fixed_backward
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      secondBond fixed_shape noEmpty schedule hO hd he (hP.comp measurable_snd)
  change (∫⁻ state, P state ∂source) =
    ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
      density fixed ∂volume at jointLaw
  have jointBound : ENNReal.ofReal factor * (∫⁻ state, P state ∂source) ≤
      K * regionVolume := by
    rw [jointLaw]
    calc
      _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          ENNReal.ofReal factor * density fixed ∂volume :=
        (lintegral_const_mul (ENNReal.ofReal factor) densityMeasurable).symm
      _ ≤ ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          fixedRegion.indicator (fun _ => K) fixed ∂volume := lintegral_mono pointwise
      _ = K * (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
          fixedRegion := lintegral_indicator_const fixedRegionMeasurable K
      _ = K * regionVolume := by rw [fixedRegionVolume]
  have coefficientFinite : K ≠ ∞ := by
    have sphereFinite : HardSphere.collisionSphereMeasure d Set.univ ≠ ∞ :=
      measure_ne_top _ _
    have ballFinite : volume (Metric.closedBall (0 : Velocity d) Rv) ≠ ∞ :=
      measure_closedBall_lt_top.ne
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top sphereFinite ballFinite)) ENNReal.ofReal_ne_top
  have boundFinite : K * regionVolume ≠ ∞ :=
    ENNReal.mul_ne_top coefficientFinite (volume_pairRegion_ne_top d center Rbox r)
  have positiveFactor : 0 < factor := zpow_pos he _
  have normalizedFinite := lt_of_le_of_lt jointBound (lt_top_iff_ne_top.mpr boundFinite)
  have rawFinite : (∫⁻ state, ENNReal.ofReal |Q state| ∂source) < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_right normalizedFinite.ne
      (ENNReal.ofReal_ne_zero_iff.mpr positiveFactor)
  have integrable : Integrable Q source := by
    refine ⟨hQ.aestronglyMeasurable, (hasFiniteIntegral_iff_norm Q).mpr ?_⟩
    simpa only [Real.norm_eq_abs] using rawFinite
  refine ⟨integrable, jointBound, ?_⟩
  change |factor * ∫ state, Q state ∂source| ≤ (K * regionVolume).toReal
  calc
    _ ≤ (ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source)).toReal := by
      rw [abs_mul, abs_of_pos positiveFactor, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal positiveFactor.le]
      apply mul_le_mul_of_nonneg_left _ positiveFactor.le
      simpa only [Real.norm_eq_abs] using (norm_integral_le_lintegral_norm (μ := source) Q)
    _ ≤ (K * regionVolume).toReal := ENNReal.toReal_mono boundFinite jointBound

end

end Boltzmann.Molecule.IncomingMixedStrongCloseJointBound
