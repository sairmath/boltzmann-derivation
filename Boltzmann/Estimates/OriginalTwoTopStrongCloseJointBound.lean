module

public import Boltzmann.Estimates.OriginalTwoTopCrudeSourceBound
public import Boltzmann.Estimates.OriginalTwoTopOCrudeSourceBound
public import Boltzmann.Molecule.Definition93OriginalTwoTopBoundaryDensity
public import Boltzmann.Estimates.StrongClosePhasePairVolume

/-!
# Strongly close original two-top endpoints in the actual joint source

Locked arXiv:2408.07818v3, Proposition 9.3(3), equation (9.24),
printed pages 78--79, and its proof on printed page 83.

The original fixed labels are F.top0 and G.top1, with the original bond
F.bottom1=G.top0. The existing C and O crude source bounds give the same
finite coefficient at EVERY actual retained-top tuple; the first kind is
split internally and the downstream kind remains arbitrary.

Literal retained-top readback makes the SAME test vanish almost everywhere
on each fiber whose supplied original endpoint pair lies outside the close
region. The actual ALL-fixed joint disintegration and scalar-one ordered
phase chart therefore give the crude coefficient times the exact native
four-ball region volume. Its finiteness proves raw joint L1 before the
signed bound. The speed radius and endpoint-box radius remain separate.

No gained case, time gap, distinct layers, source L1, finite source mass,
readback premise or physical conditional measure is assumed. This is the
two-top joint bound BEFORE a fixed-end marking normalization ratio; other
orientations and the complete {44} gain are not asserted.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopStrongCloseJointBound

open Classical MeasureTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume
open StrongClosePhasePairVolume
open scoped ENNReal

noncomputable section

/-- Original layer/speed support and literal strong closeness of the two
original fixed ends give a finite normalized bound for the actual JOINT
source. Integrability of the SAME signed test is derived, not supplied. -/
theorem integrable_and_abs_normalized_jointIntegral_le_pair_volume
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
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
        state.1 ((presentations G).topEdgeAtSlot 1)) ∈ pairRegion d center Rbox r) :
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
  let topChart := fixedTopChart data F G presentations fixed_shape d
  let pairChart := fixedPairChart data wellFormed F G different presentations fixed_shape d
  let fiber := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
    retainedFixedTopKernel schedule wellFormed.linePathWellFormed presentations epsilon
      (topChart fixed)
  let P := fun state => ENNReal.ofReal |Q state|
  have hP : Measurable P := hQ.abs.ennreal_ofReal
  let density := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ state, P state ∂fiber fixed
  have densityMeasurable : Measurable density :=
    hP.lintegral_kernel.comp topChart.measurable
  have fiberBound (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      ENNReal.ofReal factor * density fixed ≤ K := by
    cases kind : data.incidence.atomKind F with
    | C =>
      exact (OriginalTwoTopCrudeSourceBound.integrable_and_abs_normalizedIntegral_le_original_layer
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule kind hd he tau (topChart fixed)
        Q hQ B Rv hRv bound support).2.1
    | O =>
      exact (OriginalTwoTopOCrudeSourceBound.integrable_and_abs_normalizedIntegral_le_original_layer
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule kind hd he tau (topChart fixed)
        Q hQ B Rv hRv bound support).2.1
  have outsideZero (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (outside : pairChart fixed ∉ region) : density fixed = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [retainedFixedTopKernel_ae_readback schedule
      wellFormed.linePathWellFormed presentations epsilon (topChart fixed)] with state reads
    have allRead : definition73RestrictFixedPhase d data.incidence state.1 = fixed := by
      apply topChart.injective
      change fixedTopReader state = topChart fixed
      exact reads
    have pairRead :
        (state.1 ((presentations F).topEdgeAtSlot 0),
          state.1 ((presentations G).topEdgeAtSlot 1)) = pairChart fixed := by
      change pairChart (definition73RestrictFixedPhase d data.incidence state.1) = pairChart fixed
      exact congrArg pairChart allRead
    have qZero : Q state = 0 := by
      by_contra nonzero
      have inside := pairSupport state nonzero
      rw [pairRead] at inside
      exact outside inside
    simp only [P, qZero, abs_zero, ENNReal.ofReal_zero]
    rfl
  let fixedRegion := pairChart ⁻¹' region
  have regionMeasurable : MeasurableSet region := measurableSet_pairRegion d center Rbox r
  have fixedRegionMeasurable : MeasurableSet fixedRegion :=
    regionMeasurable.preimage pairChart.measurable
  have pointwise (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      ENNReal.ofReal factor * density fixed ≤ fixedRegion.indicator (fun _ => K) fixed := by
    by_cases inside : fixed ∈ fixedRegion
    · rw [Set.indicator_of_mem inside]
      exact fiberBound fixed
    · have zero := outsideZero fixed inside
      rw [zero, mul_zero]
      exact bot_le
  have fixedRegionVolume :
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) fixedRegion =
        regionVolume := by
    exact (measurePreserving_fixedPairChart
      data wellFormed F G different presentations fixed_shape d).measure_preimage
        regionMeasurable.nullMeasurableSet
  have jointLaw := OriginalTwoTopBoundaryDensity.lintegral_joint_allFixed_retainedTop_test
    data F G presentations fixed_shape schedule wellFormed.linePathWellFormed hd he
    (hP.comp measurable_snd)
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

end Boltzmann.Molecule.OriginalTwoTopStrongCloseJointBound
