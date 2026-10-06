module

public import Boltzmann.Estimates.OutgoingMixedCrudeSourceBound
public import Boltzmann.Molecule.Definition93OutgoingOMixedBoundaryDensity
public import Boltzmann.Estimates.StrongClosePhasePairVolume

/-!
# Actual outgoing mixed joint bound on a close phase-pair region

Locked arXiv:2408.07818v3, Proposition 9.3(3), printed page 83,
with the original source calculation on printed pages 78--79.

The literal bond is F.top(slot)=G.bottom0, and the original fixed ends
are F.bottom0/G.top1. G is O; F may have either kind. The SAME signed Q
is integrated against the original scheduled regular JOINT measure.

The native slice bound is transported through the exact signed-cutoff
absolute identity to the actual free-F/raw-G density. The original joint
boundary/state law is then tested with the indicator of the literal close
pair region. Its scalar-one native fixed chart supplies exactly the pair
volume, without assuming an independent every-original-fiber readback.
Finiteness of this bound derives raw joint L1 before the signed estimate.

The original speed radius Rv and the boundary box radius Rbox remain
separate. The close radius and box radius may be any real numbers.
There is no gained far/time-gap case, distinct-layer, finite-source,
integrability, source-law or physical Delta premise. This is not yet a
whole-{44} marking transfer or the complete Proposition 9.3 gain.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OutgoingMixedStrongCloseJointBound

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedBottomDisintegration OrientedOriginalFixedPairVolume
open OrientedTwoAtomCutCarriers OutgoingOMixedOriginalMiddleLift
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputFactors
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal ProbabilityTheory

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The actual outgoing mixed JOINT source has the crude native bound
K times the literal close phase-pair volume, with raw L1 derived internally. -/
theorem integrable_and_abs_normalized_jointIntegral_le_pair_volume
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (slot : Fin 2) (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).topEdgeAtSlot slot = bond)
    (secondBond : (presentations G).bottomEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind G = .O) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth) (center : Position d) (Rbox r Rv B : ℝ)
    (hRv : 0 ≤ Rv)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ Rv) ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau)
    (pairSupport : ∀ state, Q state ≠ 0 →
      (state.1 ((presentations F).bottomEdgeAtSlot 0),
        state.1 ((presentations G).topEdgeAtSlot 1)) ∈
          StrongClosePhasePairVolume.pairRegion d center Rbox r) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
    let regionVolume := (volume : Measure (PhasePoint d × PhasePoint d))
      (StrongClosePhasePairVolume.pairRegion d center Rbox r)
    Integrable Q source ∧
      ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤
        K * regionVolume ∧
      |factor * ∫ state, Q state ∂source| ≤ (K * regionVolume).toReal := by
  let free := (generalCutOutputData data wellFormed {F} true).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let one := actual_output_atomCount data wellFormed F G different exhaustive true
  let freeAtom := freeSchedule.atomAt (Fin.cast one.symm (0 : Fin 1))
  let pairChart := fixedPairChart data wellFormed F G presentations 1 fixed_shape d
  let lift := fun (fixed : Definition73FixedPhaseConfiguration d data.incidence)
      (freeState : Definition73AllEdgeRealAssociatedVariables d free) =>
    originalMiddleLift data wellFormed F G different exhaustive presentations
      bond bondForm uniqueBond secondBond noEmpty (freePresentations freeAtom)
      (pairChart fixed) freeState
  let freeSource := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
    retainedFixedBottomKernel freeSchedule freePresentations epsilon
      (fun _ : FixedBottomEdge free => (pairChart fixed).1)
  let P := fun state => ENNReal.ofReal |Q state|
  have hP : Measurable P := hQ.abs.ennreal_ofReal
  let density := fun fixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ freeState, ∫⁻ originalState, P originalState
      ∂(presentations G).definition73RawAtomStateKernel epsilon (lift fixed freeState)
      ∂freeSource fixed
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d)
    presentations epsilon
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
  have densityMeasurable : Measurable density :=
    (OutgoingOMixedBoundaryDensity.measurable_map_withDensity_and_rnDeriv_eq_actualFree_density
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hO epsilon hP).1
  have densityBound (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      ENNReal.ofReal factor * density fixed ≤ K := by
    have crude :=
      OutgoingMixedCrudeSourceBound.integrable_and_abs_normalizedIntegral_le_original_layer
        data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hO hd he tau (pairChart fixed)
        Q hQ B Rv hRv bound support
    have transported :=
      OutgoingOMixedSignedSource.integrable_iff_and_integral_eq_actualFree_profile
        data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule epsilon (pairChart fixed) Q hQ
    have cutoffAE := OutgoingOMixedCutoffProfile.signedProfile_ae_eq_actualFree
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      secondBond fixed_shape noEmpty schedule epsilon (pairChart fixed) Q hQ
    have absoluteEq := transported.2.2.trans (lintegral_congr_ae cutoffAE.2)
    have estimate := crude.2.1
    rw [absoluteEq] at estimate
    exact estimate
  let region := StrongClosePhasePairVolume.pairRegion d center Rbox r
  let regionVolume := (volume : Measure (PhasePoint d × PhasePoint d)) region
  let fixedRegion := pairChart ⁻¹' region
  have regionMeasurable : MeasurableSet region :=
    StrongClosePhasePairVolume.measurableSet_pairRegion d center Rbox r
  have fixedRegionMeasurable : MeasurableSet fixedRegion :=
    regionMeasurable.preimage pairChart.measurable
  let W := fixedRegion.indicator (fun _ => (1 : ℝ≥0∞))
  have hW : Measurable W := measurable_const.indicator fixedRegionMeasurable
  let reader := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    definition73RestrictFixedPhase d data.incidence state.1
  have weightedEq : (∫⁻ state, P state ∂source) =
      ∫⁻ state, W (reader state) * P state ∂source := by
    apply lintegral_congr
    intro state
    by_cases zero : Q state = 0
    · simp only [P, zero, abs_zero, ENNReal.ofReal_zero, mul_zero]
    · have inside : reader state ∈ fixedRegion := pairSupport state zero
      rw [show W (reader state) = 1 from Set.indicator_of_mem inside _, one_mul]
  have jointLaw : (∫⁻ state, W (reader state) * P state ∂source) =
      ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
        W fixed * density fixed ∂volume := by
    have hTest : Measurable (fun input : Definition73FixedPhaseConfiguration d data.incidence ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence =>
        W input.1 * P input.2) :=
      (hW.comp measurable_fst).mul (hP.comp measurable_snd)
    have native :=
      OutgoingOMixedJointActualFreeSource.lintegral_joint_allFixed_test_eq_actualFree_rawG
        data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hO epsilon hTest
    change (∫⁻ state, W (reader state) * P state ∂source) =
      ∫⁻ fixed, ∫⁻ freeState, ∫⁻ originalState, W fixed * P originalState
        ∂(presentations G).definition73RawAtomStateKernel epsilon (lift fixed freeState)
        ∂freeSource fixed ∂volume at native
    refine native.trans ?_
    apply lintegral_congr
    intro fixed
    by_cases inside : fixed ∈ fixedRegion
    · simp only [W, Set.indicator_of_mem inside, one_mul]
      rfl
    · simp only [W, Set.indicator_of_notMem inside, zero_mul, lintegral_zero]
  have pointwise (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      ENNReal.ofReal factor * (W fixed * density fixed) ≤
        fixedRegion.indicator (fun _ => K) fixed := by
    by_cases inside : fixed ∈ fixedRegion
    · rw [show fixedRegion.indicator (fun _ => K) fixed = K from
        Set.indicator_of_mem inside _]
      rw [show W fixed = 1 from Set.indicator_of_mem inside _, one_mul]
      exact densityBound fixed
    · rw [show fixedRegion.indicator (fun _ => K) fixed = 0 from
        Set.indicator_of_notMem inside _]
      rw [show W fixed = 0 from Set.indicator_of_notMem inside _, zero_mul, mul_zero]
  have fixedRegionVolume :
      (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence)) fixedRegion =
        regionVolume :=
    (measurePreserving_fixedPairChart
      data wellFormed F G presentations 1 fixed_shape d).measure_preimage
        regionMeasurable.nullMeasurableSet
  have jointBound : ENNReal.ofReal factor * (∫⁻ state, P state ∂source) ≤
      K * regionVolume := by
    rw [weightedEq, jointLaw]
    calc
      _ = ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          ENNReal.ofReal factor * (W fixed * density fixed) ∂volume :=
        (lintegral_const_mul (ENNReal.ofReal factor) (hW.mul densityMeasurable)).symm
      _ ≤ ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
          fixedRegion.indicator (fun _ => K) fixed ∂volume := lintegral_mono pointwise
      _ = K * (volume : Measure (Definition73FixedPhaseConfiguration d data.incidence))
          fixedRegion := lintegral_indicator_const fixedRegionMeasurable K
      _ = K * regionVolume := by rw [fixedRegionVolume]
  have coefficientFinite : K ≠ ∞ := by
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (measure_ne_top _ _) measure_closedBall_lt_top.ne))
      ENNReal.ofReal_ne_top
  have boundFinite : K * regionVolume ≠ ∞ :=
    ENNReal.mul_ne_top coefficientFinite
      (StrongClosePhasePairVolume.volume_pairRegion_ne_top d center Rbox r)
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

end Boltzmann.Molecule.OutgoingMixedStrongCloseJointBound
