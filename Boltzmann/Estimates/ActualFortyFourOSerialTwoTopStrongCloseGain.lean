module

public import Boltzmann.Estimates.OriginalTwoTopOSerialCrudeSourceBound
public import Boltzmann.Molecule.Definition93OriginalTwoTopBoundaryDensity
public import Boltzmann.Estimates.StrongClosePhasePairVolume
public import Boltzmann.Molecule.ActualFortyFourTwoTopMarks
public import Boltzmann.Molecule.FixedEndMarkOriginalTimeDomain
public import Boltzmann.Molecule.FixedEndMarkNormalization
public import Boltzmann.Molecule.Definition93TwoAtomSevenEdgeNoEmpty
public import Boltzmann.Estimates.StrongCloseNormalizedVolume

/-!
# Actual serial two-top O strong-close joint-source gain

Locked arXiv:2408.07818v3, Proposition 9.3(3), printed pages 78--79/83,
with Definition 7.3(2b), (7.4), printed p. 64.

The original labels remain F.top0/G.top1, with the literal serial bond
F.bottom0=G.top0. The first atom is an O-atom; the downstream kind is
arbitrary. This is the configuration of Definition 9.4(3d) that marked
regularity excludes (a fixed end serial with a bond at an O-atom); the gain
does not use regularity. The serial O crude source bound
(`OriginalTwoTopOSerialCrudeSourceBound`) supplies the every-fixed
coefficient, without a kind split or a supplied source/integrability premise.

The first theorem integrates native fixed-pair volume using actual
retained-top readback. The second marks the original whole-{44} free ends,
preserves the SAME joint source and strict clocks, and restores the
inverse two-end normalization exactly once. The third derives no-empty
from two atoms/seven edges and applies the normalized close-pair volume.
Its full native coefficient, real support exponent and epsilon^upsilon
remain explicit. No time gap, distinct layers, marked fixed-shape,
marked regularity, endpoint admissibility, gained-{33A} case or source L1
is assumed.

This is the literal serial two-top O orientation of the actual regular
joint source, not every orientation, physical Delta or full Proposition9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopOSerialStrongCloseJointBound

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
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).topEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O)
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
    exact (OriginalTwoTopOSerialCrudeSourceBound.integrable_and_abs_normalizedIntegral_le_original_layer
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hO hd he tau (topChart fixed)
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

end Boltzmann.Molecule.OriginalTwoTopOSerialStrongCloseJointBound

namespace Boltzmann.Molecule.ActualFortyFourOSerialStrongCloseBound

open Classical MeasureTheory
open FixedEndMarkMoleculeData FixedEndMarkRegularSource
open StrongClosePhasePairVolume
open scoped ENNReal

noncomputable section

/-- The literal original whole-{44} joint source inherits the marked
two-top strong-close bound with its exact inverse two-end normalization.
All actual marking, time-domain and source identities are proved internally. -/
theorem integrable_and_abs_original_jointIntegral_le_marked_pair_volume
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O)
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
    let ratio := epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2)
    let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
    let regionVolume := (volume : Measure (PhasePoint d × PhasePoint d))
      (pairRegion d center Rbox r)
    Integrable Q source ∧
      ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤
        ENNReal.ofReal ratio * (K * regionVolume) ∧
      |factor * ∫ state, Q state ∂source| ≤
        (ENNReal.ofReal ratio * (K * regionVolume)).toReal := by
  obtain ⟨firstFree, lastFree, endDifferent⟩ :=
    ActualFortyFourTwoTopMarks.two_top_free_and_distinct
      data wellFormed shape F G different presentations bond uniqueBond secondBond
  obtain ⟨free, markedWF, fixedShape⟩ :=
    ActualFortyFourTwoTopMarks.exists_markedData_wellFormed_and_fixed_shape
      data wellFormed shape F G different presentations bond uniqueBond secondBond
  let marks : Finset data.incidence.Edge :=
    {(presentations F).topEdgeAtSlot 0, (presentations G).topEdgeAtSlot 1}
  let marked := markedData data marks free
  let markedPresentations : marked.incidence.Definition73AtomBranchPresentationFamily :=
    fun atom => markedPresentation marks (presentations atom)
  let markedOrder : marked.incidence.Definition73AtomLinearization :=
    markedSchedule marks free schedule
  have bondIff (edge : data.incidence.Edge) :
      marked.incidence.edgeForm edge = .bond ↔ data.incidence.edgeForm edge = .bond := by
    change (if edge ∈ marks then EdgeForm.nonemptyEnd .fixed else data.incidence.edgeForm edge) =
      .bond ↔ data.incidence.edgeForm edge = .bond
    by_cases member : edge ∈ marks
    · simp only [ite_eq_left member, free edge member, reduceCtorEq]
    · simp only [ite_eq_right member]
  have markedBond : marked.incidence.edgeForm bond = .bond :=
    (bondIff bond).mpr bondForm
  have markedUnique : ∀ edge : marked.incidence.Edge,
      marked.incidence.edgeForm edge = .bond → edge = bond :=
    fun edge form => uniqueBond edge ((bondIff edge).mp form)
  have markedNoEmpty : ∀ edge : marked.incidence.Edge,
      marked.incidence.edgeForm edge ≠ .emptyEnd := by
    intro edge
    change (if edge ∈ marks then EdgeForm.nonemptyEnd .fixed else data.incidence.edgeForm edge) ≠
      .emptyEnd
    by_cases member : edge ∈ marks
    · simp only [ite_eq_left member, ne_eq, reduceCtorEq, not_false_eq_true]
    · simpa only [ite_eq_right member] using noEmpty edge
  have markedSupport : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain marked.layers tau ∧
      ‖(state.1 ((markedPresentations F).topEdgeAtSlot 0)).2‖ ≤ Rv ∧
      ‖(state.1 ((markedPresentations F).topEdgeAtSlot 1)).2‖ ≤ Rv := by
    intro state nonzero
    have original := support state nonzero
    refine ⟨?_, original.2⟩
    rw [FixedEndMarkOriginalTimeDomain.realTimeDomain_eq data marks free tau]
    exact original.1
  have markedFacts :=
    OriginalTwoTopOSerialStrongCloseJointBound.integrable_and_abs_normalized_jointIntegral_le_pair_volume
      marked markedWF F G different exhaustive markedPresentations bond markedBond markedUnique
      firstBond secondBond fixedShape markedNoEmpty markedOrder hO hd he tau center Rbox r Rv B
      hRv Q hQ bound markedSupport pairSupport
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d)
    presentations epsilon
  have sourceEq :
      markedOrder.definition73ScheduledRegularJointMeasure markedPresentations epsilon =
        source :=
    scheduledRegularJointMeasure_eq marks free schedule presentations epsilon
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let markedFactor := definition73AssociatedEpsilonFactor d marked.incidence epsilon
  let ratio := epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2)
  let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
  let regionVolume := (volume : Measure (PhasePoint d × PhasePoint d))
    (pairRegion d center Rbox r)
  have actualFacts : Integrable Q source ∧
      ENNReal.ofReal markedFactor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤
        K * regionVolume ∧
      |markedFactor * ∫ state, Q state ∂source| ≤ (K * regionVolume).toReal := by
    rw [← sourceEq]
    exact markedFacts
  have normalization : factor = ratio * markedFactor :=
    FixedEndMarkNormalization.twoFreeEnds_originalFactor_eq d data.incidence
      ((presentations F).topEdgeAtSlot 0) ((presentations G).topEdgeAtSlot 1)
      endDifferent firstFree lastFree he.ne'
  have ratioPositive : 0 < ratio := zpow_pos he _
  refine ⟨actualFacts.1, ?_, ?_⟩
  · change ENNReal.ofReal factor * (∫⁻ state, ENNReal.ofReal |Q state| ∂source) ≤
      ENNReal.ofReal ratio * (K * regionVolume)
    rw [normalization, ENNReal.ofReal_mul ratioPositive.le, mul_assoc]
    exact mul_le_mul_right actualFacts.2.1 (ENNReal.ofReal ratio)
  · change |factor * ∫ state, Q state ∂source| ≤
      (ENNReal.ofReal ratio * (K * regionVolume)).toReal
    calc
      _ = ratio * |markedFactor * ∫ state, Q state ∂source| := by
        rw [normalization, mul_assoc, abs_mul, abs_of_pos ratioPositive]
      _ ≤ ratio * (K * regionVolume).toReal :=
        mul_le_mul_of_nonneg_left actualFacts.2.2 ratioPositive.le
      _ = _ := by simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ratioPositive.le]

end

end Boltzmann.Molecule.ActualFortyFourOSerialStrongCloseBound

namespace Boltzmann.Molecule.ActualFortyFourOSerialStrongCloseGain

open Classical MeasureTheory
open StrongClosePhasePairVolume
open scoped ENNReal

noncomputable section

private theorem coefficient_eq {d : ℕ} (hd : 0 < d)
    {L : ℝ} (hL : 0 < L) (Cstar B : ℝ) (hB : 0 ≤ B)
    (tau : PositiveLayerWidth) :
    (((ENNReal.ofReal (2 * L ^ Cstar) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) (L ^ Cstar))) *
      ENNReal.ofReal (tau.1 : ℝ)).toReal *
      ((Estimates.euclideanBallVolumeConstant d).toReal ^ 4 *
        L ^ (2 * (d : ℝ) * Cstar))) =
      (2 * B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
        (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
      L ^ ((3 * (d : ℝ) + 1) * Cstar) := by
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have radius : 0 ≤ L ^ Cstar := Real.rpow_nonneg hL.le _
  have widthNonnegative : 0 ≤ (tau.1 : ℝ) := by exact_mod_cast tau.2.le
  have ball : (volume (Metric.closedBall (0 : Velocity d) (L ^ Cstar))).toReal =
      (Estimates.euclideanBallVolumeConstant d).toReal * L ^ ((d : ℝ) * Cstar) := by
    rw [EuclideanSpace.volume_closedBall (Fin d) (0 : Velocity d) (L ^ Cstar),
      Fintype.card_fin]
    change ((ENNReal.ofReal (L ^ Cstar)) ^ d *
      Estimates.euclideanBallVolumeConstant d).toReal = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal radius,
      ← Real.rpow_mul_natCast hL.le Cstar d, mul_comm Cstar (d : ℝ)]
    exact mul_comm _ _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) radius),
    ENNReal.toReal_ofReal widthNonnegative, ball]
  have powers : L ^ ((3 * (d : ℝ) + 1) * Cstar) =
      L ^ Cstar * L ^ ((d : ℝ) * Cstar) * L ^ (2 * (d : ℝ) * Cstar) := by
    rw [show (3 * (d : ℝ) + 1) * Cstar =
      (Cstar + (d : ℝ) * Cstar) + 2 * (d : ℝ) * Cstar by ring]
    simp only [Real.rpow_add hL]
  rw [powers]
  ring

/-- The actual original two-top whole-{44} source gains the printed
epsilon power. Seven literal edges remove the no-empty assumption, and
the SAME real support exponent and full native coefficient are retained. -/
theorem integrable_and_abs_original_jointIntegral_le_upsilon
    {d : ℕ} (hd : 2 ≤ d) (data : MoleculeData) (wellFormed : data.WellFormed)
    (shape : data.incidence.PieceIsFortyFour Finset.univ Finset.univ)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ original : data.incidence.Atom, original = F ∨ original = G)
    (seven : data.incidence.edgeCount = 7)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge) (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 0 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hO : data.incidence.atomKind F = .O)
    {epsilon L : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1) (hL : 0 < L)
    (tau : PositiveLayerWidth) (center : Position d) (Cstar upsilon B : ℝ)
    (hupsilon : 0 < upsilon ∧ upsilon < 1 / (4 * (d : ℝ)))
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2‖ ≤ L ^ Cstar ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ L ^ Cstar)
    (pairSupport : ∀ state, Q state ≠ 0 →
      (state.1 ((presentations F).topEdgeAtSlot 0),
        state.1 ((presentations G).topEdgeAtSlot 1)) ∈
          pairRegion d center (L ^ Cstar) (epsilon ^ (1 - upsilon))) :
    let source := schedule.definition73ScheduledRegularJointMeasure presentations epsilon
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    Integrable Q source ∧
      |factor * ∫ state, Q state ∂source| ≤
        (2 * B * (tau.1 : ℝ) * (HardSphere.collisionSphereMeasure d Set.univ).toReal *
          (Estimates.euclideanBallVolumeConstant d).toReal ^ 5) *
        L ^ ((3 * (d : ℝ) + 1) * Cstar) * epsilon ^ upsilon := by
  have dimension : 0 < d := by omega
  have two : data.incidence.atomCount = 2 :=
    OrientedTwoAtomSchedule.atomCount_eq_two F G different exhaustive
  have noEmpty := TwoAtomSevenEdgeNoEmpty.no_empty_of_two_atoms_seven_edges
    data.incidence wellFormed.linePathWellFormed wellFormed.atomsHaveTwoTopPorts
    wellFormed.atomsHaveTwoBottomPorts two seven bond bondForm uniqueBond
  have radius : 0 ≤ L ^ Cstar := Real.rpow_nonneg hL.le _
  have hB : 0 ≤ B := (abs_nonneg (Q (0, 0))).trans (bound (0, 0))
  have actual :=
    ActualFortyFourOSerialStrongCloseBound.integrable_and_abs_original_jointIntegral_le_marked_pair_volume
      data wellFormed shape F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond noEmpty schedule hO dimension he tau center (L ^ Cstar)
      (epsilon ^ (1 - upsilon)) (L ^ Cstar) B radius Q hQ bound support pairSupport
  let ratio := epsilon ^ (-((d - 1 : ℕ) : ℤ) * 2)
  let K := (ENNReal.ofReal (2 * L ^ Cstar) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) (L ^ Cstar))) *
    ENNReal.ofReal (tau.1 : ℝ)
  let V := (volume : Measure (PhasePoint d × PhasePoint d))
    (pairRegion d center (L ^ Cstar) (epsilon ^ (1 - upsilon)))
  refine ⟨actual.1, actual.2.2.trans ?_⟩
  change (ENNReal.ofReal ratio * (K * V)).toReal ≤ _
  calc
    _ = K.toReal * (ratio * V.toReal) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (zpow_pos he _).le]
      ring
    _ ≤ K.toReal * ((Estimates.euclideanBallVolumeConstant d).toReal ^ 4 *
        L ^ (2 * (d : ℝ) * Cstar) * epsilon ^ upsilon) :=
      mul_le_mul_of_nonneg_left
        (StrongCloseNormalizedVolume.normalized_pair_volume_le
          hd hL he heOne center Cstar upsilon hupsilon) ENNReal.toReal_nonneg
    _ = _ := by
      rw [← mul_assoc]
      exact congrArg (fun a : ℝ => a * epsilon ^ upsilon)
        (coefficient_eq dimension hL Cstar B hB tau)

end

end Boltzmann.Molecule.ActualFortyFourOSerialStrongCloseGain
