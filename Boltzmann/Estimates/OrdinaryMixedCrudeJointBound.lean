module

public import Boltzmann.Molecule.Definition92ActualOneFixedTimeWindowBound
public import Boltzmann.Molecule.Definition812GeneralCutActualFixedSignedIntegralMeasurable
public import Boltzmann.Molecule.Definition93OrientedActualFixedSignedProfile
public import Boltzmann.Molecule.Definition93OrientedActualDistinctLayerOriginalSupport
public import Boltzmann.Molecule.Definition93OrientedOriginalBoundaryRadonNikodym
public import Boltzmann.Molecule.Definition812GeneralCutOutputNormalization
public import Boltzmann.Estimates.StrongClosePhasePairVolume

/-!
# Ordinary-mixed crude density and strongly close native joint bound

Locked arXiv:2408.07818v3, Proposition 9.3(3), printed pages 78--79 and 83.
The literal fixed ends are F.bottom0/G.top1 and the bond is F.bottom1=G.top0.
Both atom kinds are arbitrary. The actual F retained-bottom source is followed
by the actual G retained-top source at its dependent anchored fixed tuple.
The SAME original test supplies all speed and original strict-time support.

The inner zero/Dirac law and one-bottom crude bound derive nested L1 and a
full-layer coefficient. The exact original boundary-weighted joint identity
then restricts the native fixed tuple to the strongly close four-ball region.
No far alternative, time gap, different-layer, assumed source equality, fiber
integrability or finite-mass premise is added. This is the joint bound before
marking normalization, not an every-original-mixed-fixed-fiber identity.

-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OrdinaryMixedCrudeJointBound

open Classical MeasureTheory
open RetainedFixedTopDisintegration RetainedFixedBottomDisintegration
open GeneralCutRawStateRecovery GeneralCutActualFixedSignedIntegralMeasurable
open OrientedActualFixedSignedProfile OrientedActualDistinctLayerOriginalSupport
open OrientedTwoAtomCutCarriers OrientedTwoAtomFixedEnds OrientedTwoAtomBondFixed
open RawIncidence.OvSegment.GeneralCutOriginalFactors
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open MoleculeData.GeneralCutOutputCarriers MoleculeData.GeneralCutOutputFactors
open MoleculeData.GeneralCutAnchorFree MoleculeData.GeneralCutOrderedCoordinates
open MoleculeData.GeneralCutOutputNormalization
open GeneralCutOutputScheduleAlignment TerminalCutSchedule
open scoped ENNReal

noncomputable section

/-- The actual nested signed profile has genuine outer L1 and the crude
full-layer bound. Both local kernels and the original normalization are
unchanged; no gained support case or profile-support premise is supplied. -/
theorem integrable_and_normalized_nested_le_original_layer
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ)
    (hQ : Measurable Q) (B R : ℝ) (hR : 0 ≤ R)
    (bound : ∀ state, |Q state| ≤ B)
    (support : ∀ originalState, Q originalState ≠ 0 →
      (∀ edge : data.incidence.Edge, ‖(originalState.1 edge).2‖ ≤ R) ∧
      originalState.2 ∈ definition73RealAssociatedTimeDomain data.layers tau) :
    let Free := (generalCutOutputData data wellFormed {F} true).incidence
    let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
    let wholePresentations := generalCutOriginalBranchPresentationFamily
      wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
    let freePresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} true wholePresentations
    let fixedPresentations := generalCutOutputBranchPresentationFamily
      data wellFormed {F} false wholePresentations
    let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
      (originalRankWholeCutSchedule data wellFormed {F} schedule)
    let firstFixed : Definition73FixedEdge data.incidence :=
      ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
    let z₁ := originalFixed firstFixed
    let H := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
      let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
        (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
          (definition73RestrictStarPhase d Free freeState.1))
      let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
      ∫ fixedState,
        Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
        ∂retainedFixedTopKernel fixedSchedule
          (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
          fixedPresentations epsilon fixedTop
    let source := retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)
    let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
    let K := (ENNReal.ofReal (2 * R) * ENNReal.ofReal B) *
      (HardSphere.collisionSphereMeasure d Set.univ *
        volume (Metric.closedBall (0 : Velocity d) R)) * ENNReal.ofReal (tau.1 : ℝ)
    Integrable H source ∧
      ENNReal.ofReal factor * (∫⁻ freeState, ENNReal.ofReal |H freeState| ∂source) ≤ K ∧
      |factor * ∫ freeState, H freeState ∂source| ≤ K.toReal := by
  let Free := (generalCutOutputData data wellFormed {F} true).incidence
  let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let freePath :=
    (generalCutOutputData_wellFormed data wellFormed {F} true).linePathWellFormed
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  let oneFree := actual_output_atomCount data wellFormed F G different exhaustive true
  let atom := freeSchedule.atomAt (Fin.cast oneFree.symm (0 : Fin 1))
  let canonicalAtom := (generalCutOutputAtomEquiv data wellFormed {F} true).symm
    ⟨F, by simp⟩
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let lastFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations G).topEdgeAtSlot 1, (fixed_shape _).mpr (Or.inr rfl)⟩
  let z₁ := originalFixed firstFixed
  let z₇ := originalFixed lastFixed
  let H := fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d Free freeState.1))
    let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
    ∫ fixedState,
      Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))
      ∂retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop
  have jointMeasurable := measurable_integral_actual_fixed_output_original_test
    data wellFormed {F} presentations fixedSchedule epsilon hQ
  have sectionMeasurable : Measurable
      (fun freeState : Definition73AllEdgeRealAssociatedVariables d Free =>
        (originalFixed, freeState)) := measurable_const.prodMk measurable_id
  have restrictedMeasurable := jointMeasurable.comp sectionMeasurable
  have hH : Measurable H := restrictedMeasurable
  have profile (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :=
    integrable_and_abs_integral_actual_fixed_output_original_test_le
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape schedule epsilon originalFixed freeState Q hQ B bound
  have profileBound (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
      |H freeState| ≤ B := (profile freeState).2.1
  have canonical_eq : canonicalAtom = atom := by
    apply (generalCutOutputAtomEquiv data wellFormed {F} true).injective
    apply Subtype.ext
    have canonicalRead :
        (generalCutOutputAtomEquiv data wellFormed {F} true canonicalAtom).val = F := by
      simp only [canonicalAtom, Equiv.apply_symm_apply]
    have scheduledRead :
        (generalCutOutputAtomEquiv data wellFormed {F} true atom).val = F :=
      Finset.mem_singleton.mp (of_decide_eq_true
        (generalCutOutputAtomEquiv data wellFormed {F} true atom).property)
    exact canonicalRead.trans scheduledRead.symm
  have bottomShape (edge : Free.Edge) :
      Free.IsBottomEnd edge ↔
        edge = (freePresentations atom).bottomEdgeAtSlot 0 ∨
        edge = (freePresentations atom).bottomEdgeAtSlot 1 :=
    actual_output_bottom_shape data wellFormed F G exhaustive noEmpty true atom
      (freePresentations atom) edge
  have freeFixedShape (edge : Free.Edge) :
      edge ∈ Free.fixedEndEdges ↔ edge = (freePresentations atom).bottomEdgeAtSlot 0 :=
    free_output_fixed_iff_bottom_zero data wellFormed F G different presentations 1
      fixed_shape atom edge
  have supportH (freeState : Definition73AllEdgeRealAssociatedVariables d Free)
      (nonzero : H freeState ≠ 0) :
      let zFirst := freeState.1 ((freePresentations atom).bottomEdgeAtSlot 0)
      let zSecond := freeState.1 ((freePresentations atom).bottomEdgeAtSlot 1)
      ‖zFirst.2‖ ≤ R ∧ ‖zSecond.2‖ ≤ R ∧
        ∃ times : Definition73RealAtomTimes data.incidence,
          times ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          times F = freeState.2 atom ∧
          ‖zSecond.1 - z₇.1 + times G • (zSecond.2 - z₇.2)‖ ≤ epsilon := by
    have normNonzero := (profile freeState).2.2 nonzero
    have derived := actual_free_support_of_original_velocity_time_support
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule epsilon originalFixed freeState
      tau R hQ.abs.ennreal_ofReal (fun originalState absNonzero => by
        apply support originalState
        intro zero
        exact absNonzero (by simp only [zero, abs_zero, ENNReal.ofReal_zero])) normNonzero
    change
      ‖(freeState.1 ((freePresentations canonicalAtom).bottomEdgeAtSlot 0)).2‖ ≤ R ∧
      ‖(freeState.1 ((freePresentations canonicalAtom).bottomEdgeAtSlot 1)).2‖ ≤ R ∧
        ∃ times : Definition73RealAtomTimes data.incidence,
          times ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
          times F = freeState.2 canonicalAtom ∧
          ‖(freeState.1 ((freePresentations canonicalAtom).bottomEdgeAtSlot 1)).1 - z₇.1 +
            times G • ((freeState.1 ((freePresentations canonicalAtom).bottomEdgeAtSlot 1)).2 -
              z₇.2)‖ ≤ epsilon at derived
    rw [canonical_eq] at derived
    exact derived
  have supportWindow (freeState : Definition73AllEdgeRealAssociatedVariables d Free)
      (nonzero : H freeState ≠ 0) :
      ‖(freeState.1 ((freePresentations atom).bottomEdgeAtSlot 0)).2‖ ≤ R ∧
      ‖(freeState.1 ((freePresentations atom).bottomEdgeAtSlot 1)).2‖ ≤ R ∧
        freeState.2 atom ∈ Set.Icc (definition75AtomLayerLowerTime data.layers tau F)
          (definition75AtomLayerUpperTime data.layers tau F) := by
    obtain ⟨speed0, speed1, times, domain, clock, _contact⟩ := supportH freeState nonzero
    have window := domain.1 F
    rw [clock] at window
    exact ⟨speed0, speed1, window.1.le, window.2.le⟩
  have hB : 0 ≤ B :=
    (abs_nonneg (Q (fun _ => 0, fun _ => 0))).trans (bound _)
  have width : definition75AtomLayerUpperTime data.layers tau F -
      definition75AtomLayerLowerTime data.layers tau F = (tau.1 : ℝ) := by
    dsimp only [definition75AtomLayerUpperTime, definition75AtomLayerLowerTime]
    ring
  let tstar := (definition75AtomLayerLowerTime data.layers tau F +
    definition75AtomLayerUpperTime data.layers tau F) / 2
  let delta := (tau.1 : ℝ) / 2
  have left : tstar - delta = definition75AtomLayerLowerTime data.layers tau F := by
    dsimp only [tstar, delta]
    linarith [width]
  have right : tstar + delta = definition75AtomLayerUpperTime data.layers tau F := by
    dsimp only [tstar, delta]
    linarith [width]
  have hdelta : 0 ≤ delta := div_nonneg (NNReal.coe_nonneg tau.1) (by norm_num)
  have gain := ActualOneFixedTimeWindowBound.retainedFixedBottom_bound_of_original_time_support
    hd freeSchedule freePath freePresentations oneFree bottomShape freeFixedShape he
    (fun _ => z₁) H hH B tstar delta R R hB hdelta hR hR profileBound
    (fun freeState nonzero => by
      obtain ⟨speed0, speed1, clock⟩ := supportWindow freeState nonzero
      refine ⟨?_, ?_, ?_⟩
      · simpa only [left, right] using clock
      · simpa only [Metric.mem_closedBall, dist_zero_right] using speed0
      · simpa only [Metric.mem_closedBall, dist_zero_right] using speed1)
  have windowVolume : volume (Set.Icc (tstar - delta) (tstar + delta)) =
      ENNReal.ofReal (tau.1 : ℝ) := by
    rw [left, right, Real.volume_Icc, width]
  have fixedTopShape (edge : Fixed.Edge) :
      edge ∈ Fixed.fixedEndEdges ↔ Fixed.IsTopEnd edge :=
    fixed_output_fixed_iff_top data wellFormed F G different exhaustive presentations
      0 1 bond bondForm uniqueBond firstBond secondBond fixed_shape edge
  have fixedFactor : definition73AssociatedEpsilonFactor d Fixed epsilon = 1 :=
    ActualTwoFixedTopNormalization.associatedEpsilonFactor_eq_one
      fixedPath fixedPresentations fixedTopShape epsilon
  have freeFactor : definition73AssociatedEpsilonFactor d Free epsilon =
      definition73AssociatedEpsilonFactor d data.incidence epsilon := by
    have factorProduct := generalCutOutput_associatedEpsilonFactor_mul
      data wellFormed {F} d he.ne'
    change definition73AssociatedEpsilonFactor d Free epsilon *
      definition73AssociatedEpsilonFactor d Fixed epsilon =
        definition73AssociatedEpsilonFactor d data.incidence epsilon at factorProduct
    rw [fixedFactor, mul_one] at factorProduct
    exact factorProduct
  let K := (ENNReal.ofReal (2 * R) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)) * ENNReal.ofReal (tau.1 : ℝ)
  have coefficient : ENNReal.ofReal B * ENNReal.ofReal (R + R) *
      volume (Set.Icc (tstar - delta) (tstar + delta)) *
      HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R) = K := by
    rw [windowVolume, ← two_mul]
    dsimp only [K]
    ac_rfl
  have lower := gain.1
  rw [freeFactor, coefficient] at lower
  refine ⟨gain.2.1, lower, ?_⟩
  have positiveFactor : 0 < definition73AssociatedEpsilonFactor d data.incidence epsilon :=
    zpow_pos he _
  have finiteK : K ≠ ∞ := by
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (measure_ne_top _ _) measure_closedBall_lt_top.ne))
      ENNReal.ofReal_ne_top
  calc
    _ ≤ (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ freeState, ENNReal.ofReal |H freeState|
          ∂retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁))).toReal := by
      rw [abs_mul, abs_of_pos positiveFactor, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal positiveFactor.le]
      apply mul_le_mul_of_nonneg_left _ positiveFactor.le
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_lintegral_norm
          (μ := retainedFixedBottomKernel freeSchedule freePresentations epsilon (fun _ => z₁)) H)
    _ ≤ K.toReal := ENNReal.toReal_mono finiteK lower

/-- The SAME original signed test has a finite native JOINT strong-close
bound. The boundary-weighted identity, not an assumed conditional-fiber
identity, supplies the close-region restriction before the L1 conclusion. -/
theorem integrable_and_abs_normalized_jointIntegral_le_pair_volume
    {d : ℕ} (data : MoleculeData) (wellFormed : data.WellFormed)
    (F G : data.incidence.Atom) (different : F ≠ G)
    (exhaustive : ∀ atom : data.incidence.Atom, atom = F ∨ atom = G)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (bond : data.incidence.Edge)
    (bondForm : data.incidence.edgeForm bond = .bond)
    (uniqueBond : ∀ edge : data.incidence.Edge,
      data.incidence.edgeForm edge = .bond → edge = bond)
    (firstBond : (presentations F).bottomEdgeAtSlot 1 = bond)
    (secondBond : (presentations G).topEdgeAtSlot 0 = bond)
    (fixed_shape : ∀ edge : data.incidence.Edge,
      edge ∈ data.incidence.fixedEndEdges ↔
        edge = (presentations F).bottomEdgeAtSlot 0 ∨
        edge = (presentations G).topEdgeAtSlot 1)
    (noEmpty : ∀ edge : data.incidence.Edge, data.incidence.edgeForm edge ≠ .emptyEnd)
    (schedule : data.incidence.Definition73AtomLinearization)
    (hd : 0 < d) {epsilon : ℝ} (he : 0 < epsilon)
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
  let Free := (generalCutOutputData data wellFormed {F} true).incidence
  let Fixed := (generalCutOutputData data wellFormed {F} false).incidence
  let wholePresentations := generalCutOriginalBranchPresentationFamily
    wellFormed.linePathWellFormed wellFormed.parentAcyclic {F} presentations
  let freePresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} true wholePresentations
  let fixedPresentations := generalCutOutputBranchPresentationFamily
    data wellFormed {F} false wholePresentations
  let freeSchedule := generalCutOutputSchedule data wellFormed {F} true
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedSchedule := generalCutOutputSchedule data wellFormed {F} false
    (originalRankWholeCutSchedule data wellFormed {F} schedule)
  let fixedPath :=
    (generalCutOutputData_wellFormed data wellFormed {F} false).linePathWellFormed
  let firstFixed : Definition73FixedEdge data.incidence :=
    ⟨(presentations F).bottomEdgeAtSlot 0, (fixed_shape _).mpr (Or.inl rfl)⟩
  let freeSource := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
    retainedFixedBottomKernel freeSchedule freePresentations epsilon
      (fun _ => originalFixed firstFixed)
  let fixedSource := fun (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) =>
    let parameters := generalCutOutputFixedParameters data wellFormed {F} d false
      (generalCutFixedPhaseFromFree data wellFormed {F} d originalFixed
        (definition73RestrictStarPhase d Free freeState.1))
    let fixedTop : FixedTopPhase d Fixed := fun edge => parameters ⟨edge.1.1, edge.2⟩
    retainedFixedTopKernel fixedSchedule fixedPath fixedPresentations epsilon fixedTop
  let H := fun (originalFixed : Definition73FixedPhaseConfiguration d data.incidence)
      (freeState : Definition73AllEdgeRealAssociatedVariables d Free) =>
    ∫ fixedState, |Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))|
      ∂fixedSource originalFixed freeState
  let density := fun originalFixed : Definition73FixedPhaseConfiguration d data.incidence =>
    ∫⁻ freeState, ∫⁻ fixedState,
      ENNReal.ofReal |Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))|
      ∂fixedSource originalFixed freeState ∂freeSource originalFixed
  let source := schedule.definition73ScheduledRegularJointMeasure (d := d)
    presentations epsilon
  let factor := definition73AssociatedEpsilonFactor d data.incidence epsilon
  let K := (ENNReal.ofReal (2 * Rv) * ENNReal.ofReal B) *
    (HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) Rv)) * ENNReal.ofReal (tau.1 : ℝ)
  let P := fun state => ENNReal.ofReal |Q state|
  have hP : Measurable P := hQ.abs.ennreal_ofReal
  have densityMeasurable : Measurable density :=
    (OrientedOriginalBoundaryRadonNikodym.measurable_and_rnDeriv_weighted_joint_fixed_eq_actual_nested_density
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd he hP).1
  have absoluteBound : ∀ state, |(|Q state|)| ≤ B := by
    intro state
    simpa only [abs_abs] using bound state
  have densityBound (fixed : Definition73FixedPhaseConfiguration d data.incidence) :
      ENNReal.ofReal factor * density fixed ≤ K := by
    have crude := integrable_and_normalized_nested_le_original_layer
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd he tau fixed
      (fun state => |Q state|) hQ.abs B Rv hRv absoluteBound
      (fun state nonzero => support state (fun zero => nonzero (by rw [zero, abs_zero])))
    have innerL1 (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
        Integrable (fun fixedState =>
          |Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))|)
          (fixedSource fixed freeState) :=
      (integrable_and_abs_integral_actual_fixed_output_original_test_le
        data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
        firstBond secondBond fixed_shape schedule epsilon fixed freeState
        (fun state => |Q state|) hQ.abs B absoluteBound).1
    have nonnegative (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
        0 ≤ H fixed freeState := integral_nonneg (fun _ => abs_nonneg _)
    have innerConversion (freeState : Definition73AllEdgeRealAssociatedVariables d Free) :
        ENNReal.ofReal |H fixed freeState| =
          ∫⁻ fixedState,
            ENNReal.ofReal |Q (recoverOriginalCutPair data wellFormed {F} d (freeState, fixedState))|
            ∂fixedSource fixed freeState := by
      rw [abs_of_nonneg (nonnegative freeState)]
      exact ofReal_integral_eq_lintegral_ofReal (innerL1 freeState)
        (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    have conversion : (∫⁻ freeState, ENNReal.ofReal |H fixed freeState|
        ∂freeSource fixed) = density fixed := lintegral_congr innerConversion
    have estimate := crude.2.1
    change ENNReal.ofReal factor *
      (∫⁻ freeState, ENNReal.ofReal |H fixed freeState| ∂freeSource fixed) ≤ K at estimate
    rw [conversion] at estimate
    exact estimate
  let pairChart := OrientedOriginalFixedPairVolume.fixedPairChart
    data wellFormed F G presentations 1 fixed_shape d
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
  have jointLaw :=
    OrientedActualFixedBoundaryDisintegration.lintegral_joint_boundary_weight_eq_fixed_boundary_nested
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond
      firstBond secondBond fixed_shape noEmpty schedule hd he hW hP
  change (∫⁻ state, W (reader state) * P state ∂source) =
    ∫⁻ fixed : Definition73FixedPhaseConfiguration d data.incidence,
      W fixed * density fixed ∂volume at jointLaw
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
    (OrientedOriginalFixedPairVolume.measurePreserving_fixedPairChart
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

end Boltzmann.Molecule.OrdinaryMixedCrudeJointBound
