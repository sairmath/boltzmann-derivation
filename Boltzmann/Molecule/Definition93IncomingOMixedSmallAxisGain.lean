module

public import Boltzmann.Molecule.Definition93IncomingOMixedReflectedSmallAxis
public import Boltzmann.Molecule.Definition93IncomingOMixedActualAngularSource
public import Boltzmann.Molecule.Definition93OriginalTwoTopReflectedWindows
public import Boltzmann.HardSphere.PerpendicularVelocityVolume
public import Boltzmann.HardSphere.SmallSpeedPowerCoefficient

/-!
# Original incoming mixed small-axis gain, with literal slot coefficients



Locked arXiv:2408.07818v3, Proposition 9.3(1), complete printed pages
78--79, the small-axis and small-relative-speed deduction from (9.29).

The actual original mixed density keeps fixed F.top0/G.bottom1, F=C,
G=O and either F bottom bond slot. ONE nonzero actual G fiber, through
C1135, supplies the same original Q-support state, original D, both clocks
and the small selected velocity constraint. The actual decoder readback
on THAT state supplies the original F.top1 speed bound.

For slot zero the normal scalar bounds the collision flux itself by
delta=(3+T)*epsilon^(1-2*upsilon). Its coefficient is the full native sphere
mass times the velocity-ball volume. For slot one the flux retains
norm(fixedF.v)+R, and the existing native perpendicular-cylinder bound
gives (2R)*(2delta)^(d-1). The public coefficient is genuinely piecewise;
the two mechanisms are not identified or summed. Only the second slot
needs d>=2. Real-power comparison retains the full 3+T factors and the
endpoints upsilon=0, upsilon=1/3, epsilon=1 and R=0.

The complete original test and terminal decoder are unchanged. The actual
O zero/unit-Dirac law bounds its profile even when B is infinite. Tonelli
is applied only to the proved-measurable weighted integrand. No contact,
source law, profile measurability, alignment, AE, L1, selected output-speed
or individual fixed-speed bound is supplied. No original-domain reversal,
retained-TOP retagging or physical conditional-fiber identity is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.IncomingOMixedSmallAxisGain

open Classical MeasureTheory ProbabilityTheory
open IncomingOMixedTopChart IncomingOMixedFixedPairVolume OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor RegularJointBackwardAssembly
open TerminalFixedTopRawSurface CollisionJointReversal FixedTopContactSurface
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem lintegral_O_pair_le
    {d : ℕ} (epsilon : ℝ) (pair : PhasePoint d × PhasePoint d)
    (test : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞) (B : ℝ≥0∞)
    (bound : ∀ output, test output ≤ B) :
    (∫⁻ output, test output ∂definition73RegularContactKernel d .O (epsilon, pair)) ≤ B := by
  by_cases contact : ∃ time ∈ definition73IncomingTimes
      (pair.1.1 - pair.2.1) (pair.1.2 - pair.2.2),
      ‖pair.1.1 - pair.2.1 + time • (pair.1.2 - pair.2.2)‖ = epsilon
  · obtain ⟨time, strict, radius⟩ := contact
    rw [definition73RegularContactKernel_eq_dirac .O pair strict radius, lintegral_dirac]
    exact bound _
  · rw [definition73RegularContactKernel_eq_zero .O epsilon pair contact,
      lintegral_zero_measure]
    exact bot_le

private theorem lintegral_le_const_mul_of_support
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (event : Set X) (f : X → ℝ≥0∞) (c : ℝ≥0∞)
    (bound : ∀ x, f x ≤ c) (support : ∀ x, f x ≠ 0 → x ∈ event) :
    (∫⁻ x, f x ∂mu) ≤ c * mu event := by
  have contained : Function.support f ⊆ event := by
    intro x hx
    exact support x hx
  calc
    _ = ∫⁻ x in event, f x ∂mu :=
      (setLIntegral_eq_of_support_subset contained).symm
    _ ≤ ∫⁻ _x in event, c ∂mu := lintegral_mono bound
    _ = _ := setLIntegral_const event c

/-- The normalized actual native mixed density has the exact small-axis
gain for either bond slot. Slot zero uses small normal flux; slot one uses
a transverse velocity cylinder, with its own unchanged coefficient. -/
theorem lintegral_backward_density_small_axis_le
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
    (hd : 0 < d) (hd_perp : slot = 1 → 2 ≤ d)
    {epsilon : ℝ} (he : 0 < epsilon) (heOne : epsilon ≤ 1)
    (upsilon : ℝ) (hupsilon : 0 ≤ upsilon ∧ upsilon ≤ 1 / 3)
    (tau : PositiveLayerWidth) (fixed : Definition73FixedPhaseConfiguration d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) (B : ℝ≥0∞) (R : ℝ) (hR : 0 ≤ R)
    (small_speed :
      let fixedPair := (fixedPairChart data wellFormed F G presentations fixed_shape d) fixed
      let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ);
      (2 * max 1 T) * ‖fixedPair.1.2 - fixedPair.2.2‖ < epsilon ^ (1 - upsilon))
    (bound : ∀ state, Q state ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ R ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
          (state.1 ((presentations G).bottomEdgeAtSlot 1)).1 +
        state.2 F • ((state.1 ((presentations F).topEdgeAtSlot 0)).2 -
          (state.1 ((presentations G).bottomEdgeAtSlot 1)).2)‖ <
        epsilon ^ (1 - upsilon) / 2 ∧
      (epsilon ^ (1 - upsilon) ≤
        max ‖(state.1 ((presentations F).topEdgeAtSlot 0)).1 -
            (state.1 ((presentations G).bottomEdgeAtSlot 1)).1‖
          ‖(state.1 ((presentations F).topEdgeAtSlot 0)).2 -
            (state.1 ((presentations G).bottomEdgeAtSlot 1)).2‖ ∨
        epsilon ^ upsilon ≤ |state.2 F - state.2 G|)) :
    let topChart := originalTopTripleChart data wellFormed F G different exhaustive
      presentations bond bondForm uniqueBond secondBond noEmpty d
    let fixedPair := (fixedPairChart data wellFormed F G presentations fixed_shape d) fixed
    let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
    let sphereMass := HardSphere.collisionSphereMeasure d Set.univ
    let c : ℝ≥0∞ := ENNReal.ofReal (‖fixedPair.1.2‖ + R) * B
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ free : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule wellFormed.linePathWellFormed presentations epsilon
          (topChart.symm (fixedPair.1, (free, fixedPair.2)))
        ∂(volume : Measure (PhasePoint d))) ≤
      if slot = 0 then
        ENNReal.ofReal (epsilon ^ upsilon) * ENNReal.ofReal (3 + T) * B *
          (sphereMass * volume (Metric.closedBall (0 : Velocity d) R)) *
          ENNReal.ofReal (tau.1 : ℝ)
      else
        c * ENNReal.ofReal (epsilon ^ upsilon) * sphereMass *
          ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) *
          ENNReal.ofReal (tau.1 : ℝ) := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let topChart := originalTopTripleChart data wellFormed F G different exhaustive
    presentations bond bondForm uniqueBond secondBond noEmpty d
  let fixedChart := fixedPairChart data wellFormed F G presentations fixed_shape d
  let fixedPair := fixedChart fixed
  let backwardG := (definition73RegularContactKernel d .O).comap
    (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
    (measurable_const.prodMk measurable_id)
  let top := fun joint : ContactJoint d =>
    topChart.symm (fixedPair.1, (joint.2.2.2, fixedPair.2))
  let previous := fun joint : ContactJoint d =>
    Function.update (Function.update (top joint) lastOwners.1 joint.2.1.1)
      lastOwners.2 joint.2.1.2
  let boundary := fun joint : ContactJoint d =>
    (definition73PhasePairAtSlot joint.2.1 slot, fixedPair.2)
  let decode := fun (joint : ContactJoint d) (backG : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp
            (Function.update (Function.update (previous joint) firstOwners.1 backG.2.1)
              firstOwners.2 backG.2.2),
            (boundary joint, backG.1)),
          (joint.2.2, joint.1)))
  have topCoordinatesMeasurable : Measurable (fun joint : ContactJoint d =>
      (fixedPair.1, (joint.2.2.2, fixedPair.2))) :=
    measurable_const.prodMk (measurable_snd.snd.snd.prodMk measurable_const)
  have topMeasurable := topChart.symm.measurable.comp topCoordinatesMeasurable
  change Measurable top at topMeasurable
  have previousMeasurable : Measurable previous :=
    measurable_update'.comp
      ((measurable_update'.comp (topMeasurable.prodMk measurable_snd.fst.fst)).prodMk
        measurable_snd.fst.snd)
  have boundaryMeasurable : Measurable boundary := by
    unfold boundary definition73PhasePairAtSlot
    split_ifs
    · exact measurable_snd.fst.fst.prodMk measurable_const
    · exact measurable_snd.fst.snd.prodMk measurable_const
  let bottom := fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    Function.update (Function.update (previous input.1) firstOwners.1 input.2.2.1)
      firstOwners.2 input.2.2.2
  have bottomMeasurable : Measurable bottom :=
    measurable_update'.comp
      ((measurable_update'.comp
        ((previousMeasurable.comp measurable_fst).prodMk measurable_snd.snd.fst)).prodMk
        measurable_snd.snd.snd)
  let past := fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    definition73GrowingHistoryAppend 0
      (backwardZeroHistory hp (bottom input), (boundary input.1, input.2.1))
  have pastMeasurable : Measurable past :=
    (measurable_definition73GrowingHistoryAppend 0).comp
      (((measurable_backwardZeroHistory hp).comp bottomMeasurable).prodMk
        ((boundaryMeasurable.comp measurable_fst).prodMk measurable_snd.fst))
  let full := fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    definition73GrowingHistoryAppend 1 (past input, (input.1.2.2, input.1.1))
  have fullMeasurable : Measurable full :=
    (measurable_definition73GrowingHistoryAppend 1).comp
      (pastMeasurable.prodMk (measurable_fst.snd.snd.prodMk measurable_fst.fst))
  have decodedMeasurable :=
    (terminalRawChart schedule hp presentations last two.symm).measurable.comp fullMeasurable
  have testMeasurable := hQ.comp decodedMeasurable
  change Measurable (fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
    Q (decode input.1 input.2)) at testMeasurable
  letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
    isSFiniteKernel_definition73RegularContactKernel d .O
  letI : IsSFiniteKernel backwardG := by dsimp only [backwardG]; infer_instance
  let conditional := backwardG.comap boundary boundaryMeasurable
  letI : IsSFiniteKernel conditional := by dsimp only [conditional]; infer_instance
  let H := fun joint : ContactJoint d =>
    ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d), Q (decode joint backG) ∂conditional joint
  have hH : Measurable H := testMeasurable.lintegral_kernel_prod_right' (κ := conditional)
  have profile_bound (joint : ContactJoint d) : H joint ≤ B := by
    change (∫⁻ backG, Q (decode joint backG)
      ∂definition73RegularContactKernel d .O (epsilon, boundary joint)) ≤ B
    exact lintegral_O_pair_le epsilon (boundary joint)
      (fun backG => Q (decode joint backG)) B (fun backG => bound _)
  let z₁ : PhasePoint d := (fixedPair.1.1, -fixedPair.1.2)
  let second := fun (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) =>
    (z₁.1 + s • (z₁.2 - w.2) - epsilon • (w.1 : Velocity d), w.2)
  let output := fun (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) =>
    definition73SerialOutput .C epsilon (s, (z₁, second s w))
  let selected := fun (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) =>
    definition73PhasePairAtSlot (output s w) slot
  let angularJoint := fun (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) =>
    (-s, (reversePair (output s w),
      (fixedPair.1, ((second s w).1, -(second s w).2))))
  let window := Set.Icc (-definition75AtomLayerUpperTime data.layers tau F)
    (-definition75AtomLayerLowerTime data.layers tau F)
  let T : ℝ := max 1 (data.layers.bounds.ellHi : ℝ) * (tau.1 : ℝ)
  let delta : ℝ := (3 + T) * epsilon ^ (1 - 2 * upsilon)
  have hT : 0 ≤ T := mul_nonneg
    (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _))
    (NNReal.coe_nonneg tau.1)
  have hdelta : 0 ≤ delta :=
    mul_nonneg (by positivity) (Real.rpow_pos_of_pos he _).le
  have original_support (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d)
      (nonzero : H (angularJoint s w) ≠ 0) :
      s ∈ window ∧ ‖w.2‖ ≤ R ∧
      (slot = 0 → |⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ| ≤ delta) ∧
      (slot = 1 → ‖(z₁.2 - w.2) -
        ⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ • (w.1 : Velocity d)‖ ≤ delta) := by
    have geometric :=
      IncomingOMixedReflectedSmallAxis.original_gap_and_velocity_constraints_of_inner_ne_zero
        data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
        firstBond secondBond fixed_shape noEmpty schedule hC hO he heOne upsilon hupsilon.1
        tau fixed Q (fun state qNonzero => ⟨(support state qNonzero).1,
          (support state qNonzero).2.2⟩) s w.1 w.2
    simp only [hC] at geometric
    have innerNonzero :
        (∫⁻ backG, Q (decode (angularJoint s w) backG)
          ∂definition73RegularContactKernel d (data.incidence.atomKind G)
            (epsilon, boundary (angularJoint s w))) ≠ 0 := by
      simpa only [hO, H, conditional, backwardG, Kernel.comap_apply] using nonzero
    obtain ⟨time, properties⟩ := geometric small_speed innerNonzero
    let sharedPair :=
      (definition73PhasePairAtSlot (reversePair (output s w)) slot, fixedPair.2)
    let state := decode (angularJoint s w) (time, sharedPair)
    change Q state ≠ 0 ∧
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      state.2 F = -s ∧ state.2 G = time ∧
      state.1 ((presentations F).topEdgeAtSlot 0) = fixedPair.1 ∧
      state.1 ((presentations G).bottomEdgeAtSlot 1) = fixedPair.2 ∧
      epsilon ^ upsilon ≤ |state.2 F - state.2 G| ∧
      ‖-(selected s w).2 - fixedPair.1.2‖ ≤ delta ∧
      (slot = 0 → |⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ| ≤ delta) ∧
      (slot = 1 → ‖(z₁.2 - w.2) -
        ⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ • (w.1 : Velocity d)‖ ≤ delta)
      at properties
    obtain ⟨qNonzero, domain, timeF, _timeG, _firstRead, _lastRead, _gap,
      _selectedGap, normal, transverse⟩ := properties
    have rawReads := IncomingOMixedRawReadback.terminalRawChart_two_contact_readbacks
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond
      firstBond secondBond noEmpty schedule
      (fixedPair.1, (((second s w).1, -(second s w).2), fixedPair.2))
      (reversePair (output s w)) sharedPair (-s) time
    have outgoingF := rawReads.2.1
    change (presentations F).outgoingPhasePair state.1 =
      (fixedPair.1, ((second s w).1, -(second s w).2)) at outgoingF
    have topRead : state.1 ((presentations F).topEdgeAtSlot 1) =
        ((second s w).1, -(second s w).2) :=
      congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2) outgoingF
    have speed := (support state qNonzero).2.1
    have inputSpeed : ‖w.2‖ ≤ R := by
      rw [topRead] at speed
      simpa only [second, norm_neg] using speed
    have reflectedWindow :=
      OriginalTwoTopReflectedWindows.reflected_layer_window_of_mem_domain data.layers tau F domain
    have inWindow : s ∈ window := by
      simpa only [timeF, neg_neg] using reflectedWindow.1
    exact ⟨inWindow, inputSpeed, normal, transverse⟩
  let mu := (HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))
  let sphereMass := HardSphere.collisionSphereMeasure d Set.univ
  let c₀ : ℝ≥0∞ := ENNReal.ofReal delta * B
  let V₀ : ℝ≥0∞ := sphereMass * volume (Metric.closedBall (0 : Velocity d) R)
  let c : ℝ≥0∞ := ENNReal.ofReal (‖fixedPair.1.2‖ + R) * B
  let V : ℝ≥0∞ := ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * delta) ^ (d - 1)
  let K : ℝ≥0∞ := if slot = 0 then c₀ * V₀ else (c * V) * sphereMass
  let event : Set (HardSphere.CollisionNormal d × Velocity d) :=
    Set.univ ×ˢ Metric.closedBall (0 : Velocity d) R
  let region := fun omega : HardSphere.CollisionNormal d =>
    {v : Velocity d | ‖v‖ ≤ R ∧
      ‖(z₁.2 - v) - ⟪z₁.2 - v, (omega : Velocity d)⟫_ℝ •
        (omega : Velocity d)‖ ≤ delta}
  let integrand := fun (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) =>
    ENNReal.ofReal (-min ⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ 0) * H (angularJoint s w)
  have secondMeasurable : Measurable
      (fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) => second p.1 p.2) := by
    dsimp only [second]
    fun_prop
  have outputMeasurable : Measurable
      (fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) => output p.1 p.2) :=
    (continuous_definition73SerialOutput .C epsilon).measurable.comp
      (measurable_fst.prodMk (measurable_const.prodMk secondMeasurable))
  have angularMeasurable : Measurable
      (fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) => angularJoint p.1 p.2) :=
    measurable_fst.neg.prodMk
      ((measurable_reversePair.comp outputMeasurable).prodMk
        (measurable_const.prodMk (secondMeasurable.fst.prodMk secondMeasurable.snd.neg)))
  have integrandMeasurable : Measurable (Function.uncurry integrand) := by
    have fluxMeasurable : Measurable
        (fun p : ℝ × (HardSphere.CollisionNormal d × Velocity d) =>
          ENNReal.ofReal (-min ⟪z₁.2 - p.2.2, (p.2.1 : Velocity d)⟫_ℝ 0)) := by
      fun_prop
    exact fluxMeasurable.mul (hH.comp angularMeasurable)
  have sliceMeasurable (s : ℝ) : Measurable (integrand s) := by
    have sectionMeasurable : Measurable
        (fun w : HardSphere.CollisionNormal d × Velocity d => (s, w)) :=
      measurable_const.prodMk measurable_id
    have composed := integrandMeasurable.comp sectionMeasurable
    exact composed
  have normal_pointwise (firstSlot : slot = 0) (s : ℝ)
      (w : HardSphere.CollisionNormal d × Velocity d) : integrand s w ≤ c₀ := by
    by_cases zero : H (angularJoint s w) = 0
    · simp only [integrand, zero, mul_zero]
      exact bot_le
    · have normalSmall := (original_support s w zero).2.2.1 firstSlot
      have flux : -min ⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ 0 ≤ delta := by
        rw [← max_neg_neg, neg_zero]
        exact max_le ((neg_le_abs _).trans normalSmall) hdelta
      have weighted := mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
        (profile_bound (angularJoint s w))
      simpa only [integrand, c₀] using weighted
  have pointwise (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) :
      integrand s w ≤ c := by
    by_cases zero : H (angularJoint s w) = 0
    · simp only [integrand, zero, mul_zero]
      exact bot_le
    · have speed : ‖w.2‖ ≤ R := (original_support s w zero).2.1
      have inner_bound : |⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ| ≤ ‖z₁.2 - w.2‖ := by
        simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
          abs_real_inner_le_norm (z₁.2 - w.2) (w.1 : Velocity d)
      have flux : -min ⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ 0 ≤ ‖z₁.2‖ + R := by
        rw [← max_neg_neg, neg_zero]
        exact (max_le ((neg_le_abs _).trans inner_bound) (norm_nonneg _)).trans
          ((norm_sub_le _ _).trans (add_le_add le_rfl speed))
      have weighted := mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
        (profile_bound (angularJoint s w))
      simpa only [integrand, c, z₁, norm_neg] using weighted
  have region_bound (omega : HardSphere.CollisionNormal d) :
      volume (region omega) ≤ V :=
    HardSphere.PerpendicularVelocityVolume.volume_perpendicular_velocity_le
      hd omega z₁.2 R delta hR hdelta
  have velocity_bound (secondSlot : slot = 1) (s : ℝ)
      (omega : HardSphere.CollisionNormal d) :
      (∫⁻ v : Velocity d, integrand s (omega, v)) ≤ c * V := by
    have supported (v : Velocity d) (nonzero : integrand s (omega, v) ≠ 0) :
        v ∈ region omega := by
      have profileNonzero : H (angularJoint s (omega, v)) ≠ 0 := by
        intro zero
        exact nonzero (by simp only [integrand, zero, mul_zero])
      have original := original_support s (omega, v) profileNonzero
      exact ⟨original.2.1, original.2.2.2 secondSlot⟩
    exact (lintegral_le_const_mul_of_support volume (region omega)
      (fun v => integrand s (omega, v)) c (fun v => pointwise s (omega, v))
      supported).trans (mul_le_mul_right (region_bound omega) c)
  have slice_bound (s : ℝ) :
      (∫⁻ w, integrand s w ∂mu) ≤ window.indicator (fun _ => K) s := by
    by_cases good : s ∈ window
    · rw [Set.indicator_of_mem good]
      by_cases firstSlot : slot = 0
      · have event_volume : mu event = V₀ := Measure.prod_prod _ _
        have supported (w : HardSphere.CollisionNormal d × Velocity d)
            (nonzero : integrand s w ≠ 0) : w ∈ event := by
          have profileNonzero : H (angularJoint s w) ≠ 0 := by
            intro zero
            exact nonzero (by simp only [integrand, zero, mul_zero])
          have speed := (original_support s w profileNonzero).2.1
          exact ⟨Set.mem_univ _,
            by simpa only [Metric.mem_closedBall, dist_zero_right] using speed⟩
        have majorant := lintegral_le_const_mul_of_support mu event (integrand s) c₀
          (normal_pointwise firstSlot s) supported
        simpa only [K, ite_eq_left firstSlot, event_volume] using majorant
      · have secondSlot : slot = 1 := Fin.eq_one_of_ne_zero slot firstSlot
        simp only [K, ite_eq_right firstSlot]
        calc
          _ = ∫⁻ omega : HardSphere.CollisionNormal d,
              ∫⁻ v : Velocity d, integrand s (omega, v)
                ∂volume ∂HardSphere.collisionSphereMeasure d :=
            lintegral_prod (integrand s) (sliceMeasurable s).aemeasurable
          _ ≤ ∫⁻ _omega : HardSphere.CollisionNormal d, c * V
                ∂HardSphere.collisionSphereMeasure d :=
            lintegral_mono (velocity_bound secondSlot s)
          _ = _ := lintegral_const (c * V)
    · have vanishes (w : HardSphere.CollisionNormal d × Velocity d) :
          H (angularJoint s w) = 0 := by
        by_contra nonzero
        exact good (original_support s w nonzero).1
      simp only [integrand, vanishes, mul_zero, lintegral_zero]
      exact bot_le
  have reorderedMeasurable : Measurable
      (fun p : (Velocity d × ℝ) × HardSphere.CollisionNormal d =>
        integrand p.1.2 (p.2, p.1.1)) := by
    have permutationMeasurable : Measurable
        (fun p : (Velocity d × ℝ) × HardSphere.CollisionNormal d =>
          (p.1.2, (p.2, p.1.1))) :=
      (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst))
    have composed := integrandMeasurable.comp permutationMeasurable
    exact composed
  have timeVelocityMeasurable : Measurable
      (fun p : Velocity d × ℝ => ∫⁻ omega : HardSphere.CollisionNormal d,
        integrand p.2 (omega, p.1) ∂HardSphere.collisionSphereMeasure d) :=
    reorderedMeasurable.lintegral_prod_right'
  have windowVolume : volume window = ENNReal.ofReal (tau.1 : ℝ) := by
    rw [Real.volume_Icc]
    congr 1
    dsimp only [definition75AtomLayerLowerTime, definition75AtomLayerUpperTime]
    ring
  have source :=
    IncomingOMixedActualAngularSource.lintegral_backward_density_normalized_reflected_angular
      data wellFormed F G different exhaustive presentations slot bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty schedule hC hO hd he fixed hQ
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ free : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hp presentations epsilon
          (topChart.symm (fixedPair.1, (free, fixedPair.2)))
        ∂(volume : Measure (PhasePoint d))) =
    ∫⁻ v₂ : Velocity d, ∫⁻ s : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
      integrand s (omega, v₂) ∂HardSphere.collisionSphereMeasure d at source
  have intermediate :
      ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ free : PhasePoint d, ∫⁻ state, Q state
          ∂backwardRegularStateKernel schedule hp presentations epsilon
            (topChart.symm (fixedPair.1, (free, fixedPair.2)))
          ∂(volume : Measure (PhasePoint d))) ≤ K * ENNReal.ofReal (tau.1 : ℝ) := by
    rw [source]
    calc
      _ = ∫⁻ s : ℝ, ∫⁻ v₂ : Velocity d, ∫⁻ omega : HardSphere.CollisionNormal d,
          integrand s (omega, v₂) ∂HardSphere.collisionSphereMeasure d :=
        lintegral_lintegral_swap timeVelocityMeasurable.aemeasurable
      _ = ∫⁻ s : ℝ, ∫⁻ w, integrand s w ∂mu := by
        apply lintegral_congr
        intro s
        exact (lintegral_prod_symm (integrand s) (sliceMeasurable s).aemeasurable).symm
      _ ≤ ∫⁻ s : ℝ, window.indicator (fun _ => K) s := lintegral_mono slice_bound
      _ = K * volume window := lintegral_indicator_const measurableSet_Icc K
      _ = _ := by rw [windowVolume]
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ free : PhasePoint d, ∫⁻ state, Q state
        ∂backwardRegularStateKernel schedule hp presentations epsilon
          (topChart.symm (fixedPair.1, (free, fixedPair.2)))
        ∂(volume : Measure (PhasePoint d))) ≤
    if slot = 0 then
      ENNReal.ofReal (epsilon ^ upsilon) * ENNReal.ofReal (3 + T) * B * V₀ *
        ENNReal.ofReal (tau.1 : ℝ)
    else
      c * ENNReal.ofReal (epsilon ^ upsilon) * sphereMass *
        ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) *
        ENNReal.ofReal (tau.1 : ℝ)
  by_cases firstSlot : slot = 0
  · rw [ite_eq_left firstSlot]
    simp only [K, ite_eq_left firstSlot] at intermediate
    have delta_le : delta ≤ (3 + T) * epsilon ^ upsilon :=
      HardSphere.SmallSpeedPowerCoefficient.small_speed_radius_le
        epsilon upsilon T he heOne hupsilon hT
    have deltaPower : ENNReal.ofReal delta ≤
        ENNReal.ofReal (epsilon ^ upsilon) * ENNReal.ofReal (3 + T) := by
      calc
        _ ≤ ENNReal.ofReal ((3 + T) * epsilon ^ upsilon) :=
          ENNReal.ofReal_le_ofReal delta_le
        _ = _ := by
          rw [ENNReal.ofReal_mul (show 0 ≤ 3 + T by positivity), mul_comm]
    exact intermediate.trans
      (mul_le_mul' (mul_le_mul' (mul_le_mul' deltaPower le_rfl) le_rfl) le_rfl)
  · rw [ite_eq_right firstSlot]
    simp only [K, ite_eq_right firstSlot] at intermediate
    have secondSlot : slot = 1 := Fin.eq_one_of_ne_zero slot firstSlot
    have realPower :=
      HardSphere.SmallSpeedPowerCoefficient.small_speed_transverse_power_le
        (hd_perp secondSlot) epsilon upsilon T he heOne hupsilon hT
    have radiusPower :
        ENNReal.ofReal (2 * delta) ^ (d - 1) ≤
          ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) * ENNReal.ofReal (epsilon ^ upsilon) := by
      have ofRealPower : ENNReal.ofReal ((2 * delta) ^ (d - 1)) ≤
          ENNReal.ofReal ((2 * (3 + T)) ^ (d - 1) * epsilon ^ upsilon) :=
        ENNReal.ofReal_le_ofReal realPower
      rw [ENNReal.ofReal_pow (show 0 ≤ 2 * delta by positivity),
        ENNReal.ofReal_mul (show 0 ≤ (2 * (3 + T)) ^ (d - 1) by positivity),
        ENNReal.ofReal_pow (show 0 ≤ 2 * (3 + T) by positivity)] at ofRealPower
      exact ofRealPower
    calc
      _ ≤ ((c * V) * sphereMass) * ENNReal.ofReal (tau.1 : ℝ) := intermediate
      _ ≤ ((c * (ENNReal.ofReal (2 * R) *
            (ENNReal.ofReal (2 * (3 + T)) ^ (d - 1) * ENNReal.ofReal (epsilon ^ upsilon)))) *
            sphereMass) * ENNReal.ofReal (tau.1 : ℝ) := by
        exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl
          (mul_le_mul' le_rfl radiusPower)) le_rfl) le_rfl
      _ = _ := by ac_rfl

end

end Boltzmann.Molecule.IncomingOMixedSmallAxisGain
