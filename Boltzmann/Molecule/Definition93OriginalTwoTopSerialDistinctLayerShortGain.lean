module

public import Boltzmann.Molecule.Definition93OriginalTwoTopSerialActualAngularSource
public import Boltzmann.Molecule.Definition93OriginalTwoTopSerialContactWitness
public import Boltzmann.Molecule.Definition93OriginalTwoTopReflectedWindows

/-!
# Original serial-bond two-fixed-top distinct-layer short-gap gain



Locked arXiv:2408.07818v3, Proposition 9.3(1), complete printed pages
78--79, especially the final distinct-original-layer paragraph on page 79.

The original fixed ends are F.top0/G.top1 and the literal serial bond
is F.bottom0=G.top0. F is C, while G may be either kind. A nonzero
actual dependent G fiber supplies ONE complete original state on which
the SAME Q is nonzero. Its original domain and short original clock gap,
with distinct original layers, put the reflected F clock in one fixed
window of native volume ofReal delta. The original time tuple is never
negated inside D, and no separate clock alignment or time window is assumed.

Only the original F.top1 speed is restricted. The actual zero/unit-Dirac
G law bounds its profile by arbitrary ENNReal B. Joint measurability of
the weighted angular profile is derived before Tonelli, preserving all
original phase coordinates, fixed values, signed clocks and normalization.
The native sphere mass, velocity-ball volume and ofReal delta occur once.

All real delta are allowed, including zero and negative totalization.
There is no source identity, contact, profile-measurability, L1 or AE
premise, and no analytic claim about regular serial O at F, unrestricted
Delta or the complete Proposition 9.3.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalTwoTopSerialDistinctLayerShortGain

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration OriginalTwoTopFixedPairVolume OrientedTwoAtomSchedule
open BackwardPrefixBase BackwardPrefixSuccessor TerminalFixedTopRawSurface
open CollisionJointReversal FixedTopContactSurface
open scoped ENNReal InnerProductSpace

noncomputable section

private theorem lintegral_backward_pair_le
    {d : ℕ} (kind : AtomKind) (epsilon : ℝ) (pair : PhasePoint d × PhasePoint d)
    (test : ℝ × (PhasePoint d × PhasePoint d) → ℝ≥0∞) (B : ℝ≥0∞)
    (bound : ∀ output, test output ≤ B) :
    (∫⁻ output, test output ∂(match kind with
      | .C => reverseContactKernel d epsilon
      | .O => (definition73RegularContactKernel d .O).comap
          (fun input : PhasePoint d × PhasePoint d => (epsilon, input))
          (measurable_const.prodMk measurable_id)) pair) ≤ B := by
  cases kind with
  | C =>
    by_cases contact : ∃ time ∈ definition73IncomingTimes
        ((reversePair pair).1.1 - (reversePair pair).2.1)
        ((reversePair pair).1.2 - (reversePair pair).2.2),
        ‖(reversePair pair).1.1 - (reversePair pair).2.1 +
          time • ((reversePair pair).1.2 - (reversePair pair).2.2)‖ = epsilon
    · obtain ⟨time, strict, radius⟩ := contact
      rw [reverseContactKernel_apply,
        definition73RegularContactKernel_eq_dirac .C (reversePair pair) strict radius,
        Measure.map_dirac' measurable_reverseOutput, lintegral_dirac]
      exact bound _
    · rw [reverseContactKernel_apply,
        definition73RegularContactKernel_eq_zero .C epsilon (reversePair pair) contact,
        Measure.map_zero, lintegral_zero_measure]
      exact bot_le
  | O =>
    change (∫⁻ output, test output
      ∂definition73RegularContactKernel d .O (epsilon, pair)) ≤ B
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

/-- Original distinct layers and a short original-clock gap give the
exact single-window gain on the ACTUAL normalized retained-top source.
The original test and supplied fixed tuple are unchanged. -/
theorem lintegral_retainedFixedTopKernel_distinct_layer_short_le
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
    (hC : data.incidence.atomKind F = .C) (hd : 0 < d)
    {epsilon : ℝ} (he : 0 < epsilon)
    (tau : PositiveLayerWidth)
    (layerDifferent : data.layers.atomLayer F ≠ data.layers.atomLayer G)
    (delta : ℝ) (fixed : FixedTopPhase d data.incidence)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞)
    (hQ : Measurable Q) (B : ℝ≥0∞) (R : ℝ) (hR : 0 ≤ R)
    (bound : ∀ state, Q state ≤ B)
    (support : ∀ state, Q state ≠ 0 →
      state.2 ∈ definition73RealAssociatedTimeDomain data.layers tau ∧
      ‖(state.1 ((presentations F).topEdgeAtSlot 1)).2‖ ≤ R ∧
      |state.2 F - state.2 G| ≤ delta) :
    let fixedF : FixedTopEdge data.incidence :=
      ⟨⟨(presentations F).topEdgeAtSlot 0,
        fixedEnd_isTopEnd data F G presentations fixed_shape _
          ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
    let c : ℝ≥0∞ := ENNReal.ofReal (‖(fixed fixedF).2‖ + R) * B
    let V : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ *
      volume (Metric.closedBall (0 : Velocity d) R)
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, Q state ∂retainedFixedTopKernel schedule
        wellFormed.linePathWellFormed presentations epsilon fixed) ≤
      (c * V) * ENNReal.ofReal delta := by
  let hp := wellFormed.linePathWellFormed
  let two := atomCount_eq_two F G different exhaustive
  let first := Fin.cast two.symm (0 : Fin 2)
  let last := Fin.cast two.symm (1 : Fin 2)
  let firstOwners := actualBottomOwnerPair schedule presentations first
  let lastOwners := actualBottomOwnerPair schedule presentations last
  let fixedF : FixedTopEdge data.incidence :=
    ⟨⟨(presentations F).topEdgeAtSlot 0,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inl rfl))⟩, (fixed_shape _).mpr (Or.inl rfl)⟩
  let fixedG : FixedTopEdge data.incidence :=
    ⟨⟨(presentations G).topEdgeAtSlot 1,
      fixedEnd_isTopEnd data F G presentations fixed_shape _
        ((fixed_shape _).mpr (Or.inr rfl))⟩, (fixed_shape _).mpr (Or.inr rfl)⟩
  let backward : AtomKind → Kernel (PhasePoint d × PhasePoint d)
      (ℝ × (PhasePoint d × PhasePoint d)) :=
    fun kind => match kind with
    | .C => reverseContactKernel d epsilon
    | .O => (definition73RegularContactKernel d .O).comap
        (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
        (measurable_const.prodMk measurable_id)
  let top := fun joint : ContactJoint d =>
    (topSplit hp).symm (fixed, fun _ => joint.2.2.2)
  let previous := fun joint : ContactJoint d =>
    Function.update (Function.update (top joint) lastOwners.1 joint.2.1.1)
      lastOwners.2 joint.2.1.2
  let boundary := fun joint : ContactJoint d => (joint.2.1.1, fixed fixedG)
  let decode := fun (joint : ContactJoint d) (backG : ℝ × (PhasePoint d × PhasePoint d)) =>
    terminalRawChart schedule hp presentations last two.symm
      (definition73GrowingHistoryAppend 1
        (definition73GrowingHistoryAppend 0
          (backwardZeroHistory hp
            (Function.update (Function.update (previous joint) firstOwners.1 backG.2.1)
              firstOwners.2 backG.2.2),
            (boundary joint, backG.1)),
          (joint.2.2, joint.1)))
  have complementMeasurable : Measurable
      (fun joint : ContactJoint d => fun _ : ComplementTopLine hp => joint.2.2.2) :=
    measurable_pi_lambda _ (fun _ => measurable_snd.snd.snd)
  have topMeasurable : Measurable top :=
    (topSplit hp).symm.measurable.comp (measurable_const.prodMk complementMeasurable)
  have previousMeasurable : Measurable previous :=
    measurable_update'.comp
      ((measurable_update'.comp (topMeasurable.prodMk measurable_snd.fst.fst)).prodMk
        measurable_snd.fst.snd)
  have boundaryMeasurable : Measurable boundary :=
    measurable_snd.fst.fst.prodMk measurable_const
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
  have testMeasurable : Measurable
      (fun input : ContactJoint d × (ℝ × (PhasePoint d × PhasePoint d)) =>
        Q (decode input.1 input.2)) := hQ.comp decodedMeasurable
  letI : IsSFiniteKernel (backward (data.incidence.atomKind G)) := by
    cases kind : data.incidence.atomKind G with
    | C => simpa only [backward, kind] using isSFiniteKernel_reverseContactKernel d epsilon
    | O =>
      letI : IsSFiniteKernel (definition73RegularContactKernel d .O) :=
        isSFiniteKernel_definition73RegularContactKernel d .O
      simpa only [backward, kind] using
        (inferInstance : IsSFiniteKernel ((definition73RegularContactKernel d .O).comap
          (fun pair : PhasePoint d × PhasePoint d => (epsilon, pair))
          (measurable_const.prodMk measurable_id)))
  let conditional := (backward (data.incidence.atomKind G)).comap boundary boundaryMeasurable
  letI : IsSFiniteKernel conditional := by dsimp only [conditional]; infer_instance
  let H := fun joint : ContactJoint d =>
    ∫⁻ backG : ℝ × (PhasePoint d × PhasePoint d), Q (decode joint backG) ∂conditional joint
  have hH : Measurable H := testMeasurable.lintegral_kernel_prod_right' (κ := conditional)
  have profile_bound (joint : ContactJoint d) : H joint ≤ B := by
    change (∫⁻ backG, Q (decode joint backG)
      ∂backward (data.incidence.atomKind G) (boundary joint)) ≤ B
    exact lintegral_backward_pair_le (data.incidence.atomKind G) epsilon
      (boundary joint) (fun backG => Q (decode joint backG)) B (fun backG => bound _)
  let z₁ : PhasePoint d := ((fixed fixedF).1, -(fixed fixedF).2)
  let second := fun (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) =>
    (z₁.1 + s • (z₁.2 - w.2) - epsilon • (w.1 : Velocity d), w.2)
  let output := fun (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) =>
    definition73SerialOutput .C epsilon (s, (z₁, second s w))
  let angularJoint := fun (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) =>
    (-s, (reversePair (output s w),
      (fixed fixedF, ((second s w).1, -(second s w).2))))
  let window := {s : ℝ | -s ∈
    DistinctLayerShortTime.shortTimeWindow data.layers tau F G delta}
  let event : Set (HardSphere.CollisionNormal d × Velocity d) :=
    Set.univ ×ˢ Metric.closedBall (0 : Velocity d) R
  have original_support (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d)
      (nonzero : H (angularJoint s w) ≠ 0) :
      s ∈ window ∧ ‖w.2‖ ≤ R := by
    have witness := OriginalTwoTopSerialContactWitness.exists_original_contact_witness_of_inner_integral_ne_zero
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty schedule epsilon fixed
      ((second s w).1, -(second s w).2) (reversePair (output s w)) (-s) Q
    have innerNonzero :
        (∫⁻ backG, Q (decode (angularJoint s w) backG)
          ∂backward (data.incidence.atomKind G) (boundary (angularJoint s w))) ≠ 0 := by
      simpa only [H, conditional, Kernel.comap_apply] using nonzero
    obtain ⟨time, _strict, _radius, reads⟩ := witness innerNonzero
    let sharedPair := ((reversePair (output s w)).1, fixed fixedG)
    let backG : ℝ × (PhasePoint d × PhasePoint d) :=
      match (generalizing := false) data.incidence.atomKind G with
      | .C => (-time, reversePair
          (definition73SerialOutput .C epsilon (time, reversePair sharedPair)))
      | .O => (time, definition73SerialOutput .O epsilon (time, sharedPair))
    let state := decode (angularJoint s w) backG
    change Q state ≠ 0 ∧
      (presentations F).incomingPhasePair state.1 = reversePair (output s w) ∧
      (presentations F).outgoingPhasePair state.1 =
        (fixed fixedF, ((second s w).1, -(second s w).2)) ∧
      state.2 F = -s ∧
      (presentations G).incomingPhasePair state.1 = backG.2 ∧
      (presentations G).outgoingPhasePair state.1 = sharedPair ∧
      state.2 G = (match data.incidence.atomKind G with | .C => -time | .O => time) ∧
      ‖sharedPair.1.1 - sharedPair.2.1 +
        state.2 G • (sharedPair.1.2 - sharedPair.2.2)‖ = epsilon at reads
    obtain ⟨qNonzero, _incomingF, outgoingF, timeF, _incomingG, _outgoingG,
      _timeG, _contact⟩ := reads
    obtain ⟨domain, topSpeed, close⟩ := support state qNonzero
    have topRead : state.1 ((presentations F).topEdgeAtSlot 1) =
        ((second s w).1, -(second s w).2) :=
      congrArg (fun pair : PhasePoint d × PhasePoint d => pair.2) outgoingF
    have reflectedWindow :=
      OriginalTwoTopReflectedWindows.neg_time_mem_reflected_shortTimeWindow_of_mem_domain
        data.layers tau F G layerDifferent domain close
    have inWindow : s ∈ window := by
      simpa only [timeF, neg_neg] using reflectedWindow
    have inputSpeed : ‖w.2‖ ≤ R := by
      rw [topRead] at topSpeed
      simpa only [second, norm_neg] using topSpeed
    exact ⟨inWindow, inputSpeed⟩
  let mu := (HardSphere.collisionSphereMeasure d).prod (volume : Measure (Velocity d))
  let c : ℝ≥0∞ := ENNReal.ofReal (‖(fixed fixedF).2‖ + R) * B
  let V : ℝ≥0∞ := HardSphere.collisionSphereMeasure d Set.univ *
    volume (Metric.closedBall (0 : Velocity d) R)
  have event_volume : mu event = V := Measure.prod_prod _ _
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
  have pointwise (s : ℝ) (w : HardSphere.CollisionNormal d × Velocity d) :
      integrand s w ≤ c := by
    by_cases zero : H (angularJoint s w) = 0
    · simp only [integrand, zero, mul_zero]
      exact bot_le
    · have speed : ‖w.2‖ ≤ R := (original_support s w zero).2
      have inner_bound : |⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ| ≤ ‖z₁.2 - w.2‖ := by
        simpa only [HardSphere.CollisionNormal.norm_coe, mul_one] using
          abs_real_inner_le_norm (z₁.2 - w.2) (w.1 : Velocity d)
      have flux : -min ⟪z₁.2 - w.2, (w.1 : Velocity d)⟫_ℝ 0 ≤ ‖z₁.2‖ + R := by
        rw [← max_neg_neg, neg_zero]
        exact max_le
          (((neg_le_abs _).trans inner_bound).trans
            ((norm_sub_le _ _).trans (add_le_add le_rfl speed)))
          (add_nonneg (norm_nonneg _) hR)
      have weighted := mul_le_mul' (ENNReal.ofReal_le_ofReal flux)
        (profile_bound (angularJoint s w))
      simpa only [integrand, c, z₁, norm_neg] using weighted
  have slice_bound (s : ℝ) :
      (∫⁻ w, integrand s w ∂mu) ≤ window.indicator (fun _ => c * V) s := by
    by_cases good : s ∈ window
    · rw [Set.indicator_of_mem good]
      have supported (w : HardSphere.CollisionNormal d × Velocity d)
          (nonzero : integrand s w ≠ 0) : w ∈ event := by
        have profileNonzero : H (angularJoint s w) ≠ 0 := by
          intro zero
          exact nonzero (by simp only [integrand, zero, mul_zero])
        have speed := (original_support s w profileNonzero).2
        exact ⟨Set.mem_univ _, by simpa only [Metric.mem_closedBall, dist_zero_right] using speed⟩
      have majorant := lintegral_le_const_mul_of_support mu event (integrand s) c
        (pointwise s) supported
      simpa only [event_volume] using majorant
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
  have windowFacts :=
    OriginalTwoTopReflectedWindows.reflected_shortTimeWindow_measurable_volume
      data.layers tau F G delta
  have windowMeasurable : MeasurableSet window := windowFacts.1
  have windowVolume : volume window = ENNReal.ofReal delta := windowFacts.2
  have source :=
    OriginalTwoTopSerialActualAngularSource.lintegral_retainedFixedTopKernel_normalized_reflected_angular
      data wellFormed F G different exhaustive presentations bond bondForm uniqueBond firstBond
      secondBond fixed_shape noEmpty schedule hC hd he fixed hQ
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, Q state ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) =
    ∫⁻ v₂ : Velocity d, ∫⁻ s : ℝ, ∫⁻ omega : HardSphere.CollisionNormal d,
      integrand s (omega, v₂) ∂HardSphere.collisionSphereMeasure d at source
  change ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
      (∫⁻ state, Q state ∂retainedFixedTopKernel schedule hp presentations epsilon fixed) ≤
    (c * V) * ENNReal.ofReal delta
  rw [source]
  calc
    _ = ∫⁻ s : ℝ, ∫⁻ v₂ : Velocity d, ∫⁻ omega : HardSphere.CollisionNormal d,
        integrand s (omega, v₂) ∂HardSphere.collisionSphereMeasure d :=
      lintegral_lintegral_swap timeVelocityMeasurable.aemeasurable
    _ = ∫⁻ s : ℝ, ∫⁻ w, integrand s w ∂mu := by
      apply lintegral_congr
      intro s
      exact (lintegral_prod_symm (integrand s) (sliceMeasurable s).aemeasurable).symm
    _ ≤ ∫⁻ s : ℝ, window.indicator (fun _ => c * V) s := lintegral_mono slice_bound
    _ = (c * V) * volume window := lintegral_indicator_const windowMeasurable (c * V)
    _ = _ := by rw [windowVolume]

end

end Boltzmann.Molecule.OriginalTwoTopSerialDistinctLayerShortGain
