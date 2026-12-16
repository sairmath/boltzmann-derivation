module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBShift

/-!
# The every-bottom law of a leaf from its integrated joint law

Locked arXiv:2408.07818v3, Definition 7.3 (printed p. 64) and the proof of
Proposition 9.3(2) (pp. 79–81).

For a molecule with one distinguished bottom end `edge`, the regular raw
bottom-boundary laws are translated by a common phase translation
(`rawBottomBoundaryKernel_shift`, from the existing covariance of the
regular-contact equations) and are carried by their own bottom tuple
(`lintegral_raw_congr_bottom`).

`fiber_eq_of_joint` is the averaging argument. Suppose an explicit boundary
density functional `density` has

* the integrated joint law: for every measurable joint test `H` of the
  fixed tuple and the state, the source integral equals the volume integral
  of `density` over the ordered boundary pair (first the top, second the
  distinguished bottom, read by `chart`);
* translation covariance, measurability and zero at the zero test.

Then for EVERY value `beta` of the distinguished bottom phase and every
measurable test `P`, the integral over the remaining bottom ends of the raw
law at `(beta, rest)` equals the integral over the top phase of
`density P (·, beta)`. The proof tests the joint law against the
beta-recentred test averaged over a unit ball of bottom phases; nothing is
asserted almost everywhere in `beta`.

Nonclaims: no particular density is treated here; no estimate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open Classical MeasureTheory Section14RootPhaseShift
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Translation invariance of the native phase volume -/

instance phasePoint_isAddLeftInvariant :
    (volume : Measure (PhasePoint d)).IsAddLeftInvariant :=
  inferInstanceAs ((volume : Measure (Position d)).prod
    (volume : Measure (Velocity d))).IsAddLeftInvariant

/-! ## Splitting off one bottom end -/

section Split

variable {M : RawIncidence} (edge : M.BottomEnd)

/-- Reassemble a bottom tuple from the distinguished value and the others. -/
def joinAt (pair : PhasePoint d × ({other : M.BottomEnd // other ≠ edge} → PhasePoint d)) :
    Definition73BottomEndPhaseConfiguration d M :=
  fun other => if h : other = edge then pair.1 else pair.2 ⟨other, h⟩

theorem joinAt_self (pair : PhasePoint d × ({other : M.BottomEnd // other ≠ edge} → PhasePoint d)) :
    joinAt edge pair edge = pair.1 := by
  simp only [joinAt, dite_eq_left]

theorem measurable_joinAt : Measurable (joinAt (d := d) edge) := by
  apply Measurable.of_eval
  intro other
  by_cases h : other = edge
  · simp only [joinAt, h, dite_eq_left]
    exact measurable_fst
  · simp only [joinAt, dite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_snd

/-- Reassembly preserves the bottom volume (default finite-type instances). -/
theorem measurePreserving_joinAt_default :
    MeasurePreserving (joinAt (d := d) edge) ((volume : Measure (PhasePoint d)).prod volume)
      volume := by
  refine ⟨measurable_joinAt edge, ?_⟩
  symm
  refine Measure.pi_eq (fun sets measurableSets => ?_)
  rw [Measure.map_apply (measurable_joinAt edge) (MeasurableSet.univ_pi measurableSets)]
  have preimage : joinAt (d := d) edge ⁻¹' Set.pi Set.univ sets =
      sets edge ×ˢ Set.pi Set.univ (fun other : {other : M.BottomEnd // other ≠ edge} =>
        sets other.1) := by
    ext pair
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro inside
      refine ⟨?_, fun other => ?_⟩
      · have := inside edge
        rwa [joinAt_self] at this
      · have := inside other.1
        simpa only [joinAt, dite_eq_right other.2] using this
    · rintro ⟨first, rest⟩ other
      by_cases h : other = edge
      · subst h
        rw [joinAt_self]
        exact first
      · simpa only [joinAt, dite_eq_right h] using rest ⟨other, h⟩
  rw [preimage, Measure.prod_prod, volume_pi_pi,
    Fintype.prod_eq_mul_prod_subtype_ne (fun other => volume (sets other)) edge]

/-- Translating a reassembled tuple translates both parts. -/
theorem joinAt_shift (offset : PhasePoint d)
    (pair : PhasePoint d × ({other : M.BottomEnd // other ≠ edge} → PhasePoint d)) :
    (fun other => joinAt edge pair other + offset) =
      joinAt edge (pair.1 + offset, fun other => pair.2 other + offset) := by
  funext other
  by_cases h : other = edge
  · simp only [joinAt, h, dite_eq_left]
  · simp only [joinAt, dite_eq_right h]

end Split

/-! The existing source theorems use the `Fintype.ofFinite` instances for
their native volumes; from here on the same instances are used. -/

attribute [local instance 2000] Fintype.ofFinite

/-- Reassembly preserves the native bottom volume. -/
theorem measurePreserving_joinAt {M : RawIncidence} (edge : M.BottomEnd) :
    MeasurePreserving (joinAt (d := d) edge) ((volume : Measure (PhasePoint d)).prod volume)
      volume := by
  convert measurePreserving_joinAt_default (d := d) edge using 2 <;> congr!

/-! ## Raw bottom-boundary laws under translation -/

section Raw

variable {M : RawIncidence}

theorem measurable_stateShift_joint :
    Measurable (fun x : PhasePoint d × Definition73AllEdgeRealAssociatedVariables d M =>
      stateShift x.1 x.2) := by
  unfold stateShift
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro edge
    exact ((measurable_pi_apply edge).comp (measurable_fst.comp measurable_snd)).add
      measurable_fst
  · exact measurable_snd.comp measurable_snd

theorem measurable_stateShift (offset : PhasePoint d) :
    Measurable (stateShift (M := M) offset) :=
  measurable_stateShift_joint.comp (measurable_const.prodMk measurable_id)

/-- A regular state with the given bottoms, if any, carries the raw law. -/
theorem lintegral_raw_congr_bottom (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (bottom : Definition73BottomEndPhaseConfiguration d M)
    {F F' : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (same : ∀ state, definition73BottomEndPhaseRestriction state.1 = bottom → F state = F' state) :
    ∫⁻ state, F state ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom =
      ∫⁻ state, F' state ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
        bottom := by
  by_cases present : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, reads, regular⟩ := present
    rw [schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact hpath
      presentations epsilon bottom state reads regular, lintegral_dirac, lintegral_dirac]
    exact same state reads
  · rw [schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact hpath
      presentations epsilon bottom present, lintegral_zero_measure, lintegral_zero_measure]

/-- **Translation of the raw law**: translating every bottom phase translates
the raw law by the common phase translation, clocks kept. -/
theorem rawBottomBoundaryKernel_shift (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (offset : PhasePoint d) (bottom : Definition73BottomEndPhaseConfiguration d M) :
    schedule.definition73RawBottomBoundaryKernel presentations epsilon
        (fun edge => bottom edge + offset) =
      (schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom).map
        (stateShift offset) := by
  by_cases present : ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
      definition73BottomEndPhaseRestriction state.1 = bottom ∧
        ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon
  · obtain ⟨state, reads, regular⟩ := present
    have shiftedReads : definition73BottomEndPhaseRestriction (stateShift offset state).1 =
        fun edge => bottom edge + offset := by
      funext edge
      rw [← reads]
      rfl
    have shiftedRegular : ∀ atom, stateShift offset state ∈
        (presentations atom).definition73RegularContactStateSet epsilon :=
      fun atom => (regularContact_shift (presentations atom) epsilon offset state).mpr
        (regular atom)
    rw [schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact hpath
        presentations epsilon _ _ shiftedReads shiftedRegular,
      schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact hpath
        presentations epsilon bottom state reads regular,
      Measure.map_dirac' (measurable_stateShift offset)]
  · have absent : ¬ ∃ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = (fun edge => bottom edge + offset) ∧
          ∀ atom, state ∈ (presentations atom).definition73RegularContactStateSet epsilon := by
      rintro ⟨state, reads, regular⟩
      apply present
      refine ⟨stateShift (-offset) state, ?_, fun atom =>
        (regularContact_shift (presentations atom) epsilon (-offset) state).mpr (regular atom)⟩
      funext edge
      have read := congrFun reads edge
      change state.1 edge.1 + -offset = bottom edge
      change state.1 edge.1 = bottom edge + offset at read
      rw [read, add_neg_cancel_right]
    rw [schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact hpath
        presentations epsilon _ absent,
      schedule.definition73RawBottomBoundaryKernel_eq_zero_of_no_regularContact hpath
        presentations epsilon bottom present, Measure.map_zero]

end Raw

/-! ## The averaging argument -/

section Average

variable {M : RawIncidence}

/-- **Every-bottom law from the integrated joint law.** See the module
docstring. -/
theorem fiber_eq_of_joint (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (edge : M.BottomEnd)
    (chart : Definition73FixedPhaseConfiguration d M ≃ᵐ PhasePoint d × PhasePoint d)
    (chartBottom : ∀ phases : Definition73AllEdgePhaseConfiguration d M,
      (chart (definition73RestrictFixedPhase d M phases)).2 = phases edge.1)
    (density : (Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞) →
      PhasePoint d × PhasePoint d → ℝ≥0∞)
    (densityMeasurable : ∀ P, Measurable P → Measurable (density P))
    (densityZero : ∀ pair, density (fun _ => 0) pair = 0)
    (densityShift : ∀ (P : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
      (offset t beta : PhasePoint d),
      density (fun state => P (stateShift offset state)) (t, beta) =
        density P (t + offset, beta + offset))
    (joint : ∀ H : Definition73FixedPhaseConfiguration d M ×
        Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞, Measurable H →
      ∫⁻ state, H (definition73RestrictFixedPhase d M state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
        ∫⁻ pair, density (fun state => H (chart.symm pair, state)) pair
          ∂((volume : Measure (PhasePoint d)).prod volume))
    (beta : PhasePoint d) {P : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hP : Measurable P) :
    ∫⁻ rest, ∫⁻ state, P state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
          (joinAt edge (beta, rest)) =
      ∫⁻ t, density P (t, beta) := by
  set raw := schedule.definition73RawBottomBoundaryKernel presentations epsilon with raw_def
  set ball : Set (PhasePoint d) := Metric.closedBall 0 1 with ball_def
  have ballMeasurable : MeasurableSet ball := measurableSet_closedBall
  set K : ℝ≥0∞ := volume ball with K_def
  have Kpos : K ≠ 0 := (Metric.measure_closedBall_pos (volume : Measure (PhasePoint d)) 0
    one_pos).ne'
  have Kfinite : K ≠ ∞ := (measure_closedBall_lt_top (μ := (volume : Measure (PhasePoint d)))
    (x := 0) (r := 1)).ne
  -- the averaged, recentred joint test
  let H : Definition73FixedPhaseConfiguration d M ×
      Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞ :=
    fun x => {y : Definition73FixedPhaseConfiguration d M ×
        Definition73AllEdgeRealAssociatedVariables d M | (chart y.1).2 ∈ ball}.indicator
      (fun y => P (stateShift (beta - (chart y.1).2) y.2)) x
  have chartSnd : Measurable (fun y : Definition73FixedPhaseConfiguration d M ×
      Definition73AllEdgeRealAssociatedVariables d M => (chart y.1).2) :=
    measurable_snd.comp (chart.measurable.comp measurable_fst)
  have hH : Measurable H := by
    refine Measurable.indicator ?_ (ballMeasurable.preimage chartSnd)
    exact hP.comp (measurable_stateShift_joint.comp
      ((measurable_const.sub chartSnd).prodMk measurable_snd))
  have law := joint H hH
  -- the source side
  have restrictMeasurable : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      (definition73RestrictFixedPhase d M state.1, state)) :=
    ((measurable_definition73RestrictFixedPhase d M).comp measurable_fst).prodMk measurable_id
  have sourceTest : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d M =>
      H (definition73RestrictFixedPhase d M state.1, state)) := hH.comp restrictMeasurable
  have fiberMeasurable : Measurable (fun bottom : Definition73BottomEndPhaseConfiguration d M =>
      ∫⁻ state, H (definition73RestrictFixedPhase d M state.1, state) ∂raw bottom) :=
    sourceTest.lintegral_kernel
  have fiberRead : ∀ (gamma : PhasePoint d) (rest : {other : M.BottomEnd // other ≠ edge} →
      PhasePoint d),
      ∫⁻ state, H (definition73RestrictFixedPhase d M state.1, state)
          ∂raw (joinAt edge (gamma, rest)) =
        ball.indicator (fun _ => ∫⁻ state, P state
          ∂raw (joinAt edge (beta, fun other => rest other + (beta - gamma)))) gamma := by
    intro gamma rest
    have reads : ∀ state : Definition73AllEdgeRealAssociatedVariables d M,
        definition73BottomEndPhaseRestriction state.1 = joinAt edge (gamma, rest) →
          H (definition73RestrictFixedPhase d M state.1, state) =
            ball.indicator (fun g => P (stateShift (beta - g) state)) gamma := by
      intro state bottomReads
      have bottomValue : state.1 edge.1 = gamma := by
        have := congrFun bottomReads edge
        rw [joinAt_self] at this
        exact this
      have chartValue : (chart (definition73RestrictFixedPhase d M state.1)).2 = gamma :=
        (chartBottom state.1).trans bottomValue
      simp only [H, Set.indicator, Set.mem_ofPred_eq, chartValue]
    rw [lintegral_raw_congr_bottom schedule hpath presentations epsilon _ reads]
    by_cases inside : gamma ∈ ball
    · simp only [Set.indicator_of_mem inside]
      have shifted := rawBottomBoundaryKernel_shift schedule hpath presentations epsilon
        (beta - gamma) (joinAt edge (gamma, rest))
      rw [joinAt_shift] at shifted
      simp only [add_sub_cancel] at shifted
      rw [← raw_def] at shifted
      rw [shifted, lintegral_map hP (measurable_stateShift _)]
    · simp only [Set.indicator_of_notMem inside, lintegral_zero]
  have restInvariant : ∀ gamma : PhasePoint d,
      ∫⁻ rest : {other : M.BottomEnd // other ≠ edge} → PhasePoint d,
          ∫⁻ state, P state ∂raw (joinAt edge (beta, fun other => rest other + (beta - gamma))) =
        ∫⁻ rest, ∫⁻ state, P state ∂raw (joinAt edge (beta, rest)) := by
    intro gamma
    exact lintegral_add_right_eq_self
      (fun rest : {other : M.BottomEnd // other ≠ edge} → PhasePoint d =>
        ∫⁻ state, P state ∂raw (joinAt edge (beta, rest))) (fun _ => beta - gamma)
  have sourceSide : ∫⁻ state, H (definition73RestrictFixedPhase d M state.1, state)
        ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
      (∫⁻ rest, ∫⁻ state, P state ∂raw (joinAt edge (beta, rest))) * K := by
    let G : Definition73BottomEndPhaseConfiguration d M → ℝ≥0∞ := fun bottom =>
      ∫⁻ state, H (definition73RestrictFixedPhase d M state.1, state) ∂raw bottom
    have step1 : ∫⁻ state, H (definition73RestrictFixedPhase d M state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
        ∫⁻ bottom, G bottom ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) :=
      schedule.lintegral_definition73ScheduledRegularJointMeasure presentations epsilon sourceTest
    have step2 : ∫⁻ bottom, G bottom ∂(volume : Measure (Definition73BottomEndPhaseConfiguration d M)) =
        ∫⁻ pair, G (joinAt edge pair) ∂((volume : Measure (PhasePoint d)).prod volume) :=
      ((measurePreserving_joinAt edge).lintegral_comp fiberMeasurable).symm
    have step3 : ∫⁻ pair, G (joinAt edge pair) ∂((volume : Measure (PhasePoint d)).prod volume) =
        ∫⁻ gamma, ∫⁻ rest, G (joinAt edge (gamma, rest)) :=
      lintegral_prod _ (fiberMeasurable.comp (measurable_joinAt edge)).aemeasurable
    have pull : ∀ gamma : PhasePoint d,
        ∫⁻ rest : {other : M.BottomEnd // other ≠ edge} → PhasePoint d,
            G (joinAt edge (gamma, rest)) =
          ball.indicator (fun _ => ∫⁻ rest, ∫⁻ state, P state
            ∂raw (joinAt edge (beta, rest))) gamma := by
      intro gamma
      simp only [G, fiberRead]
      by_cases inside : gamma ∈ ball
      · simp only [Set.indicator_of_mem inside]
        exact restInvariant gamma
      · simp only [Set.indicator_of_notMem inside, lintegral_zero]
    rw [step1, step2, step3]
    simp only [pull]
    rw [lintegral_indicator_const ballMeasurable]

  -- the boundary side
  have pairRead : ∀ pair : PhasePoint d × PhasePoint d,
      density (fun state => H (chart.symm pair, state)) pair =
        ball.indicator (fun g => density P (pair.1 + (beta - g), beta)) pair.2 := by
    intro pair
    have chartRead : (chart (chart.symm pair)).2 = pair.2 := by
      rw [MeasurableEquiv.apply_symm_apply]
    by_cases inside : pair.2 ∈ ball
    · rw [Set.indicator_of_mem inside]
      have test : (fun state => H (chart.symm pair, state)) =
          fun state => P (stateShift (beta - pair.2) state) := by
        funext state
        simp only [H, Set.indicator, Set.mem_ofPred_eq, chartRead, inside, ite_true]
      rw [test]
      obtain ⟨t, g⟩ := pair
      rw [densityShift]
      simp only [add_sub_cancel]
    · rw [Set.indicator_of_notMem inside]
      have test : (fun state => H (chart.symm pair, state)) = fun _ => 0 := by
        funext state
        simp only [H, Set.indicator, Set.mem_ofPred_eq, chartRead, inside, ite_false]
      rw [test, densityZero]
  have boundaryMeasurable : Measurable (fun pair : PhasePoint d × PhasePoint d =>
      ball.indicator (fun g => density P (pair.1 + (beta - g), beta)) pair.2) := by
    have inner : Measurable (fun pair : PhasePoint d × PhasePoint d =>
        density P (pair.1 + (beta - pair.2), beta)) :=
      (densityMeasurable P hP).comp ((measurable_fst.add (measurable_const.sub measurable_snd)).prodMk
        measurable_const)
    exact inner.indicator (ballMeasurable.preimage measurable_snd)
  have boundarySide : ∫⁻ pair, density (fun state => H (chart.symm pair, state)) pair
        ∂((volume : Measure (PhasePoint d)).prod volume) =
      (∫⁻ t, density P (t, beta)) * K := by
    simp only [pairRead]
    rw [lintegral_prod_symm _ boundaryMeasurable.aemeasurable]
    have pull : ∀ gamma : PhasePoint d,
        ∫⁻ t : PhasePoint d, ball.indicator (fun g => density P (t + (beta - g), beta)) gamma =
          ball.indicator (fun _ => ∫⁻ t, density P (t, beta)) gamma := by
      intro gamma
      by_cases inside : gamma ∈ ball
      · simp only [Set.indicator_of_mem inside]
        exact lintegral_add_right_eq_self (fun t => density P (t, beta)) (beta - gamma)
      · simp only [Set.indicator_of_notMem inside, lintegral_zero]
    simp only [pull]
    rw [lintegral_indicator_const ballMeasurable]
  have both := sourceSide.symm.trans (law.trans boundarySide)
  exact (ENNReal.mul_left_inj Kpos Kfinite).mp both

end Average

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
