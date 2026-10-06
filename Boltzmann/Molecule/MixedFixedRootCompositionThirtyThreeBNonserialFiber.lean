module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBNonserialCovariance

/-!
# The restricted every-bottom fiber law of a nonserial `{33B}` leaf

Locked arXiv:2408.07818v3, Proposition 9.3(2), printed Case 3, printed
pp. 81–82, (9.42)–(9.45), with the lower gaps of (9.23), and Definition 7.3
(printed pp. 64–65).

For a nonserial geometry `g`, `2 ≤ d` and `0 < epsilon ≤ nonserialThreshold d`
(the dimension-only threshold of the existing identity
`OriginalNonserialCCFourBranchNativeDensity.exists_positive_scale_original_four_branch_native_density`):

* `NonserialGeometry.lintegral_source_eq`: for every measurable test `Q`
  supported in `g.Separated d epsilon`, the scheduled regular source integral
  of `Q` is the boundary-pair integral of the explicit four-branch density
  `g.density` (the existing marginal identity at the literal fixed-pair chart;
  the four inverses of the existing theorem, chosen after `Q`, are replaced by
  the test-independent `nonserialInverse`, which agrees with them on the true
  images, `nonserialDensity_congr_inverse`);
* `NonserialGeometry.joint_law`: the restricted joint law — for every
  measurable joint test `H` of the fixed tuple and the state which vanishes
  when the state leaves the separated set, the source integral of
  `H (restricted fixed phases, state)` is the boundary-pair integral of the
  kernel integral of `H ((g.chart d).symm pair, ·)`;
* `fiber_eq_of_restricted_joint`: the averaging argument of
  `fiber_eq_of_joint`, with the joint law assumed only for tests supported in
  a translation-invariant set and concluded only for tests supported there
  (the averaged recentred test stays supported);
* `NonserialGeometry.fiber_law`: for EVERY value `beta` of the fixed bottom
  phase `G.bottom1` and every measurable test supported in the separated set,
  the integral over the remaining bottom ends of the raw leaf law at
  `(beta, rest)` equals the top-phase integral of the kernel at `(t, beta)`.
  Nothing is asserted almost everywhere in `beta`.

## Nonclaims

The fiber law is NOT claimed for tests charging the complement of the
separated set, nor above the threshold, nor in dimension below two. No
estimate, normalization or physical operator identification is made.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB

open MeasureTheory ProbabilityTheory HardSphere Section14RootPhaseShift
open NativeTerminalPositionJointInverse OriginalNonserialCCJointParameterSource
open NativeJointBoundaryReordering OriginalNonserialCCRawHemispherePartition
open OpposedCCJointPairSource NativeTwoPartnerFixedFrameSource
open HardSphere.NativePositionResidualDerivative ActualNativeFreeSpine FixedTopContactSurface
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The source integral as a boundary-pair integral

This section uses the default finite-type instances of the existing marginal
identity and of the fixed-pair chart; its statements involve only the native
phase volume of the boundary pair. -/

/-- The total mass of a pushforward marginal law. -/
theorem lintegral_eq_of_marginal {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {μ : Measure S} {reader : S → X} (hReader : Measurable reader) {Q : S → ℝ≥0∞}
    {ν : Measure X} {total : X → ℝ≥0∞}
    (law : Measure.map reader (μ.withDensity Q) = ν.withDensity total) :
    ∫⁻ s, Q s ∂μ = ∫⁻ x, total x ∂ν := by
  have mass : (Measure.map reader (μ.withDensity Q)) Set.univ =
      (ν.withDensity total) Set.univ := by
    rw [law]
  rw [Measure.map_apply hReader MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at mass
  exact mass

namespace NonserialGeometry

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- The four-branch density at an arbitrary family of inverses. -/
def densityWith (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ) (n0 : CollisionNormal d)
    (inverse : ∀ choice : Bool × Bool,
      Parameters (refFAt n0 choice) (refGAt n0 choice) × Position d → Velocity d)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (pair : PhasePoint d × PhasePoint d) : ℝ≥0∞ :=
  (ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
      orderedBoundaryDensity (refFAt n0 (false, false)) (refGAt n0 (false, false))
        (nonserialDensity epsilon n0 (refFAt n0 (false, false)) (refGAt n0 (false, false))
          (inverse (false, false))
          (fun joints => (g.branch n0 (false, false)).indicator P (g.decode d joints))) pair +
    ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
      orderedBoundaryDensity (refFAt n0 (false, true)) (refGAt n0 (false, true))
        (nonserialDensity epsilon n0 (refFAt n0 (false, true)) (refGAt n0 (false, true))
          (inverse (false, true))
          (fun joints => (g.branch n0 (false, true)).indicator P (g.decode d joints))) pair) +
  (ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
      orderedBoundaryDensity (refFAt n0 (true, false)) (refGAt n0 (true, false))
        (nonserialDensity epsilon n0 (refFAt n0 (true, false)) (refGAt n0 (true, false))
          (inverse (true, false))
          (fun joints => (g.branch n0 (true, false)).indicator P (g.decode d joints))) pair +
    ENNReal.ofReal (epsilon ^ (d - 1)) * ENNReal.ofReal (epsilon ^ (d - 1)) *
      orderedBoundaryDensity (refFAt n0 (true, true)) (refGAt n0 (true, true))
        (nonserialDensity epsilon n0 (refFAt n0 (true, true)) (refGAt n0 (true, true))
          (inverse (true, true))
          (fun joints => (g.branch n0 (true, true)).indicator P (g.decode d joints))) pair)

theorem densityWith_eq_density (g : NonserialGeometry L lwf) (d : ℕ) (epsilon : ℝ)
    (n0 : CollisionNormal d)
    {inverse : ∀ choice : Bool × Bool,
      Parameters (refFAt n0 choice) (refGAt n0 choice) × Position d → Velocity d}
    (left : ∀ (choice : Bool × Bool) (p : Parameters (refFAt n0 choice) (refGAt n0 choice))
      (v : Velocity d), (p, v) ∈ nonserialDomain epsilon (refFAt n0 choice) (refGAt n0 choice) →
        inverse choice (p, positionFamily epsilon n0 (refFAt n0 choice) (refGAt n0 choice) p v) = v)
    (P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞)
    (pair : PhasePoint d × PhasePoint d) :
    g.densityWith d epsilon n0 inverse P pair = g.density d epsilon n0 P pair := by
  unfold densityWith
  rw [nonserialDensity_congr_inverse epsilon n0 (left (false, false)),
    nonserialDensity_congr_inverse epsilon n0 (left (false, true)),
    nonserialDensity_congr_inverse epsilon n0 (left (true, false)),
    nonserialDensity_congr_inverse epsilon n0 (left (true, true))]
  rfl

/-- **The scheduled regular source of a separated test is the boundary-pair
integral of the explicit four-branch density** (the existing marginal identity
at the literal fixed-pair chart). -/
theorem lintegral_source_eq (g : NonserialGeometry L lwf) (hd : 2 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (small : epsilon ≤ nonserialThreshold d) (n0 : CollisionNormal d)
    {Q : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hQ : Measurable Q)
    (support : ∀ state, state ∉ g.Separated d epsilon → Q state = 0) :
    ∫⁻ state, Q state
        ∂(canonicalSchedule lwf).definition73ScheduledRegularJointMeasure g.presentations epsilon =
      ∫⁻ pair, g.density d epsilon n0 Q pair
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  have spec := Classical.choose_spec (Classical.choose_spec
    (OriginalNonserialCCFourBranchNativeDensity.exists_positive_scale_original_four_branch_native_density
      d)).2.2
  have supportTheorem : ∀ originalState, Q originalState ≠ 0 →
      epsilon ^ RawIncidence.upsilon d ≤ |originalState.2 g.F - originalState.2 g.G| ∧
      (∀ (atom : L.incidence.Atom) (edge edge' : L.incidence.Edge),
        edge ≠ edge' →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge) →
        (∃ side, L.incidence.EdgeAtAtomOnSide atom side edge') →
        epsilon ^ RawIncidence.upsilon d ≤
          ‖(originalState.1 edge).2 - (originalState.1 edge').2‖) := by
    intro state nonzero
    by_contra outside
    exact nonzero (support state outside)
  have result := spec.2.2 epsilon he small L lwf g.F g.G g.different g.exhaustive g.presentations
    g.bond g.bondForm g.uniqueBond g.firstBond g.secondBond g.fixed_shape g.noEmpty
    (canonicalSchedule lwf) g.hCF g.hCG hd Q hQ supportTheorem n0
  obtain ⟨_, inverse, inverseSpec, facts⟩ := result
  have hReader : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d L.incidence =>
      definition73RestrictFixedPhase d L.incidence state.1) :=
    (measurable_definition73RestrictFixedPhase d L.incidence).comp measurable_fst
  have mass := lintegral_eq_of_marginal hReader facts.2.2.1
  have pointwise : ∀ fixed : Definition73FixedPhaseConfiguration d L.incidence,
      g.densityWith d epsilon n0 inverse Q (g.chart d fixed) =
        g.density d epsilon n0 Q (g.chart d fixed) :=
    fun fixed => g.densityWith_eq_density d epsilon n0 (fun choice => (inverseSpec choice).2.1) Q
      (g.chart d fixed)
  calc
    _ = ∫⁻ fixed, g.densityWith d epsilon n0 inverse Q (g.chart d fixed)
          ∂(volume : Measure (Definition73FixedPhaseConfiguration d L.incidence)) :=
      mass.trans (lintegral_congr fun fixed => rfl)
    _ = ∫⁻ fixed, g.density d epsilon n0 Q (g.chart d fixed)
          ∂(volume : Measure (Definition73FixedPhaseConfiguration d L.incidence)) :=
      lintegral_congr pointwise
    _ = _ := (IncomingOMixedFixedPairVolume.measurePreserving_fixedPairChart L lwf g.F g.G
      g.presentations g.fixed_shape d).lintegral_comp_emb (g.chart d).measurableEmbedding
      (g.density d epsilon n0 Q)

end NonserialGeometry

/-! From here on the `Fintype.ofFinite` instances of the existing raw laws are
used, as in the serial `{33B}` files. -/

attribute [local instance 2000] Fintype.ofFinite

namespace NonserialGeometry

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- **The restricted joint law** of a nonserial leaf. -/
theorem joint_law (g : NonserialGeometry L lwf) (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (small : epsilon ≤ nonserialThreshold d)
    {H : Definition73FixedPhaseConfiguration d L.incidence ×
      Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hH : Measurable H)
    (support : ∀ (fixed : Definition73FixedPhaseConfiguration d L.incidence)
      (state : Definition73AllEdgeRealAssociatedVariables d L.incidence),
      state ∉ g.Separated d epsilon → H (fixed, state) = 0) :
    ∫⁻ state, H (definition73RestrictFixedPhase d L.incidence state.1, state)
        ∂(canonicalSchedule lwf).definition73ScheduledRegularJointMeasure g.presentations epsilon =
      ∫⁻ pair, ∫⁻ state, H ((g.chart d).symm pair, state) ∂g.kernel d epsilon pair
        ∂((volume : Measure (PhasePoint d)).prod (volume : Measure (PhasePoint d))) := by
  have h : Nonempty (CollisionNormal d) := nonserial_collisionNormal_nonempty (by omega)
  have hQ : Measurable (fun state : Definition73AllEdgeRealAssociatedVariables d L.incidence =>
      H (definition73RestrictFixedPhase d L.incidence state.1, state)) :=
    hH.comp (((measurable_definition73RestrictFixedPhase d L.incidence).comp measurable_fst).prodMk
      measurable_id)
  rw [g.lintegral_source_eq hd he small (Classical.choice h) hQ
    (fun state outside => support _ state outside)]
  refine lintegral_congr fun pair => ?_
  rw [← g.lintegral_kernel hd he small h hQ pair]
  exact g.kernel_congr epsilon pair fun state reads => by rw [reads]

end NonserialGeometry

/-! ## The averaging argument for a restricted joint law -/

section Average

variable {M : RawIncidence}

open Classical in
/-- **Every-bottom law from a restricted joint law.** As `fiber_eq_of_joint`,
with the joint law assumed only for tests vanishing off a translation-invariant
set `Sep` (in the state variable) and the conclusion only for tests vanishing
off `Sep`; the density is the integral against a kernel. -/
theorem fiber_eq_of_restricted_joint (schedule : M.Definition73AtomLinearization)
    (hpath : M.LinePathWellFormed) (presentations : M.Definition73AtomBranchPresentationFamily)
    (epsilon : ℝ) (edge : M.BottomEnd)
    (chart : Definition73FixedPhaseConfiguration d M ≃ᵐ PhasePoint d × PhasePoint d)
    (chartBottom : ∀ phases : Definition73AllEdgePhaseConfiguration d M,
      (chart (definition73RestrictFixedPhase d M phases)).2 = phases edge.1)
    (κ : Kernel (PhasePoint d × PhasePoint d) (Definition73AllEdgeRealAssociatedVariables d M))
    (Sep : Set (Definition73AllEdgeRealAssociatedVariables d M))
    (sepShift : ∀ (offset : PhasePoint d) (state : Definition73AllEdgeRealAssociatedVariables d M),
      stateShift offset state ∈ Sep ↔ state ∈ Sep)
    (kernelShift : ∀ (P : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞),
      Measurable P → ∀ offset t beta : PhasePoint d,
      ∫⁻ state, P (stateShift offset state) ∂κ (t, beta) =
        ∫⁻ state, P state ∂κ (t + offset, beta + offset))
    (joint : ∀ H : Definition73FixedPhaseConfiguration d M ×
        Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞, Measurable H →
      (∀ (fixed : Definition73FixedPhaseConfiguration d M)
        (state : Definition73AllEdgeRealAssociatedVariables d M), state ∉ Sep → H (fixed, state) = 0) →
      ∫⁻ state, H (definition73RestrictFixedPhase d M state.1, state)
          ∂schedule.definition73ScheduledRegularJointMeasure presentations epsilon =
        ∫⁻ pair, ∫⁻ state, H (chart.symm pair, state) ∂κ pair
          ∂((volume : Measure (PhasePoint d)).prod volume))
    (beta : PhasePoint d) {P : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞}
    (hP : Measurable P) (support : ∀ state, state ∉ Sep → P state = 0) :
    ∫⁻ rest, ∫⁻ state, P state
        ∂schedule.definition73RawBottomBoundaryKernel presentations epsilon
          (joinAt edge (beta, rest)) =
      ∫⁻ t, ∫⁻ state, P state ∂κ (t, beta) := by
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
  have hHsupport : ∀ (fixed : Definition73FixedPhaseConfiguration d M)
      (state : Definition73AllEdgeRealAssociatedVariables d M), state ∉ Sep → H (fixed, state) = 0 := by
    intro fixed state outside
    by_cases inside : (chart fixed).2 ∈ ball
    · have value : H (fixed, state) = P (stateShift (beta - (chart fixed).2) state) := by
        simp only [H, Set.indicator, Set.mem_ofPred_eq, inside, ite_true]
      rw [value]
      exact support _ (fun mem => outside ((sepShift _ state).mp mem))
    · simp only [H, Set.indicator, Set.mem_ofPred_eq, inside, ite_false]
  have law := joint H hH hHsupport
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
      ∫⁻ state, H (chart.symm pair, state) ∂κ pair =
        ball.indicator (fun g => ∫⁻ state, P state ∂κ (pair.1 + (beta - g), beta)) pair.2 := by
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
      rw [kernelShift P hP]
      simp only [add_sub_cancel]
    · rw [Set.indicator_of_notMem inside]
      have test : (fun state => H (chart.symm pair, state)) = fun _ => 0 := by
        funext state
        simp only [H, Set.indicator, Set.mem_ofPred_eq, chartRead, inside, ite_false]
      rw [test, lintegral_zero]
  have boundaryMeasurable : Measurable (fun pair : PhasePoint d × PhasePoint d =>
      ball.indicator (fun g => ∫⁻ state, P state ∂κ (pair.1 + (beta - g), beta)) pair.2) := by
    have inner : Measurable (fun pair : PhasePoint d × PhasePoint d =>
        ∫⁻ state, P state ∂κ (pair.1 + (beta - pair.2), beta)) :=
      hP.lintegral_kernel.comp ((measurable_fst.add (measurable_const.sub measurable_snd)).prodMk
        measurable_const)
    exact inner.indicator (ballMeasurable.preimage measurable_snd)
  have boundarySide : ∫⁻ pair, ∫⁻ state, H (chart.symm pair, state) ∂κ pair
        ∂((volume : Measure (PhasePoint d)).prod volume) =
      (∫⁻ t, ∫⁻ state, P state ∂κ (t, beta)) * K := by
    simp only [pairRead]
    rw [lintegral_prod_symm _ boundaryMeasurable.aemeasurable]
    have pull : ∀ gamma : PhasePoint d,
        ∫⁻ t : PhasePoint d, ball.indicator (fun g => ∫⁻ state, P state ∂κ (t + (beta - g), beta))
            gamma =
          ball.indicator (fun _ => ∫⁻ t, ∫⁻ state, P state ∂κ (t, beta)) gamma := by
      intro gamma
      by_cases inside : gamma ∈ ball
      · simp only [Set.indicator_of_mem inside]
        exact lintegral_add_right_eq_self (fun t => ∫⁻ state, P state ∂κ (t, beta)) (beta - gamma)
      · simp only [Set.indicator_of_notMem inside, lintegral_zero]
    simp only [pull]
    rw [lintegral_indicator_const ballMeasurable]
  have both := sourceSide.symm.trans (law.trans boundarySide)
  exact (ENNReal.mul_left_inj Kpos Kfinite).mp both

end Average

/-! ## The restricted fiber law -/

namespace NonserialGeometry

variable {L : MoleculeData} {lwf : L.WellFormed}

/-- **The restricted every-bottom law of a nonserial `{33B}` leaf.** For EVERY
phase `beta` of `G`'s fixed bottom `G.bottom1` and every measurable test
vanishing off the separated set, the raw leaf law at `(beta, rest)` integrated
over the other bottom ends equals the integral over `F`'s fixed top phase of
the kernel at `(t, beta)`. -/
theorem fiber_law (g : NonserialGeometry L lwf) (hd : 2 ≤ d) {epsilon : ℝ} (he : 0 < epsilon)
    (small : epsilon ≤ nonserialThreshold d) (beta : PhasePoint d)
    {P : Definition73AllEdgeRealAssociatedVariables d L.incidence → ℝ≥0∞} (hP : Measurable P)
    (support : ∀ state, state ∉ g.Separated d epsilon → P state = 0) :
    ∫⁻ rest, ∫⁻ state, P state
        ∂(canonicalSchedule lwf).definition73RawBottomBoundaryKernel (canonicalFamily lwf)
          epsilon (joinAt g.bottomEdge (beta, rest)) =
      ∫⁻ t, ∫⁻ state, P state ∂g.kernel d epsilon (t, beta) := by
  simp only [rawBottomBoundaryKernel_presentations (canonicalSchedule lwf)
    lwf.linePathWellFormed (canonicalFamily lwf) g.presentations]
  exact fiber_eq_of_restricted_joint (canonicalSchedule lwf) lwf.linePathWellFormed g.presentations
    epsilon g.bottomEdge (g.chart d) (fun _ => rfl) (g.kernel d epsilon) (g.Separated d epsilon)
    (fun offset state => g.stateShift_mem_separated offset state)
    (fun Q _ offset t b => g.lintegral_kernel_shift d epsilon offset t b Q)
    (fun H hH hsupport => g.joint_law hd he small hH hsupport) beta hP support

end NonserialGeometry

end

end Boltzmann.Molecule.MixedFixedRootComposition.ThirtyThreeB
