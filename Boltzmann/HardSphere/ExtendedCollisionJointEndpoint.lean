module

public import Boltzmann.HardSphere.ExtendedCollisionJointEncoding
public import Boltzmann.HardSphere.ExtendedCollisionJointTimeVolume
public import Boltzmann.HardSphere.ExtendedCollisionCountMeasurable
public import Boltzmann.HardSphere.ExtendedCollisionEventAEMeasurable
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product-null actual E collisions at the observation endpoint

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1,
Proposition 4.5(1), and its complete Appendix A proof, printed pages
27, 35 and 186--188.

Measurable representatives of the actual event readers at integer horizons
produce countably many measurable event-time graphs. Each fixed-time section
is null by the supplied Alexander fixed-time collision law. Fubini makes
these graphs product-null; completeness of the literal sorted finite history
covers every genuine endpoint collision. Thus the closed and strict-past
counts agree for the product measure on observation time and initial state.
No initial-state null set is asserted to exclude collisions at every time.
The observation time zero is included throughout.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput

open Classical MeasureTheory Set
open scoped NNReal

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {reading : Definition43ClusterSizeReading}
  {context : Definition43TruncationContext d N epsilon tau Lambda Gamma}

private def eventTimeOrNegativeOne (event : Option (ℝ × DistinctParticlePair N)) : ℝ :=
  event.elim (-1) Prod.fst

private theorem measurable_eventTimeOrNegativeOne :
    Measurable (eventTimeOrNegativeOne (N := N)) :=
  measurable_collisionEvent_elim (-1) measurable_fst

private theorem collision_of_actualEventTime_eq
    (input : Proposition45AlexanderAERegularityInput reading context)
    (horizon time : ℝ≥0) (rank : ℕ) (initial : Configuration d N)
    (equal : eventTimeOrNegativeOne
      (input.extendedActualCollisionEvent horizon rank initial) = (time : ℝ)) :
    ∃ outside : initial ∉ input.exceptional,
      CollisionAt epsilon (input.extendedCertificate initial outside).trajectory time := by
  by_cases outside : initial ∉ input.exceptional
  · let certificate := input.extendedCertificate initial outside
    let regular : RegularTrajectoryOn epsilon certificate.trajectory horizon :=
      ⟨certificate.admissible,
        input.extended_finiteCollisions_off_exceptional initial outside horizon⟩
    rw [input.extendedActualCollisionEvent_of_not_mem horizon rank initial outside regular]
      at equal
    split_ifs at equal with inRange
    · have timeEqual : regular.strictPastCollisionTime ⟨rank, inRange⟩ = time := by
        apply NNReal.coe_injective
        exact equal
      exact ⟨outside, timeEqual ▸ (regular.strictPastCollisionTime_spec ⟨rank, inRange⟩).1⟩
    · change (-1 : ℝ) = (time : ℝ) at equal
      have nonnegative := time.coe_nonneg
      linarith
  · rw [input.extendedActualCollisionEvent_of_mem horizon rank initial
      (not_not.mp outside)] at equal
    change (-1 : ℝ) = (time : ℝ) at equal
    have nonnegative := time.coe_nonneg
    linarith

private theorem exists_actualEventTime_eq_of_collision
    (input : Proposition45AlexanderAERegularityInput reading context)
    (horizon time : ℝ≥0) (initial : Configuration d N)
    (outside : initial ∉ input.exceptional)
    (collision : CollisionAt epsilon (input.extendedCertificate initial outside).trajectory time)
    (before : time < horizon) :
    ∃ rank : ℕ, eventTimeOrNegativeOne
      (input.extendedActualCollisionEvent horizon rank initial) = (time : ℝ) := by
  let certificate := input.extendedCertificate initial outside
  let regular : RegularTrajectoryOn epsilon certificate.trajectory horizon :=
    ⟨certificate.admissible,
      input.extended_finiteCollisions_off_exceptional initial outside horizon⟩
  obtain ⟨index, atTime⟩ := regular.exists_strictPastCollisionTime_iff.mpr ⟨collision, before⟩
  refine ⟨index.val, ?_⟩
  rw [input.extendedActualCollisionEvent_of_not_mem horizon index.val initial outside regular,
    dite_eq_left index.isLt]
  change (regular.strictPastCollisionTime index : ℝ) = (time : ℝ)
  exact congrArg (fun value : ℝ≥0 => (value : ℝ)) atTime

/-- The observation endpoint is almost surely not an actual E collision
for the product measure on nonnegative time and initial configuration.
This is a product-AE statement, not an all-times statement on one initial
full-measure set. Its proof uses measurable integer-horizon event graphs
before applying Fubini to the supplied fixed-time collision nullity. -/
theorem ae_prod_extended_noCollisionAt
    (input : Proposition45AlexanderAERegularityInput reading context) :
    ∀ᵐ queryInitial : ℝ≥0 × Configuration d N ∂volume.prod volume,
      ¬ ∃ outside : queryInitial.2 ∉ input.exceptional,
        CollisionAt epsilon
          (input.extendedCertificate queryInitial.2 outside).trajectory queryInitial.1 := by
  letI : SigmaFinite (volume : Measure (Configuration d N)) := by
    change SigmaFinite (Measure.pi (fun _ : Fin N => (volume : Measure (PhasePoint d))))
    exact Measure.pi.sigmaFinite (fun _ : Fin N => (volume : Measure (PhasePoint d)))
  let actual : ℕ → ℕ → Configuration d N → ℝ := fun horizon rank initial =>
    eventTimeOrNegativeOne (input.extendedActualCollisionEvent horizon rank initial)
  have measurableActual : ∀ horizon rank, AEMeasurable (actual horizon rank) volume := by
    intro horizon rank
    exact measurable_eventTimeOrNegativeOne.comp_aemeasurable
      (input.aemeasurable_extendedActualCollisionEvent horizon rank)
  let representative := fun horizon rank => (measurableActual horizon rank).mk (actual horizon rank)
  have representativeMeasurable : ∀ horizon rank, Measurable (representative horizon rank) := by
    intro horizon rank
    exact (measurableActual horizon rank).measurable_mk
  have allAgree : ∀ᵐ initial : Configuration d N ∂volume,
      ∀ horizon rank, actual horizon rank initial = representative horizon rank initial := by
    exact ae_all_iff.mpr (fun horizon => ae_all_iff.mpr
      (fun rank => (measurableActual horizon rank).ae_eq_mk))
  have graphsNull : ∀ horizon rank,
      ∀ᵐ queryInitial : ℝ≥0 × Configuration d N ∂volume.prod volume,
        representative horizon rank queryInitial.2 ≠ (queryInitial.1 : ℝ) := by
    intro horizon rank
    have graphMeasurable : MeasurableSet
        {queryInitial : ℝ≥0 × Configuration d N |
          representative horizon rank queryInitial.2 = (queryInitial.1 : ℝ)} :=
      measurableSet_eq_fun ((representativeMeasurable horizon rank).comp measurable_snd)
        (measurable_coe_nnreal_real.comp measurable_fst)
    apply (Measure.ae_prod_iff_ae_ae
      (μ := (volume : Measure ℝ≥0)) (ν := (volume : Measure (Configuration d N)))
      graphMeasurable.compl).mpr
    apply Filter.Eventually.of_forall
    intro query
    filter_upwards [allAgree,
      measure_eq_zero_iff_ae_notMem.mp (input.extended_fixedTimeCollision_null query)]
      with initial agree noCollision
    intro equal
    apply noCollision
    apply collision_of_actualEventTime_eq input horizon query rank initial
    exact (agree horizon rank).trans equal
  have allGraphsNull : ∀ᵐ queryInitial : ℝ≥0 × Configuration d N ∂volume.prod volume,
      ∀ horizon rank, representative horizon rank queryInitial.2 ≠ (queryInitial.1 : ℝ) :=
    ae_all_iff.mpr (fun horizon => ae_all_iff.mpr (graphsNull horizon))
  have allAgreeProduct : ∀ᵐ queryInitial : ℝ≥0 × Configuration d N ∂volume.prod volume,
      ∀ horizon rank,
        actual horizon rank queryInitial.2 = representative horizon rank queryInitial.2 :=
    Measure.quasiMeasurePreserving_snd.ae allAgree
  filter_upwards [allGraphsNull, allAgreeProduct] with queryInitial noGraphs agree
  rintro ⟨outside, collision⟩
  obtain ⟨horizon, before⟩ := exists_nat_gt queryInitial.1
  obtain ⟨rank, equal⟩ := exists_actualEventTime_eq_of_collision
    input horizon queryInitial.1 queryInitial.2 outside collision before
  apply noGraphs horizon rank
  exact (agree horizon rank).symm.trans equal

/-- The actual endpoint collision set is null for `volume.prod volume`;
the existential guard uses only the originally supplied certificates. -/
theorem extended_endpointCollision_prod_null
    (input : Proposition45AlexanderAERegularityInput reading context) :
    (volume.prod volume)
      {queryInitial : ℝ≥0 × Configuration d N |
        ∃ outside : queryInitial.2 ∉ input.exceptional,
          CollisionAt epsilon
            (input.extendedCertificate queryInitial.2 outside).trajectory queryInitial.1} = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr input.ae_prod_extended_noCollisionAt

/-- Closed and strict-past actual E counts agree for the product measure.
This includes query zero; a collision at a particular observation endpoint
is removed only through the proved product-null endpoint set. -/
theorem ae_prod_extendedClosedCollisionCount_eq_strictPast
    (input : Proposition45AlexanderAERegularityInput reading context) :
    (fun queryInitial : ℝ≥0 × Configuration d N =>
      input.extendedClosedCollisionCount queryInitial.1 queryInitial.2) =ᵐ[volume.prod volume]
    (fun queryInitial : ℝ≥0 × Configuration d N =>
      input.extendedStrictPastCollisionCount queryInitial.1 queryInitial.2) := by
  have outsideProduct : ∀ᵐ queryInitial : ℝ≥0 × Configuration d N ∂volume.prod volume,
      queryInitial.2 ∉ input.exceptional :=
    Measure.quasiMeasurePreserving_snd.ae
      (measure_eq_zero_iff_ae_notMem.mp input.exceptional_null)
  filter_upwards [outsideProduct, input.ae_prod_extended_noCollisionAt]
    with queryInitial outside noCollision
  have actualTrajectory :
      (fun time => input.extendedAERealization.flowMap time queryInitial.2) =
        (input.extendedCertificate queryInitial.2 outside).trajectory := by
    funext time
    exact input.extendedAERealization.flowMapWithFallback_apply_of_not_mem
      (fun _ state => state) time queryInitial.2 outside
  have atQuery : ¬ CollisionAt epsilon
      (fun time => input.extendedAERealization.flowMap time queryInitial.2) queryInitial.1 := by
    rw [actualTrajectory]
    exact fun collision => noCollision ⟨outside, collision⟩
  apply congrArg Set.ncard
  ext time
  constructor
  · intro ht
    refine ⟨ht, ?_⟩
    change time < queryInitial.1
    apply lt_of_le_of_ne ht.2
    intro equal
    obtain rfl := NNReal.coe_injective equal
    exact atQuery ht.1
  · exact fun ht => ht.1

end

end Boltzmann.HardSphere.Proposition45AlexanderAERegularityInput
