module

public import Boltzmann.HardSphere.CertifiedFreeContinuationPointwiseFlight
public import Boltzmann.Molecule.HistoryFreeContinuationAdmissibility

/-!
# An explicit cutoff rule certifies the literal incoming continuation

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7
and 3.15--3.17, Remark 3.16, and Appendix A, printed pages 27,
29--30 and 186--188. This auxiliary governing rule equals the given
rule strictly BEFORE the displayed cutoff and is false at/after it.

For an actual certified finite history, its literal incoming free
continuation is certified by this explicit NEW cutoff rule. No assertion
says that it obeys the original rule after the cutoff. Strict-past
collisions and gates transfer by genuine history and local-germ equality.
At/after the cutoff there are no collisions, and the actual pointwise
free-flight law is derived by the incoming affine-germ theorem, including
the cutoff itself and time zero.

The auxiliary certificate retains the original initial configuration,
dimension and diameter. The original trajectory's terminal collision may
exist; only the separate continuation omits it. This construction is a
finite-horizon proof tool, not a replacement of the original dynamics,
a local-admissibility extension, selected oracle, source partition,
measurability theorem or existence theorem for new initial data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

noncomputable section

/-- The auxiliary rule agrees strictly before the cutoff and disables
ALL pairs at/after it, including grazing precontacts. -/
def cutoffGoverningProperty {d N : ℕ} {epsilon : ℝ}
    (Pro : ModifiedGoverningProperty d N epsilon) (query : ℝ≥0) :
    ModifiedGoverningProperty d N epsilon :=
  fun time history pair => if time < query then Pro time history pair else false

theorem cutoffGoverningProperty_of_lt {d N : ℕ} {epsilon : ℝ}
    (Pro : ModifiedGoverningProperty d N epsilon) {query time : ℝ≥0}
    (before : time < query) (history : AdmissibleHistory d N epsilon time)
    (pair : DistinctParticlePair N) :
    cutoffGoverningProperty Pro query time history pair = Pro time history pair := by
  simp only [cutoffGoverningProperty, ite_eq_left before]

theorem cutoffGoverningProperty_of_ge {d N : ℕ} {epsilon : ℝ}
    (Pro : ModifiedGoverningProperty d N epsilon) {query time : ℝ≥0}
    (after : query ≤ time) (history : AdmissibleHistory d N epsilon time)
    (pair : DistinctParticlePair N) :
    cutoffGoverningProperty Pro query time history pair = false := by
  simp only [cutoffGoverningProperty, ite_eq_right (not_lt_of_ge after)]

private theorem freeFlightAt_of_trajectory_eventuallyEq
    {d N : ℕ} {gamma delta : RawTrajectory d N} {time : ℝ≥0} {particle : Fin N}
    (agrees : delta =ᶠ[𝓝 time] gamma) (flight : ModifiedFreeFlightAt gamma particle time) :
    ModifiedFreeFlightAt delta particle time := by
  have atTime : delta time = gamma time := agrees.eq_of_nhds
  have transfer : Tendsto Real.toNNReal (𝓝 (time : ℝ)) (𝓝 time) := by
    simpa only [Real.toNNReal_coe] using
      (continuous_real_toNNReal.continuousAt : ContinuousAt Real.toNNReal (time : ℝ)).tendsto
  have germ : originalParticleRealTimePath delta particle =ᶠ[𝓝[Ici 0] (time : ℝ)]
      originalParticleRealTimePath gamma particle :=
    ((transfer.eventually agrees).filter_mono nhdsWithin_le_nhds).mono
      (fun _ equal => congrFun equal particle)
  change HasDerivWithinAt (originalParticleRealTimePath delta particle)
    (Boltzmann.velocity (delta time particle), 0) (Ici 0) (time : ℝ)
  rw [atTime]
  exact flight.congr_of_eventuallyEq_of_mem germ time.2

namespace ModifiedDynamicsCertificate

/-- The SAME literal incoming continuation is an actual certificate of
the explicit cutoff rule, not an assumed certificate of the original rule. -/
def historyFreeContinuationCutoff
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    ModifiedDynamicsCertificate epsilon (cutoffGoverningProperty Pro query) initial := by
  let continuation := historyFreeContinuation (restrictTrajectory certificate.trajectory query)
  have admissible : AdmissibleTrajectory epsilon continuation :=
    admissibleTrajectory_historyFreeContinuation certificate.admissible query
  have history : TrajectoryPrefixEquivalent query continuation certificate.trajectory :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory certificate.trajectory query)
  have historyAt (time : ℝ≥0) (before : time < query) :
      TrajectoryPrefixEquivalent time continuation certificate.trajectory := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro earlier earlierBound
    exact (trajectoryPrefixEquivalent_iff.mp history) earlier (earlierBound.trans before.le)
  have collisionIff (time : ℝ≥0) (pair : DistinctParticlePair N) :
      ParticlePairCollisionAt epsilon continuation time pair ↔
        ModifiedCollisionEnabledAt (cutoffGoverningProperty Pro query)
          continuation admissible time pair := by
    by_cases before : time < query
    · have pairs : ParticlePairCollisionAt epsilon continuation time pair ↔
          ParticlePairCollisionAt epsilon certificate.trajectory time pair := by
        constructor
        · rintro ⟨first, second, normal, pairEq, collision⟩
          exact ⟨first, second, normal, pairEq,
            (history.collisionAtPair_iff_of_lt before epsilon first second normal).mp collision⟩
        · rintro ⟨first, second, normal, pairEq, collision⟩
          exact ⟨first, second, normal, pairEq,
            (history.collisionAtPair_iff_of_lt before epsilon first second normal).mpr collision⟩
      have enabled := modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro
        admissible certificate.admissible (historyAt time before) pair
      simpa only [ModifiedCollisionEnabledAt, cutoffGoverningProperty, ite_eq_left before] using
        pairs.trans ((certificate.collision_iff_enabled time pair).trans enabled.symm)
    · constructor
      · rintro ⟨first, second, normal, _pairEq, collision⟩
        have impossible := ((collisionAt_historyFreeContinuation_iff
          certificate.admissible query time).mp ⟨first, second, normal, collision⟩).1
        exact (before impossible).elim
      · rintro ⟨_precollisional, enabled⟩
        have impossible : false = true := by
          simpa only [cutoffGoverningProperty, ite_eq_right before] using enabled
        exact Bool.false_ne_true impossible |>.elim
  refine {
    dimension_at_least_two := certificate.dimension_at_least_two
    diameter_positive := certificate.diameter_positive
    trajectory := continuation
    admissible := admissible
    initial := ((trajectoryPrefixEquivalent_iff.mp history) 0 zero_le).trans certificate.initial
    collision_iff_enabled := collisionIff
    freeFlight := ?_ }
  intro particle time notEnabled
  by_cases before : time < query
  · have notOriginal : ¬ ModifiedParticleEnabledAt Pro certificate.trajectory
        certificate.admissible particle time := by
      rintro ⟨partner, different, enabled⟩
      have transported := (modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro
        admissible certificate.admissible (historyAt time before)
        (distinctParticlePair particle partner different)).mpr enabled
      apply notEnabled
      refine ⟨partner, different, ?_⟩
      simpa only [ModifiedCollisionEnabledAt, cutoffGoverningProperty, ite_eq_left before] using
        transported
    have agrees : continuation =ᶠ[𝓝 time] certificate.trajectory := by
      filter_upwards [Iio_mem_nhds before] with earlier earlierBound
      exact (trajectoryPrefixEquivalent_iff.mp history) earlier earlierBound.le
    exact freeFlightAt_of_trajectory_eventuallyEq agrees
      (certificate.freeFlight particle time notOriginal)
  · exact certificate.freeFlightAt_historyFreeContinuation_of_ge
      regular time (le_of_not_gt before) particle

/-- The new certificate carries the literal original incoming continuation,
not a chosen trajectory with the same event counts. -/
theorem historyFreeContinuationCutoff_trajectory
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon} {initial : Configuration d N}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    (certificate.historyFreeContinuationCutoff regular).trajectory =
      historyFreeContinuation (restrictTrajectory certificate.trajectory query) := rfl

end ModifiedDynamicsCertificate

end

end Boltzmann.HardSphere
