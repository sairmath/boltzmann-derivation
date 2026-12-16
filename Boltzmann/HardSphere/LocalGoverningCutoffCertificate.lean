module

public import Boltzmann.HardSphere.LocalHistoryFreeContinuationPointwiseFlight
public import Boltzmann.HardSphere.CertifiedCutoffGoverningContinuation

/-!
# Constructing a cutoff certificate from genuinely local governing laws

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7
and 3.15--3.17, Remark 3.16 and Appendix A, printed pages 27,
29--30 and 186--188. The input is an arbitrary actual regular trajectory,
not a global certificate of the original governing property.

The collision iff and pointwise free-flight equation are required only
STRICTLY BEFORE the cutoff. Its actual finite history and global
admissibility provide the incoming continuation and the last-cell
derivative at the cutoff. The constructed trajectory is certified by the
EXPLICIT auxiliary cutoff rule, which is false at/after the cutoff.

No original-rule law at or after the cutoff, terminal-collision exclusion,
phase alignment, assumed affine germ or globally certified candidate is
required. Global admissibility is still explicit through RegularTrajectoryOn;
this does NOT turn local AdmissibleTrajectoryOn into global admissibility.
There is no initial-data existence, selected-map measurability, finite-word
source equivalence or original-flow claim.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

noncomputable section

private theorem localFreeFlightAt_of_trajectory_eventuallyEq
    {d N : ℕ} {gamma delta : RawTrajectory d N} {time : ℝ≥0} {particle : Fin N}
    (agrees : delta =ᶠ[𝓝 time] gamma) (flight : OriginalFreeFlightAt gamma particle time) :
    OriginalFreeFlightAt delta particle time := by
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

/-- Local governing equations on the actual finite strict past construct
an actual global certificate for the auxiliary cutoff rule and literal
incoming free continuation. No original governing future is assumed. -/
def historyFreeContinuationCutoffOfLocalLaws
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (Pro : ModifiedGoverningProperty d N epsilon)
    (dimension : 2 ≤ d) (diameter : 0 < epsilon)
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon gamma query)
    (collisions : ∀ time : ℝ≥0, time < query → ∀ pair : DistinctParticlePair N,
      ParticlePairCollisionAt epsilon gamma time pair ↔
        ModifiedCollisionEnabledAt Pro gamma regular.admissible time pair)
    (flight : ∀ (particle : Fin N) (time : ℝ≥0), time < query →
      ¬ ModifiedParticleEnabledAt Pro gamma regular.admissible particle time →
        OriginalFreeFlightAt gamma particle time) :
    ModifiedDynamicsCertificate epsilon (cutoffGoverningProperty Pro query) (gamma 0) := by
  let continuation := historyFreeContinuation (restrictTrajectory gamma query)
  have admissible : AdmissibleTrajectory epsilon continuation :=
    admissibleTrajectory_historyFreeContinuation regular.admissible query
  have history : TrajectoryPrefixEquivalent query continuation gamma :=
    restrictTrajectory_historyFreeContinuation (restrictTrajectory gamma query)
  have historyAt (time : ℝ≥0) (before : time < query) :
      TrajectoryPrefixEquivalent time continuation gamma := by
    apply trajectoryPrefixEquivalent_iff.mpr
    intro earlier earlierBound
    exact (trajectoryPrefixEquivalent_iff.mp history) earlier (earlierBound.trans before.le)
  have localLaw : ∀ (particle : Fin N) (time : ℝ≥0), time < query →
      ¬ ParticleCollisionAt epsilon gamma particle time →
        OriginalFreeFlightAt gamma particle time := by
    intro particle time before noCollision
    apply flight particle time before
    rintro ⟨partner, different, enabled⟩
    have actual := (collisions time before (distinctParticlePair particle partner different)).mpr
      enabled
    obtain ⟨normal, actual⟩ :=
      (particlePairCollisionAt_distinctParticlePair_iff different).mp actual
    exact noCollision ⟨partner, normal, actual⟩
  refine {
    dimension_at_least_two := dimension
    diameter_positive := diameter
    trajectory := continuation
    admissible := admissible
    initial := (trajectoryPrefixEquivalent_iff.mp history) 0 zero_le
    collision_iff_enabled := ?_
    freeFlight := ?_ }
  · intro time pair
    by_cases before : time < query
    · have pairs : ParticlePairCollisionAt epsilon continuation time pair ↔
          ParticlePairCollisionAt epsilon gamma time pair := by
        constructor
        · rintro ⟨first, second, normal, pairEq, collision⟩
          exact ⟨first, second, normal, pairEq,
            (history.collisionAtPair_iff_of_lt before epsilon first second normal).mp collision⟩
        · rintro ⟨first, second, normal, pairEq, collision⟩
          exact ⟨first, second, normal, pairEq,
            (history.collisionAtPair_iff_of_lt before epsilon first second normal).mpr collision⟩
      have enabled := modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro
        admissible regular.admissible (historyAt time before) pair
      simpa only [ModifiedCollisionEnabledAt, cutoffGoverningProperty, ite_eq_left before] using
        pairs.trans ((collisions time before pair).trans enabled.symm)
    · constructor
      · rintro ⟨first, second, normal, _pairEq, collision⟩
        have impossible := ((collisionAt_historyFreeContinuation_iff
          regular.admissible query time).mp ⟨first, second, normal, collision⟩).1
        exact (before impossible).elim
      · rintro ⟨_precollisional, enabled⟩
        have impossible : false = true := by
          simpa only [cutoffGoverningProperty, ite_eq_right before] using enabled
        exact (Bool.false_ne_true impossible).elim
  · intro particle time notEnabled
    by_cases before : time < query
    · have notOriginal : ¬ ModifiedParticleEnabledAt Pro gamma
          regular.admissible particle time := by
        rintro ⟨partner, different, enabled⟩
        have transported := (modifiedCollisionEnabledAt_iff_of_prefixEquivalent Pro
          admissible regular.admissible (historyAt time before)
          (distinctParticlePair particle partner different)).mpr enabled
        apply notEnabled
        refine ⟨partner, different, ?_⟩
        simpa only [ModifiedCollisionEnabledAt, cutoffGoverningProperty, ite_eq_left before] using
          transported
      have agrees : continuation =ᶠ[𝓝 time] gamma := by
        filter_upwards [Iio_mem_nhds before] with earlier earlierBound
        exact (trajectoryPrefixEquivalent_iff.mp history) earlier earlierBound.le
      exact localFreeFlightAt_of_trajectory_eventuallyEq agrees
        (flight particle time before notOriginal)
    · exact freeFlightAt_historyFreeContinuation_of_localLaw_of_ge
        regular localLaw time (le_of_not_gt before) particle

/-- The constructed certificate retains the SAME literal incoming history
and free continuation, with no chosen candidate or trajectory alignment. -/
theorem historyFreeContinuationCutoffOfLocalLaws_trajectory
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N}
    (Pro : ModifiedGoverningProperty d N epsilon)
    (dimension : 2 ≤ d) (diameter : 0 < epsilon)
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon gamma query)
    (collisions : ∀ time : ℝ≥0, time < query → ∀ pair : DistinctParticlePair N,
      ParticlePairCollisionAt epsilon gamma time pair ↔
        ModifiedCollisionEnabledAt Pro gamma regular.admissible time pair)
    (flight : ∀ (particle : Fin N) (time : ℝ≥0), time < query →
      ¬ ModifiedParticleEnabledAt Pro gamma regular.admissible particle time →
        OriginalFreeFlightAt gamma particle time) :
    (historyFreeContinuationCutoffOfLocalLaws Pro dimension diameter regular
      collisions flight).trajectory =
      historyFreeContinuation (restrictTrajectory gamma query) := rfl

end

end Boltzmann.HardSphere
