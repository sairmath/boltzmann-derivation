module

public import Boltzmann.HardSphere.CanonicalCollisionWordEdgePhases
public import Boltzmann.Molecule.PhysicalCollisionWordGapTimeCells
public import Boltzmann.HardSphere.CanonicalCollisionWordParticleEvents
public import Boltzmann.HardSphere.ParticleInitialFreeFlight
public import Boltzmann.HardSphere.CertifiedCutoffGoverningContinuation

/-!
# The actual incoming continuation on every original word gap

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.1,
3.7--3.8 and 3.15--3.17, and Remark 7.4(1), printed pages 25--30
and 64--65. The original edge time cell is strictly after its previous
own touch and includes its next touch as an incoming endpoint. The
literal history free continuation follows the derived phase of that
SAME gap on the ENTIRE cell, including the unbounded final gap.

Only this particle's intermediate collisions are excluded. Other
particles may collide inside its gap. The positive-gap outgoing limit
is derived from the actual preceding event and strict-prefix germ;
the zero gap uses the genuine initial value. Isolated particles, a
zero-time event and a zero query require no artificial boundary event.

The auxiliary continuation is certified by its existing cutoff rule,
not by the unrestricted original future governing rule. No additional
phase alignment, noGrid, noncollision at the original query, global
collision-free interval, assembled-trajectory identity, maximal-piece
bijection, layer or topological reduction is assumed or asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Filter Set Boltzmann.Molecule
open scoped NNReal Topology

noncomputable section

/-- The literal incoming-history continuation reads the genuinely assigned
phase on the entire original gap cell, with its original physical label
and clock. The final gap has no added upper bound at the history query. -/
theorem historyFreeContinuation_eq_freeTransport_gapPhase
    {d N : ℕ} {epsilon : ℝ}
    {Pro : ModifiedGoverningProperty d N epsilon}
    {initial : Configuration d N} {query : ℝ≥0}
    (certificate : ModifiedDynamicsCertificate epsilon Pro initial)
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (particle : Fin N)
    (gap : Fin (physicalCollisionWordTouchCount regular.strictPastCollisionOrderedPairs
      particle + 1))
    (time : ℝ≥0)
    (cell : time ∈ definition73EdgeTimeCell
      (fun atom => (regular.strictPastCollisionWordAtomTime atom : ℝ))
      (physicalCollisionWordGapEdge regular.strictPastCollisionOrderedPairs particle gap)) :
    historyFreeContinuation (restrictTrajectory certificate.trajectory query) time particle =
      Kinetic.freeTransport (time : ℝ)
        (certificate.strictPastCollisionWordGapPhase regular ⟨particle, gap⟩) := by
  let word := regular.strictPastCollisionOrderedPairs
  let continuation := certificate.historyFreeContinuationCutoff regular
  let eventTime : Fin word.length → ℝ≥0 := fun event =>
    regular.strictPastCollisionTime
      (Fin.cast regular.strictPastCollisionOrderedPairs_length event)
  let ownTime : Fin (physicalCollisionWordTouchCount word particle) → ℝ≥0 :=
    fun index => eventTime (physicalCollisionWordTouchEvent word particle index)
  have eventTimeStrict : StrictMono eventTime := by
    intro first second before
    exact regular.strictMono_strictPastCollisionTime
      (show Fin.cast regular.strictPastCollisionOrderedPairs_length first <
        Fin.cast regular.strictPastCollisionOrderedPairs_length second from before)
  have ownTimeStrict : StrictMono ownTime :=
    eventTimeStrict.comp (physicalCollisionWordTouchEvent_strictMono word particle)
  have bounds :
      (∀ index : Fin (physicalCollisionWordTouchCount word particle),
        index.val + 1 = gap.val → ownTime index < time) ∧
      (∀ index : Fin (physicalCollisionWordTouchCount word particle),
        index.val = gap.val → time ≤ ownTime index) := by
    have original := (mem_definition73PhysicalCollisionWordGapTimeCell_iff
      word (fun event => (eventTime event : ℝ)) particle gap time).mp cell
    constructor
    · intro index rank
      exact_mod_cast original.1 index rank
    · intro index rank
      exact_mod_cast original.2 index rank
  have actualEvents (atTime : ℝ≥0)
      (collision : ParticleCollisionAt epsilon continuation.trajectory particle atTime) :
      ∃ index : Fin (physicalCollisionWordTouchCount word particle),
        ownTime index = atTime := by
    have original : ParticleCollisionAt epsilon
        (historyFreeContinuation (restrictTrajectory certificate.trajectory query))
        particle atTime := by
      rw [show continuation.trajectory =
        historyFreeContinuation (restrictTrajectory certificate.trajectory query) from
          certificate.historyFreeContinuationCutoff_trajectory regular] at collision
      exact collision
    obtain ⟨event, member, clock⟩ :=
      (regular.particleCollisionAt_historyFreeContinuation_iff_wordTouch particle atTime).mp
        original
    let index : Fin (physicalCollisionWordTouchCount word particle) :=
      ⟨((physicalCollisionWordTouches word particle).filter
          fun earlier => earlier < event).card,
        finiteTouchRank_lt_card (physicalCollisionWordTouches word particle) event member⟩
    refine ⟨index, ?_⟩
    have decode : physicalCollisionWordTouchEvent word particle index = event :=
      orderEmbOfFin_finiteTouchRank (physicalCollisionWordTouches word particle) event member
    change eventTime (physicalCollisionWordTouchEvent word particle index) = atTime
    rw [decode]
    exact clock
  have beforeGap (index : Fin (physicalCollisionWordTouchCount word particle))
      (earlier : ownTime index < time) : index.val < gap.val := by
    by_contra notBefore
    have gapLe : gap.val ≤ index.val := Nat.le_of_not_gt notBefore
    let next : Fin (physicalCollisionWordTouchCount word particle) :=
      ⟨gap.val, lt_of_le_of_lt gapLe index.isLt⟩
    have upper : time ≤ ownTime next := bounds.2 next rfl
    have ordered : ownTime next ≤ ownTime index :=
      ownTimeStrict.monotone (show next ≤ index from gapLe)
    exact (not_lt_of_ge (upper.trans ordered)) earlier
  by_cases zeroGap : gap.val = 0
  · have noPrior (atTime : ℝ≥0) (earlier : atTime < time) :
        ¬ ParticleCollisionAt epsilon continuation.trajectory particle atTime := by
      intro collision
      obtain ⟨index, clock⟩ := actualEvents atTime collision
      have rank := beforeGap index (by rw [clock]; exact earlier)
      omega
    have reader := continuation.particle_eq_freeTransport_initial_of_no_prior_collision
      particle time noPrior
    have phase : certificate.strictPastCollisionWordGapPhase regular ⟨particle, gap⟩ =
        initial particle := by
      simp only [strictPastCollisionWordGapPhase, dite_eq_left zeroGap]
    rw [phase]
    exact reader
  · let previous : Fin (physicalCollisionWordTouchCount word particle) :=
      ⟨gap.val - 1, by
        change gap.val - 1 <
          physicalCollisionWordTouchCount regular.strictPastCollisionOrderedPairs particle
        have bound := gap.isLt
        omega⟩
    let previousEvent := physicalCollisionWordTouchEvent word particle previous
    let previousIndex := Fin.cast regular.strictPastCollisionOrderedPairs_length previousEvent
    let start := ownTime previous
    have startBefore : start < time := bounds.1 previous (by
      dsimp only [previous]
      omega)
    have interval : ParticleCollisionFreeInterval epsilon continuation.trajectory
        particle start time := by
      refine ⟨startBefore, Set.disjoint_left.mpr ?_⟩
      intro atTime inside collision
      obtain ⟨index, clock⟩ := actualEvents atTime collision
      have afterPrevious : previous < index := ownTimeStrict.lt_iff_lt.mp (by
        rw [clock]
        exact inside.1)
      have beforeNext := beforeGap index (by rw [clock]; exact inside.2)
      have previousRank : gap.val - 1 < index.val := afterPrevious
      omega
    have phase : certificate.strictPastCollisionWordGapPhase regular ⟨particle, gap⟩ =
        certificate.strictPastOutgoingLinePhases (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs) regular.strictPastCollisionWordLineLabeling
          regular previousIndex (physicalCollisionWordLineEquivIdentity word particle) := by
      simp only [strictPastCollisionWordGapPhase, dite_eq_right zeroGap]
      rfl
    have actualLimit : Tendsto (fun atTime => certificate.trajectory atTime particle)
        (𝓝[Ioi start] start)
        (𝓝 (Kinetic.freeTransport (start : ℝ)
          (certificate.strictPastCollisionWordGapPhase regular ⟨particle, gap⟩))) := by
      rw [phase]
      exact (tendsto_pi_nhds.mp
        (certificate.strictPastLinePhases_actualUpdate (M := physicalCollisionWordRawIncidence regular.strictPastCollisionOrderedPairs)
          regular.strictPastCollisionWordLineLabeling regular previousIndex).2.2) particle
    have beforeQuery : start < query :=
      (regular.strictPastCollisionTime_spec previousIndex).2
    have history : TrajectoryPrefixEquivalent query continuation.trajectory
        certificate.trajectory :=
      restrictTrajectory_historyFreeContinuation (restrictTrajectory certificate.trajectory query)
    have nearby : continuation.trajectory =ᶠ[𝓝 start] certificate.trajectory := by
      filter_upwards [Iio_mem_nhds beforeQuery] with atTime earlier
      exact (trajectoryPrefixEquivalent_iff.mp history) atTime earlier.le
    have germ : (fun atTime => continuation.trajectory atTime particle)
        =ᶠ[𝓝[Ioi start] start] (fun atTime => certificate.trajectory atTime particle) :=
      (nearby.filter_mono nhdsWithin_le_nhds).mono
        (fun _ equal => congrFun equal particle)
    have outgoing : Tendsto (fun atTime => continuation.trajectory atTime particle)
        (𝓝[Ioi start] start)
        (𝓝 (Kinetic.freeTransport (start : ℝ)
          (certificate.strictPastCollisionWordGapPhase regular ⟨particle, gap⟩))) :=
      (tendsto_congr' germ).mpr actualLimit
    have reader := continuation.particle_eq_freeTransport_of_collisionFreeInterval_of_outgoing
      interval outgoing (show time ∈ Ioc start time from ⟨startBefore, le_rfl⟩)
    calc
      _ = Kinetic.freeTransport ((time : ℝ) - (start : ℝ))
          (Kinetic.freeTransport (start : ℝ)
            (certificate.strictPastCollisionWordGapPhase regular ⟨particle, gap⟩)) := reader
      _ = _ := by rw [← Kinetic.freeTransport_add, sub_add_cancel]

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
