module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryOrderedPieces
public import Boltzmann.Molecule.Cutting.ToyTrajectoryPieceWindowCoverage
public import Boltzmann.Molecule.Cutting.ToySortedParticleFreeFlight

/-!
# Original maximal pieces of one sorted particle from its actual events

The only schedule input is the exact original per-particle discontinuity
classification by internal cuts. Local sorted-particle continuity proves
free flight on every gap even when unrelated particles collide there.
The actual original collision law turns each internal jump into particle
participation. Sorted regularity and endpoint crossing avoidance supply the
remaining premises of the original global maximal-piece enumeration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- Under original local admissibility, at an actual window time a specified
particle participates in a collision exactly when its original velocity is
discontinuous. If it is the second particle of the supplied collision, the
existing ordered collision swap supplies its original first-particle witness. -/
theorem AdmissibleTrajectoryOn.toy_participates_iff_discontinuous
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {times : Set ℝ≥0}
    (admissible : AdmissibleTrajectoryOn epsilon gamma times)
    {time : ℝ≥0} (htime : time ∈ times) (particle : Fin N) :
    ParticleParticipatesInCollisionAt epsilon gamma time particle ↔
      VelocityDiscontinuousAt gamma particle time := by
  constructor
  · rintro ⟨other, normal, hcollision⟩
    exact hcollision.discontinuities.first
  · intro hjump
    obtain ⟨first, second, normal, hcollision⟩ :=
      admissible.collisionLaw htime ⟨particle, hjump⟩
    rcases (hcollision.discontinuities.only particle).mp hjump with hfirst | hsecond
    · subst particle
      exact ⟨second, normal, hcollision⟩
    · subst particle
      exact ⟨first, -normal, hcollision.swap⟩

/-- For the actual sorted trajectory, an exact original jump classification
by strictly ordered internal cuts yields the original global maximal-piece
equivalence. No free-flight, endpoint regularity, expected-piece, or coverage
certificate is supplied. Avoidance of the complete original crossing set
at zero and the horizon remains explicit, as does local admissibility.
The positive diameter hypothesis retains the physical source domain. -/
theorem toySortedRodTrajectory_exists_maximalPieceEquiv_of_ordered_events
    {d N k : ℕ} (direction : Velocity d) (hunit : ‖direction‖ = 1)
    (epsilon : ℝ) (_hepsilon : 0 < epsilon) (X V : Fin N → ℝ)
    (hV : Function.Injective V) (horizon : ℝ≥0) (particle : Fin N)
    (cuts : Fin (k + 2) → ℝ≥0) (hcuts : StrictMono cuts)
    (hzero : cuts 0 = 0) (hlast : cuts (Fin.last (k + 1)) = horizon)
    (hnoZero : (0 : ℝ) ∉ toyAffineCrossingTimes X V)
    (hnoHorizon : (horizon : ℝ) ∉ toyAffineCrossingTimes X V)
    (hadmissible : AdmissibleTrajectoryOn epsilon
      (toySortedRodTrajectory direction epsilon X V) (Set.Icc 0 horizon))
    (hEvents : ∀ time ∈ Set.Icc 0 horizon,
      VelocityDiscontinuousAt (toySortedRodTrajectory direction epsilon X V) particle time ↔
        ∃ index : Fin (k + 2), 0 < index.val ∧ index.val < k + 1 ∧ time = cuts index) :
    ∃ correspondence : Fin (k + 1) ≃
        {piece : MaximalTrajectoryLinearPiece
          (toySortedRodTrajectory direction epsilon X V) horizon // piece.1.particle = particle},
      (∀ index, Set.Ioo (cuts index.castSucc) (cuts index.succ) ⊆
        (correspondence index).1.1.times) ∧
      (∀ index, Set.Ioc (cuts index.castSucc) (cuts index.succ) ⊆
        (correspondence index).1.1.times) ∧
      (0 : ℝ≥0) ∈ (correspondence 0).1.1.times := by
  have hdirection : direction ≠ 0 := by
    intro hzeroDirection
    simp only [hzeroDirection, norm_zero, zero_ne_one] at hunit
  have hcutWindow (index : Fin (k + 2)) : cuts index ∈ Set.Icc 0 horizon := by
    refine ⟨by positivity, ?_⟩
    rw [← hlast]
    exact hcuts.monotone (Fin.le_last index)
  apply toy_exists_maximalPieceEquiv_of_ordered_cuts
    (toySortedRodTrajectory direction epsilon X V) epsilon horizon particle cuts hcuts hzero hlast
  · intro index
    apply toySortedRodTrajectory_freeFlightOn_of_particle_continuous
      direction hdirection epsilon X V hV particle isPreconnected_Ioo
    intro time htime
    by_contra hjump
    have hwindow : time ∈ Set.Icc 0 horizon :=
      ⟨by positivity, htime.2.le.trans (hcutWindow index.succ).2⟩
    obtain ⟨event, _, _, hevent⟩ := (hEvents time hwindow).mp hjump
    have hbefore : index.castSucc < event := hcuts.lt_iff_lt.mp (hevent ▸ htime.1)
    have hafter : event < index.succ := hcuts.lt_iff_lt.mp (hevent ▸ htime.2)
    have hbeforeValue : index.val < event.val := hbefore
    have hafterValue : event.val < index.val + 1 := hafter
    omega
  · intro index
    exact (toySortedRodTrajectory_position_continuous direction epsilon X V particle).continuousAt
  · intro index
    exact toySortedRodTrajectory_velocity_leftContinuous direction epsilon X V hV particle
      (cuts index.succ)
  · exact (toySortedRodTrajectory_position_continuous direction epsilon X V particle).continuousAt
  · exact toySortedRodTrajectory_velocity_continuous_of_not_crossing
      direction epsilon X V hV particle 0 (by simpa using hnoZero)
  · intro index hpositive hnotLast
    apply (hadmissible.toy_participates_iff_discontinuous (hcutWindow index) particle).mpr
    exact (hEvents (cuts index) (hcutWindow index)).mpr ⟨index, hpositive, hnotLast, rfl⟩
  · intro piece _
    exact toySortedRodTrajectory_maximalPiece_meets_window direction epsilon X V hV horizon
      hnoHorizon piece

end Boltzmann.Molecule
