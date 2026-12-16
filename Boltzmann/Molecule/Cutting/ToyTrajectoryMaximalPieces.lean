module

public import Boltzmann.Molecule.TrajectoryPieceUniqueness
public import Mathlib.Order.Interval.Set.OrdConnectedComponent

/-!
# Actual global maximal extensions of original trajectory pieces

The existing order-connected component of the set where one original
free-flight formula holds gives a global maximal original trajectory piece.
Its carrier is on the whole nonnegative time axis; only its closure must
meet the original horizon. Nothing is truncated at that horizon, and no
post-horizon event is ignored.

This construction needs no regularity or finiteness assumption. Those
properties are needed later to identify an explicit interval carrier and
its event endpoints, not for existence of the original maximal extension.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- Every original nonempty free-flight piece has a unique global maximal
extension on its same original particle. The carrier is constructed using
the existing order-connected component of its actual affine phase law;
no maximality, interval endpoint or carrier equivalence is assumed. -/
theorem toy_exists_unique_maximalTrajectoryLinearPiece_extension
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon) :
    ∃! maximal : MaximalTrajectoryLinearPiece gamma horizon,
      piece.ContainedIn maximal.1 := by
  obtain ⟨anchor, hanchor⟩ := piece.nonempty
  obtain ⟨x, v, hposition, hvelocity⟩ := piece.freeFlight
  let agreement : Set ℝ≥0 := {time |
    trajectoryPosition gamma piece.particle time = x + (time : ℝ) • v ∧
      trajectoryVelocity gamma piece.particle time = v}
  have hpieceAgreement : piece.times ⊆ agreement :=
    fun _ ht => ⟨hposition ht, hvelocity ht⟩
  letI : piece.times.OrdConnected := piece.ordConnected
  have hpieceComponent : piece.times ⊆ Set.ordConnectedComponent agreement anchor :=
    Set.subset_ordConnectedComponent hanchor hpieceAgreement
  let extension : TrajectoryLinearPiece gamma horizon :=
    { particle := piece.particle
      times := Set.ordConnectedComponent agreement anchor
      nonempty := ⟨anchor, hpieceComponent hanchor⟩
      ordConnected := inferInstance
      closureMeetsHorizon := piece.closureMeetsHorizon.mono
        (Set.inter_subset_inter_left _ (closure_mono hpieceComponent))
      freeFlight := ⟨x, v,
        fun _ ht => (Set.ordConnectedComponent_subset ht).1,
        fun _ ht => (Set.ordConnectedComponent_subset ht).2⟩ }
  have hmaximal : extension.IsMaximal := by
    apply extension.isMaximal_iff.mpr
    intro larger hcontained
    have hsameParticle : piece.particle = larger.particle := hcontained.1
    have hanchorLarger : anchor ∈ larger.times := hcontained.2 (hpieceComponent hanchor)
    have hlargerFlight : ParticleFreeFlightOn gamma piece.particle larger.times := by
      rw [hsameParticle]
      exact larger.freeFlight
    obtain ⟨y, w, hpositionLarger, hvelocityLarger⟩ := hlargerFlight
    have hv : v = w := (hvelocity hanchor).symm.trans (hvelocityLarger hanchorLarger)
    have hx : x = y := by
      have h := (hposition hanchor).symm.trans (hpositionLarger hanchorLarger)
      dsimp only at h
      rw [← hv] at h
      exact add_right_cancel h
    have hlargerAgreement : larger.times ⊆ agreement := by
      intro time ht
      change trajectoryPosition gamma piece.particle time = x + (time : ℝ) • v ∧
        trajectoryVelocity gamma piece.particle time = v
      rw [hx, hv]
      exact ⟨hpositionLarger ht, hvelocityLarger ht⟩
    letI : larger.times.OrdConnected := larger.ordConnected
    exact Set.subset_ordConnectedComponent hanchorLarger hlargerAgreement
  refine ⟨⟨extension, hmaximal⟩, ⟨rfl, hpieceComponent⟩, ?_⟩
  intro other hother
  exact maximalTrajectoryLinearPiece_eq_of_mem other ⟨extension, hmaximal⟩
    hother.1.symm (hother.2 hanchor) (hpieceComponent hanchor)

/-- At every actual nonnegative time in the original closed horizon there
is one unique original maximal piece of the specified particle containing
that time. Its global carrier may extend beyond the horizon. This existence
statement alone does not assert that the carrier has nonempty interior. -/
theorem toy_exists_unique_maximalTrajectoryLinearPiece_at
    {d N : ℕ} (gamma : RawTrajectory d N) (horizon : ℝ≥0)
    (particle : Fin N) (time : ℝ≥0) (htime : time ≤ horizon) :
    ∃! maximal : MaximalTrajectoryLinearPiece gamma horizon,
      maximal.1.particle = particle ∧ time ∈ maximal.1.times := by
  let seed : TrajectoryLinearPiece gamma horizon :=
    { particle := particle
      times := {time}
      nonempty := ⟨time, rfl⟩
      ordConnected := inferInstance
      closureMeetsHorizon := ⟨time, subset_closure (by rfl), ⟨by positivity, htime⟩⟩
      freeFlight := ⟨trajectoryPosition gamma particle time -
          (time : ℝ) • trajectoryVelocity gamma particle time,
        trajectoryVelocity gamma particle time,
        by intro t ht; rcases ht with rfl; simp,
        by intro t ht; rcases ht with rfl; rfl⟩ }
  obtain ⟨maximal, hcontains, _⟩ :=
    toy_exists_unique_maximalTrajectoryLinearPiece_extension seed
  refine ⟨maximal, ⟨hcontains.1.symm, hcontains.2 rfl⟩, ?_⟩
  intro other hother
  exact maximalTrajectoryLinearPiece_eq_of_mem other maximal
    (hother.1.trans hcontains.1) hother.2 (hcontains.2 rfl)

end Boltzmann.Molecule
