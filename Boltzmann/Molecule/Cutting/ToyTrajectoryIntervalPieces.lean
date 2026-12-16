module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryMaximalPieces

/-!
# Global maximal pieces from actual open free-flight intervals

A nonempty interval seed extends to its unique original global maximal
piece. Its two actual endpoint approaches persist under inclusion, without
asserting that the global carrier ends at either endpoint or at the horizon.
At a participating collision, the incoming and outgoing original maximal
pieces are different because one free-flight carrier cannot contain a
neighborhood of its particle's velocity discontinuity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

/-- An actual nonempty open free-flight interval whose left endpoint is
in the closed horizon determines its unique original global maximal piece.
That same piece approaches the lower endpoint from above and the upper
endpoint from below. Its global time carrier is not otherwise prescribed. -/
theorem toy_exists_unique_maximalTrajectoryLinearPiece_of_Ioo
    {d N : ℕ} (gamma : RawTrajectory d N) (horizon : ℝ≥0)
    (particle : Fin N) (lower upper : ℝ≥0) (horder : lower < upper)
    (hwindow : lower ≤ horizon)
    (hflight : ParticleFreeFlightOn gamma particle (Set.Ioo lower upper)) :
    ∃! piece : MaximalTrajectoryLinearPiece gamma horizon,
      piece.1.particle = particle ∧ Set.Ioo lower upper ⊆ piece.1.times ∧
        piece.1.ApproachesTimeFromSide .top lower ∧
        piece.1.ApproachesTimeFromSide .bottom upper := by
  let seed : TrajectoryLinearPiece gamma horizon :=
    { particle := particle
      times := Set.Ioo lower upper
      nonempty := Set.nonempty_Ioo.mpr horder
      ordConnected := inferInstance
      closureMeetsHorizon := ⟨lower, by
        rw [closure_Ioo horder.ne]
        exact ⟨le_rfl, horder.le⟩, ⟨zero_le, hwindow⟩⟩
      freeFlight := hflight }
  obtain ⟨piece, hcontains, hunique⟩ :=
    toy_exists_unique_maximalTrajectoryLinearPiece_extension seed
  have htop : piece.1.ApproachesTimeFromSide .top lower := by
    apply closure_mono (show Set.Ioo lower upper ⊆ piece.1.times ∩ Set.Ioi lower from
      fun _ ht => ⟨hcontains.2 ht, ht.1⟩)
    rw [closure_Ioo horder.ne]
    exact ⟨le_rfl, horder.le⟩
  have hbottom : piece.1.ApproachesTimeFromSide .bottom upper := by
    apply Or.inl
    apply closure_mono (show Set.Ioo lower upper ⊆ piece.1.times ∩ Set.Iio upper from
      fun _ ht => ⟨hcontains.2 ht, ht.2⟩)
    rw [closure_Ioo horder.ne]
    exact ⟨horder.le, le_rfl⟩
  refine ⟨piece, ⟨hcontains.1.symm, hcontains.2, htop, hbottom⟩, ?_⟩
  intro other hother
  exact hunique other ⟨hother.1.symm, hother.2.1⟩

/-- Incoming and outgoing original maximal pieces of a particle at an
actual participating collision cannot be the same global piece. -/
theorem toy_maximalTrajectoryLinearPiece_ne_of_collision_approaches
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0} {epsilon : ℝ}
    (incoming outgoing : MaximalTrajectoryLinearPiece gamma horizon) {time : ℝ≥0}
    (hbottom : incoming.1.ApproachesTimeFromSide .bottom time)
    (htop : outgoing.1.ApproachesTimeFromSide .top time)
    (hcollision : ParticleParticipatesInCollisionAt epsilon gamma time incoming.1.particle) :
    incoming ≠ outgoing := by
  intro heq
  subst outgoing
  obtain ⟨upper, hupper, htimeUpper⟩ :=
    TrajectoryLinearPiece.exists_lt_of_approaches_top htop
  apply incoming.1.not_participates_of_times_mem_nhds _ hcollision
  rcases hbottom with hclosure | ⟨hzero, hmem⟩
  · have hnonempty : (incoming.1.times ∩ Set.Iio time).Nonempty := by
      by_contra hnone
      rw [Set.not_nonempty_iff_eq_empty.mp hnone, closure_empty] at hclosure
      exact hclosure
    obtain ⟨lower, hlower, hlowerTime⟩ := hnonempty
    exact Filter.mem_of_superset (Ioo_mem_nhds hlowerTime htimeUpper)
      (fun _ ht => incoming.1.ordConnected.out hlower hupper ⟨ht.1.le, ht.2.le⟩)
  · subst time
    exact Filter.mem_of_superset (isOpen_Iio.mem_nhds htimeUpper)
      (fun _ ht => incoming.1.ordConnected.out hmem hupper ⟨zero_le, ht.le⟩)

end Boltzmann.Molecule
