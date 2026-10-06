module

public import Boltzmann.Molecule.TrajectoryPieceTransport

/-!
# Maximal trajectory pieces along a particle embedding

Restricting a trajectory along an injective particle map preserves the entire
global time carrier of every maximal linear piece. Conversely, every ambient
maximal piece whose particle lies in the injection range pulls back uniquely.

No time carrier is truncated: the global maximality and
closure-meets-horizon convention, including outgoing boundary germs, is
retained exactly.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

/-- Particle free flight is unchanged when a trajectory is restricted along
an injective particle map. -/
theorem particleFreeFlightOn_restrictEmbedding_iff
    {d N K : ℕ} (trajectory : RawTrajectory d N) (embedding : Fin K ↪ Fin N)
    (particle : Fin K) (times : Set ℝ≥0) :
    ParticleFreeFlightOn (fun terminal i => trajectory terminal (embedding i))
        particle times ↔
      ParticleFreeFlightOn trajectory (embedding particle) times := by
  rfl

/-- Push one local linear piece to the ambient trajectory, retaining its
complete time set. -/
def trajectoryLinearPieceMapEmbedding
    {d N K : ℕ} (trajectory : RawTrajectory d N) (embedding : Fin K ↪ Fin N)
    {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece
      (fun terminal i => trajectory terminal (embedding i)) horizon) :
    TrajectoryLinearPiece trajectory horizon where
  particle := embedding piece.particle
  times := piece.times
  nonempty := piece.nonempty
  ordConnected := piece.ordConnected
  closureMeetsHorizon := piece.closureMeetsHorizon
  freeFlight := (particleFreeFlightOn_restrictEmbedding_iff trajectory embedding
    piece.particle piece.times).mp piece.freeFlight

/-- Ambient maximality of the pushed piece follows by pulling any proposed
same-particle extension back along the injection. -/
theorem trajectoryLinearPieceMapEmbedding_isMaximal
    {d N K : ℕ} (trajectory : RawTrajectory d N) (embedding : Fin K ↪ Fin N)
    {horizon : ℝ≥0}
    {piece : TrajectoryLinearPiece
      (fun terminal i => trajectory terminal (embedding i)) horizon}
    (hmax : piece.IsMaximal) :
    (trajectoryLinearPieceMapEmbedding trajectory embedding piece).IsMaximal := by
  rw [TrajectoryLinearPiece.isMaximal_iff] at hmax ⊢
  intro larger hlarger
  let localLarger : TrajectoryLinearPiece
      (fun terminal i => trajectory terminal (embedding i)) horizon :=
    { particle := piece.particle
      times := larger.times
      nonempty := larger.nonempty
      ordConnected := larger.ordConnected
      closureMeetsHorizon := larger.closureMeetsHorizon
      freeFlight := by
        apply (particleFreeFlightOn_restrictEmbedding_iff trajectory embedding
          piece.particle larger.times).mpr
        have hparticle : embedding piece.particle = larger.particle := hlarger.1
        rw [hparticle]
        exact larger.freeFlight }
  exact hmax localLarger ⟨rfl, hlarger.2⟩

/-- Pull an ambient linear piece whose particle lies in the embedding range
back to its unique local particle, retaining its complete time set. -/
def trajectoryLinearPiecePullbackEmbedding
    {d N K : ℕ} (trajectory : RawTrajectory d N) (embedding : Fin K ↪ Fin N)
    {horizon : ℝ≥0} (piece : TrajectoryLinearPiece trajectory horizon)
    (hRange : piece.particle ∈ Set.range embedding) :
    TrajectoryLinearPiece
      (fun terminal i => trajectory terminal (embedding i)) horizon where
  particle := (Equiv.ofInjective embedding embedding.injective).symm
    ⟨piece.particle, hRange⟩
  times := piece.times
  nonempty := piece.nonempty
  ordConnected := piece.ordConnected
  closureMeetsHorizon := piece.closureMeetsHorizon
  freeFlight := by
    apply (particleFreeFlightOn_restrictEmbedding_iff trajectory embedding
      ((Equiv.ofInjective embedding embedding.injective).symm
        ⟨piece.particle, hRange⟩) piece.times).mpr
    have hparticle : embedding
        ((Equiv.ofInjective embedding embedding.injective).symm
          ⟨piece.particle, hRange⟩) = piece.particle :=
      congrArg Subtype.val
        ((Equiv.ofInjective embedding embedding.injective).apply_symm_apply
          ⟨piece.particle, hRange⟩)
    rw [hparticle]
    exact piece.freeFlight

/-- Pullback preserves maximality because every larger local piece pushes to
an ambient piece extending the original one. -/
theorem trajectoryLinearPiecePullbackEmbedding_isMaximal
    {d N K : ℕ} (trajectory : RawTrajectory d N) (embedding : Fin K ↪ Fin N)
    {horizon : ℝ≥0} {piece : TrajectoryLinearPiece trajectory horizon}
    (hRange : piece.particle ∈ Set.range embedding) (hmax : piece.IsMaximal) :
    (trajectoryLinearPiecePullbackEmbedding trajectory embedding piece hRange
      ).IsMaximal := by
  rw [TrajectoryLinearPiece.isMaximal_iff] at hmax ⊢
  intro larger hlarger
  let ambientLarger := trajectoryLinearPieceMapEmbedding trajectory embedding larger
  have hpreimage :
      (Equiv.ofInjective embedding embedding.injective).symm
          ⟨piece.particle, hRange⟩ = larger.particle :=
    hlarger.1
  have hrangeValue : embedding
      ((Equiv.ofInjective embedding embedding.injective).symm
        ⟨piece.particle, hRange⟩) = piece.particle :=
    congrArg Subtype.val
      ((Equiv.ofInjective embedding embedding.injective).apply_symm_apply
        ⟨piece.particle, hRange⟩)
  exact hmax ambientLarger
    ⟨hrangeValue.symm.trans (congrArg embedding hpreimage), hlarger.2⟩

/-- Maximal pieces of a restricted trajectory are exactly the ambient maximal
pieces whose particle lies in the embedding range. -/
def maximalTrajectoryLinearPieceEquivOfEmbedding
    {d N K : ℕ} (trajectory : RawTrajectory d N) (embedding : Fin K ↪ Fin N)
    (horizon : ℝ≥0) :
    MaximalTrajectoryLinearPiece
        (fun terminal i => trajectory terminal (embedding i)) horizon ≃
      {piece : MaximalTrajectoryLinearPiece trajectory horizon //
        piece.1.particle ∈ Set.range embedding} where
  toFun piece :=
    ⟨⟨trajectoryLinearPieceMapEmbedding trajectory embedding piece.1,
      trajectoryLinearPieceMapEmbedding_isMaximal trajectory embedding piece.2⟩,
      ⟨piece.1.particle, rfl⟩⟩
  invFun piece :=
    ⟨trajectoryLinearPiecePullbackEmbedding trajectory embedding piece.1.1
        piece.2,
      trajectoryLinearPiecePullbackEmbedding_isMaximal trajectory embedding
        piece.2 piece.1.2⟩
  left_inv piece := by
    apply Subtype.ext
    apply TrajectoryLinearPiece.ext
    · exact Equiv.ofInjective_symm_apply embedding.injective piece.1.particle
    · rfl
  right_inv piece := by
    apply Subtype.ext
    apply Subtype.ext
    apply TrajectoryLinearPiece.ext
    · exact congrArg Subtype.val
        ((Equiv.ofInjective embedding embedding.injective).apply_symm_apply
          ⟨piece.1.1.particle, piece.2⟩)
    · rfl

@[simp]
theorem maximalTrajectoryLinearPieceEquivOfEmbedding_times
    {d N K : ℕ} (trajectory : RawTrajectory d N) (embedding : Fin K ↪ Fin N)
    (horizon : ℝ≥0)
    (piece : MaximalTrajectoryLinearPiece
      (fun terminal i => trajectory terminal (embedding i)) horizon) :
    ((maximalTrajectoryLinearPieceEquivOfEmbedding trajectory embedding horizon
      piece).1.1.times) = piece.1.times :=
  rfl

@[simp]
theorem maximalTrajectoryLinearPieceEquivOfEmbedding_particle
    {d N K : ℕ} (trajectory : RawTrajectory d N) (embedding : Fin K ↪ Fin N)
    (horizon : ℝ≥0)
    (piece : MaximalTrajectoryLinearPiece
      (fun terminal i => trajectory terminal (embedding i)) horizon) :
    (maximalTrajectoryLinearPieceEquivOfEmbedding trajectory embedding horizon
      piece).1.1.particle = embedding piece.1.particle :=
  rfl

end

end Boltzmann.HardSphere
