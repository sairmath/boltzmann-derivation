import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Transport of maximal linear pieces along a trajectory conjugation

Two raw trajectories conjugate under a particle-index equivalence have
the same free-flight structure: position and velocity paths correspond
particle by particle, free flight transfers, and the maximal linear
pieces correspond bijectively with unchanged time carriers.  This is the
piece-level transport feeding the isomorphism transport of topological
reductions.

Everything here is proved; no boundary is consumed.
-/

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Pointwise conjugation of two raw trajectories under a particle-index
equivalence. -/
def TrajectoryConjugate {d n n' : ℕ} (gamma : RawTrajectory d n)
    (gamma' : RawTrajectory d n') (e : Fin n ≃ Fin n') : Prop :=
  ∀ (t : ℝ≥0) (index : Fin n), gamma t index = gamma' t (e index)

namespace TrajectoryConjugate

variable {d n n' : ℕ} {gamma : RawTrajectory d n}
  {gamma' : RawTrajectory d n'} {e : Fin n ≃ Fin n'}

/-- The inverse conjugation. -/
theorem symm (h : TrajectoryConjugate gamma gamma' e) :
    TrajectoryConjugate gamma' gamma e.symm :=
  fun t index =>
    ((h t (e.symm index)).trans
      (congrArg (gamma' t) (e.apply_symm_apply index))).symm

/-- Position paths correspond particle by particle. -/
theorem position_eq (h : TrajectoryConjugate gamma gamma' e) (i : Fin n) :
    trajectoryPosition gamma i = trajectoryPosition gamma' (e i) :=
  funext fun t => congrArg Boltzmann.position (h t i)

/-- Velocity paths correspond particle by particle. -/
theorem velocity_eq (h : TrajectoryConjugate gamma gamma' e) (i : Fin n) :
    trajectoryVelocity gamma i = trajectoryVelocity gamma' (e i) :=
  funext fun t => congrArg Boltzmann.velocity (h t i)

/-- Free flight transfers along the conjugation. -/
theorem freeFlight_iff (h : TrajectoryConjugate gamma gamma' e) (i : Fin n)
    (s : Set ℝ≥0) :
    ParticleFreeFlightOn gamma i s ↔
      ParticleFreeFlightOn gamma' (e i) s := by
  unfold ParticleFreeFlightOn
  rw [h.position_eq i, h.velocity_eq i]

/-- Transport one linear piece along the conjugation: same time carrier,
conjugated particle. -/
def pieceMap {horizon : ℝ≥0} (h : TrajectoryConjugate gamma gamma' e)
    (piece : TrajectoryLinearPiece gamma horizon) :
    TrajectoryLinearPiece gamma' horizon where
  particle := e piece.particle
  times := piece.times
  nonempty := piece.nonempty
  ordConnected := piece.ordConnected
  closureMeetsHorizon := piece.closureMeetsHorizon
  freeFlight := (h.freeFlight_iff piece.particle piece.times).mp
    piece.freeFlight

/-- Transport preserves maximality: any extension of the transported
piece pulls back along the inverse conjugation. -/
theorem pieceMap_isMaximal {horizon : ℝ≥0}
    (h : TrajectoryConjugate gamma gamma' e)
    {piece : TrajectoryLinearPiece gamma horizon}
    (hmax : piece.IsMaximal) : (h.pieceMap piece).IsMaximal := by
  rw [TrajectoryLinearPiece.isMaximal_iff] at hmax ⊢
  intro larger hlarger
  obtain ⟨hparticle, htimes⟩ := hlarger
  exact hmax (h.symm.pieceMap larger)
    ⟨(e.eq_symm_apply).mpr hparticle, htimes⟩

/-- The maximal pieces of conjugate trajectories correspond bijectively
with unchanged time carriers. -/
def maximalPieceEquiv {horizon : ℝ≥0}
    (h : TrajectoryConjugate gamma gamma' e) :
    MaximalTrajectoryLinearPiece gamma horizon ≃
      MaximalTrajectoryLinearPiece gamma' horizon where
  toFun piece := ⟨h.pieceMap piece.1, h.pieceMap_isMaximal piece.2⟩
  invFun piece := ⟨h.symm.pieceMap piece.1, h.symm.pieceMap_isMaximal piece.2⟩
  left_inv _ := Subtype.ext
    (TrajectoryLinearPiece.ext (e.symm_apply_apply _) rfl)
  right_inv _ := Subtype.ext
    (TrajectoryLinearPiece.ext (e.apply_symm_apply _) rfl)

@[simp]
theorem maximalPieceEquiv_times {horizon : ℝ≥0}
    (h : TrajectoryConjugate gamma gamma' e)
    (piece : MaximalTrajectoryLinearPiece gamma horizon) :
    (h.maximalPieceEquiv piece).1.times = piece.1.times :=
  rfl

@[simp]
theorem maximalPieceEquiv_particle {horizon : ℝ≥0}
    (h : TrajectoryConjugate gamma gamma' e)
    (piece : MaximalTrajectoryLinearPiece gamma horizon) :
    (h.maximalPieceEquiv piece).1.particle = e piece.1.particle :=
  rfl

end TrajectoryConjugate

end

end Boltzmann.Molecule
