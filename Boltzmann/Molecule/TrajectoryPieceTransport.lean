module

public import Boltzmann.HardSphere.ModifiedDynamics
public import Boltzmann.Molecule.TrajectoryPieceUniqueness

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

@[expose] public section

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

/-! ## Collision structure along the conjugation -/

/-- Velocity discontinuity transfers along the conjugation. -/
theorem velocityDiscontinuousAt_iff
    (h : TrajectoryConjugate gamma gamma' e) (i : Fin n) (t : ℝ≥0) :
    VelocityDiscontinuousAt gamma i t ↔
      VelocityDiscontinuousAt gamma' (e i) t := by
  unfold VelocityDiscontinuousAt VelocityContinuousAt
  rw [h.velocity_eq i]

/-- The exactly-discontinuous-pair clause maps along the conjugation. -/
theorem ExactlyDiscontinuousPairAt.map
    (h : TrajectoryConjugate gamma gamma' e) {t : ℝ≥0} {i j : Fin n}
    (hpair : ExactlyDiscontinuousPairAt gamma t i j) :
    ExactlyDiscontinuousPairAt gamma' t (e i) (e j) := by
  refine ⟨e.injective.ne hpair.distinct,
    (h.velocityDiscontinuousAt_iff i t).mp hpair.first,
    (h.velocityDiscontinuousAt_iff j t).mp hpair.second, ?_⟩
  intro k
  constructor
  · intro hdk
    have hk : VelocityDiscontinuousAt gamma (e.symm k) t :=
      (h.velocityDiscontinuousAt_iff (e.symm k) t).mpr
        (by rwa [e.apply_symm_apply])
    rcases (hpair.only (e.symm k)).mp hk with heq | heq
    · exact Or.inl (by rw [← e.apply_symm_apply k, heq])
    · exact Or.inr (by rw [← e.apply_symm_apply k, heq])
  · rintro (rfl | rfl)
    · exact (h.velocityDiscontinuousAt_iff i t).mp hpair.first
    · exact (h.velocityDiscontinuousAt_iff j t).mp hpair.second

/-- The exactly-discontinuous-pair clause transfers along the
conjugation. -/
theorem exactlyDiscontinuousPairAt_iff
    (h : TrajectoryConjugate gamma gamma' e) (t : ℝ≥0) (i j : Fin n) :
    ExactlyDiscontinuousPairAt gamma t i j ↔
      ExactlyDiscontinuousPairAt gamma' t (e i) (e j) := by
  refine ⟨ExactlyDiscontinuousPairAt.map h, fun hpair => ?_⟩
  have htransported := ExactlyDiscontinuousPairAt.map h.symm hpair
  rwa [e.symm_apply_apply, e.symm_apply_apply] at htransported

/-- The pre-collisional clause transfers along the conjugation. -/
theorem precollisionalAt_iff
    (h : TrajectoryConjugate gamma gamma' e) (epsilon : ℝ) (t : ℝ≥0)
    (i j : Fin n) (omega : Boltzmann.Velocity d) :
    PrecollisionalAt epsilon gamma t i j omega ↔
      PrecollisionalAt epsilon gamma' t (e i) (e j) omega := by
  unfold PrecollisionalAt
  rw [h t i, h t j]
  exact and_congr (e.injective.ne_iff).symm Iff.rfl

/-- The outgoing joint right limit transfers along the conjugation. -/
theorem hasOutgoingPhasePairAt_iff
    (h : TrajectoryConjugate gamma gamma' e) (i j : Fin n) (t : ℝ≥0)
    (zPlus : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) :
    HasOutgoingPhasePairAt gamma i j t zPlus ↔
      HasOutgoingPhasePairAt gamma' (e i) (e j) t zPlus := by
  unfold HasOutgoingPhasePairAt
  rw [show (fun s => (gamma s i, gamma s j)) =
      (fun s => (gamma' s (e i), gamma' s (e j))) from
    funext fun s => by rw [h s i, h s j]]

/-- The ordered collision clause transfers along the conjugation. -/
theorem collisionAtPair_iff
    (h : TrajectoryConjugate gamma gamma' e) (epsilon : ℝ) (t : ℝ≥0)
    (i j : Fin n) (omega : Boltzmann.Velocity d) :
    CollisionAtPair epsilon gamma t i j omega ↔
      CollisionAtPair epsilon gamma' t (e i) (e j) omega := by
  constructor
  · rintro ⟨hpre, hdisc, hout⟩
    refine ⟨(h.precollisionalAt_iff epsilon t i j omega).mp hpre,
      ExactlyDiscontinuousPairAt.map h hdisc, ?_⟩
    rw [← h t i, ← h t j]
    exact (h.hasOutgoingPhasePairAt_iff i j t _).mp hout
  · rintro ⟨hpre, hdisc, hout⟩
    refine ⟨(h.precollisionalAt_iff epsilon t i j omega).mpr hpre,
      (h.exactlyDiscontinuousPairAt_iff t i j).mpr hdisc, ?_⟩
    rw [h t i, h t j]
    exact (h.hasOutgoingPhasePairAt_iff i j t _).mpr hout

/-- The collision-time predicate transfers along the conjugation. -/
theorem collisionAt_iff
    (h : TrajectoryConjugate gamma gamma' e) (epsilon : ℝ) (t : ℝ≥0) :
    CollisionAt epsilon gamma t ↔ CollisionAt epsilon gamma' t := by
  constructor
  · rintro ⟨i, j, omega, hpair⟩
    exact ⟨e i, e j, omega,
      (h.collisionAtPair_iff epsilon t i j omega).mp hpair⟩
  · rintro ⟨i, j, omega, hpair⟩
    refine ⟨e.symm i, e.symm j, omega, ?_⟩
    rw [h.collisionAtPair_iff epsilon t (e.symm i) (e.symm j) omega,
      e.apply_symm_apply, e.apply_symm_apply]
    exact hpair

end TrajectoryConjugate

/-- Congruence of unordered pairs along an equivalence. -/
def sym2CongrEquiv {α β : Type*} (e : α ≃ β) : Sym2 α ≃ Sym2 β where
  toFun := Sym2.map e
  invFun := Sym2.map e.symm
  left_inv pair := by
    refine Sym2.ind (fun a b => ?_) pair
    simp
  right_inv pair := by
    refine Sym2.ind (fun a b => ?_) pair
    simp

namespace TrajectoryConjugate

variable {d n n' : ℕ} {gamma : RawTrajectory d n}
  {gamma' : RawTrajectory d n'} {e : Fin n ≃ Fin n'}

/-- The ordered overlap clause transfers along the conjugation. -/
theorem overlapAtPair_iff
    (h : TrajectoryConjugate gamma gamma' e) (epsilon : ℝ) (t : ℝ≥0)
    (i j : Fin n) (omega : Boltzmann.Velocity d) :
    OverlapAtPair epsilon gamma t i j omega ↔
      OverlapAtPair epsilon gamma' t (e i) (e j) omega := by
  constructor
  · rintro ⟨hpre, hfirst, hsecond⟩
    refine ⟨(h.precollisionalAt_iff epsilon t i j omega).mp hpre, ?_, ?_⟩
    · unfold VelocityContinuousAt
      rw [← h.velocity_eq i]
      exact hfirst
    · unfold VelocityContinuousAt
      rw [← h.velocity_eq j]
      exact hsecond
  · rintro ⟨hpre, hfirst, hsecond⟩
    refine ⟨(h.precollisionalAt_iff epsilon t i j omega).mpr hpre, ?_, ?_⟩
    · unfold VelocityContinuousAt
      rw [h.velocity_eq i]
      exact hfirst
    · unfold VelocityContinuousAt
      rw [h.velocity_eq j]
      exact hsecond

/-- The unordered overlap clause transfers along the conjugation. -/
theorem overlapAtUnorderedPair_iff
    (h : TrajectoryConjugate gamma gamma' e) (epsilon : ℝ) (t : ℝ≥0)
    (pair : Sym2 (Fin n)) :
    OverlapAtUnorderedPair epsilon gamma t pair ↔
      OverlapAtUnorderedPair epsilon gamma' t (Sym2.map e pair) := by
  constructor
  · rintro ⟨i, j, omega, rfl, hover⟩
    exact ⟨e i, e j, omega, by rw [Sym2.map_mk],
      (h.overlapAtPair_iff epsilon t i j omega).mp hover⟩
  · rintro ⟨i, j, omega, hpair, hover⟩
    refine ⟨e.symm i, e.symm j, omega, ?_, ?_⟩
    · have hpull := congrArg (Sym2.map e.symm) hpair
      rw [Sym2.map_map, Sym2.map_mk] at hpull
      rw [← hpull]
      refine (Sym2.ind (fun a b => ?_) pair)
      rw [Sym2.map_mk]
      simp
    · have hback := (h.overlapAtPair_iff epsilon t
        (e.symm i) (e.symm j) omega).mpr
      rw [e.apply_symm_apply, e.apply_symm_apply] at hback
      exact hback hover

/-- Collision occurrences correspond along the conjugation: the collision
times agree. -/
def collisionOccurrenceEquiv {horizon : ℝ≥0}
    (h : TrajectoryConjugate gamma gamma' e) (epsilon : ℝ) :
    CollisionOccurrenceOn epsilon gamma horizon ≃
      CollisionOccurrenceOn epsilon gamma' horizon :=
  Equiv.subtypeEquivRight fun t =>
    and_congr Iff.rfl (h.collisionAt_iff epsilon t)

/-- Overlap occurrences correspond along the conjugation: times agree and
the unordered pair is carried by the index equivalence. -/
def overlapOccurrenceEquiv {horizon : ℝ≥0}
    (h : TrajectoryConjugate gamma gamma' e) (epsilon : ℝ) :
    OverlapOccurrenceOn epsilon gamma horizon ≃
      OverlapOccurrenceOn epsilon gamma' horizon :=
  Equiv.subtypeEquiv
    (Equiv.prodCongr (Equiv.refl ℝ≥0) (sym2CongrEquiv e))
    (fun event =>
      and_congr Iff.rfl
        (h.overlapAtUnorderedPair_iff epsilon event.1 event.2))

end TrajectoryConjugate

/-- Non-diagonal unordered pairs correspond along an equivalence. -/
def distinctLabelPairCongr {α β : Type*} (e : α ≃ β) :
    DistinctLabelPair α ≃ DistinctLabelPair β :=
  Equiv.subtypeEquiv (sym2CongrEquiv e) (fun _ =>
    not_congr (Sym2.isDiag_map e.injective).symm)

/-- The pair carried by `distinctLabelPairCongr` is the mapped pair. -/
@[simp] theorem distinctLabelPairCongr_coe {α β : Type*} (e : α ≃ β)
    (pair : DistinctLabelPair α) :
    (distinctLabelPairCongr e pair).1 = Sym2.map e pair.1 := rfl

namespace TrajectoryConjugate

variable {d n n' : ℕ} {gamma : RawTrajectory d n}
  {gamma' : RawTrajectory d n'} {e : Fin n ≃ Fin n'}

/-- The unordered-pair pre-collision clause transfers along the
conjugation. -/
theorem particlePairPrecollisionalAt_iff
    (h : TrajectoryConjugate gamma gamma' e) (epsilon : ℝ) (t : ℝ≥0)
    (pair : DistinctParticlePair n) :
    ParticlePairPrecollisionalAt epsilon gamma t pair ↔
      ParticlePairPrecollisionalAt epsilon gamma' t
        (distinctLabelPairCongr e pair) := by
  constructor
  · rintro ⟨i, j, omega, hpair, hpre⟩
    refine ⟨e i, e j, omega, ?_,
      (h.precollisionalAt_iff epsilon t i j omega).mp hpre⟩
    show Sym2.map e pair.1 = _
    rw [hpair, Sym2.map_mk]
  · rintro ⟨i, j, omega, hpair, hpre⟩
    refine ⟨e.symm i, e.symm j, omega, ?_, ?_⟩
    · have hpull := congrArg (Sym2.map ⇑e.symm) hpair
      rw [distinctLabelPairCongr_coe, Sym2.map_map, Equiv.symm_comp_self,
        Sym2.map_id, id_eq, Sym2.map_mk] at hpull
      exact hpull
    · have hback := (h.precollisionalAt_iff epsilon t
        (e.symm i) (e.symm j) omega).mpr
      rw [e.apply_symm_apply, e.apply_symm_apply] at hback
      exact hback hpre

end TrajectoryConjugate

end

end Boltzmann.Molecule
