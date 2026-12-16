module

public import Boltzmann.HardSphere.AlexanderReductionLineParticles
public import Boltzmann.Molecule.TrajectoryPieceUniqueness

/-!
# Closing actual maximal pieces at regular phase values

At a point where the physical position AND velocity are continuous, a
maximal free-flight piece contains every point of its closure. Consequently
two same-particle pieces whose closures meet at a noncollision of a globally
admissible trajectory are equal. The actual global continuity hypothesis is
essential at the terminal boundary; local closed-window admissibility alone
does not control the right position germ.

This is a physical continuity lemma, not an assumed line-particle bijection.
It locates any possible change of represented line at an actual collision.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.Molecule

open Boltzmann.HardSphere
open Set Filter
open scoped NNReal Topology

private theorem ordConnected_insert_closure {s : Set ℝ≥0} (connected : s.OrdConnected)
    {t : ℝ≥0} (touches : t ∈ closure s) : (insert t s).OrdConnected := by
  constructor
  intro a ha b hb z hz
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · subst a
    subst b
    exact Or.inl (le_antisymm hz.2 hz.1)
  · subst a
    by_cases equal : z = t
    · exact Or.inl equal
    · have before : t < z := lt_of_le_of_ne hz.1 (Ne.symm equal)
      obtain ⟨u, huBefore, hu⟩ := mem_closure_iff.mp touches (Iio z) isOpen_Iio before
      exact Or.inr (connected.out hu hb ⟨huBefore.le, hz.2⟩)
  · subst b
    by_cases equal : z = t
    · exact Or.inl equal
    · have after : z < t := lt_of_le_of_ne hz.2 equal
      obtain ⟨u, huAfter, hu⟩ := mem_closure_iff.mp touches (Ioi z) isOpen_Ioi after
      exact Or.inr (connected.out ha hu ⟨hz.1, huAfter.le⟩)
  · exact Or.inr (connected.out ha hb hz)

/-- A maximal piece includes a closure point when its particle's full phase
is continuous there. Both position and velocity continuity are explicit. -/
theorem maximalTrajectoryLinearPiece_mem_of_mem_closure_of_phaseContinuousAt
    {d N : ℕ} {γ : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : MaximalTrajectoryLinearPiece γ horizon) {t : ℝ≥0}
    (touches : t ∈ closure piece.1.times)
    (positionContinuous : PositionContinuousAt γ piece.1.particle t)
    (velocityContinuous : VelocityContinuousAt γ piece.1.particle t) :
    t ∈ piece.1.times := by
  obtain ⟨x, v, position, velocity⟩ := piece.1.freeFlight
  haveI : (𝓝[piece.1.times] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp touches
  have hp : ContinuousAt (trajectoryPosition γ piece.1.particle) t := positionContinuous
  have hv : ContinuousAt (trajectoryVelocity γ piece.1.particle) t := velocityContinuous
  have affineContinuous : Continuous (fun s : ℝ≥0 => x + (s : ℝ) • v) := by fun_prop
  have positionAt : trajectoryPosition γ piece.1.particle t = x + (t : ℝ) • v :=
    tendsto_nhds_unique_of_eventuallyEq hp.continuousWithinAt
      affineContinuous.continuousAt.continuousWithinAt
      (position.eventuallyEq_of_mem self_mem_nhdsWithin)
  have velocityAt : trajectoryVelocity γ piece.1.particle t = v :=
    tendsto_nhds_unique_of_eventuallyEq hv.continuousWithinAt
      continuous_const.continuousAt.continuousWithinAt
      (velocity.eventuallyEq_of_mem self_mem_nhdsWithin)
  let extended : TrajectoryLinearPiece γ horizon :=
    { particle := piece.1.particle
      times := insert t piece.1.times
      nonempty := ⟨t, mem_insert _ _⟩
      ordConnected := ordConnected_insert_closure piece.1.ordConnected touches
      closureMeetsHorizon := piece.1.closureMeetsHorizon.mono
        (inter_subset_inter_left _ (closure_mono (subset_insert _ _)))
      freeFlight := ⟨x, v, by
        intro s hs
        rcases hs with rfl | hs
        · exact positionAt
        · exact position hs, by
        intro s hs
        rcases hs with rfl | hs
        · exact velocityAt
        · exact velocity hs⟩ }
  exact ((piece.1.isMaximal_iff.mp piece.2) extended ⟨rfl, subset_insert _ _⟩)
    (mem_insert _ _)

/-- An incoming piece includes its event value by position continuity and
the paper's LEFT-continuous velocity convention. At time zero the bottom
approach definition already requires literal membership. -/
theorem maximalTrajectoryLinearPiece_mem_of_approaches_bottom
    {d N : ℕ} {γ : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : MaximalTrajectoryLinearPiece γ horizon) {t : ℝ≥0}
    (approaches : piece.1.ApproachesTimeFromSide .bottom t)
    (positionContinuous : PositionContinuousAt γ piece.1.particle t)
    (velocityLeftContinuous : VelocityLeftContinuousAt γ piece.1.particle t) :
    t ∈ piece.1.times := by
  rcases approaches with touches | ⟨_, member⟩
  · obtain ⟨x, v, position, velocity⟩ := piece.1.freeFlight
    haveI : (𝓝[piece.1.times ∩ Iio t] t).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp touches
    have hp : ContinuousWithinAt (trajectoryPosition γ piece.1.particle)
        (piece.1.times ∩ Iio t) t := positionContinuous.continuousWithinAt
    have hv : ContinuousWithinAt (trajectoryVelocity γ piece.1.particle)
        (piece.1.times ∩ Iio t) t :=
      velocityLeftContinuous.mono (fun s hs => show s ≤ t from le_of_lt hs.2)
    have affineContinuous : Continuous (fun s : ℝ≥0 => x + (s : ℝ) • v) := by fun_prop
    have positionAt : trajectoryPosition γ piece.1.particle t = x + (t : ℝ) • v :=
      tendsto_nhds_unique_of_eventuallyEq hp
        affineContinuous.continuousAt.continuousWithinAt
        ((position.mono inter_subset_left).eventuallyEq_of_mem self_mem_nhdsWithin)
    have velocityAt : trajectoryVelocity γ piece.1.particle t = v :=
      tendsto_nhds_unique_of_eventuallyEq hv
        continuous_const.continuousAt.continuousWithinAt
        ((velocity.mono inter_subset_left).eventuallyEq_of_mem self_mem_nhdsWithin)
    let extended : TrajectoryLinearPiece γ horizon :=
      { particle := piece.1.particle
        times := insert t piece.1.times
        nonempty := ⟨t, mem_insert _ _⟩
        ordConnected := ordConnected_insert_closure piece.1.ordConnected
          (closure_mono inter_subset_left touches)
        closureMeetsHorizon := piece.1.closureMeetsHorizon.mono
          (inter_subset_inter_left _ (closure_mono (subset_insert _ _)))
        freeFlight := ⟨x, v, by
          intro s hs
          rcases hs with rfl | hs
          · exact positionAt
          · exact position hs, by
          intro s hs
          rcases hs with rfl | hs
          · exact velocityAt
          · exact velocity hs⟩ }
    exact ((piece.1.isMaximal_iff.mp piece.2) extended ⟨rfl, subset_insert _ _⟩)
      (mem_insert _ _)
  · exact member

/-- Every closure contact is literal membership or an approach from one of
the two temporal sides. No positive-duration premise discards singleton
pieces, and a terminal outgoing germ remains a top-side approach. -/
theorem TrajectoryLinearPiece.mem_or_approaches_of_mem_closure
    {d N : ℕ} {γ : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece γ horizon) {t : ℝ≥0}
    (touches : t ∈ closure piece.times) :
    t ∈ piece.times ∨ piece.ApproachesTimeFromSide .bottom t ∨
      piece.ApproachesTimeFromSide .top t := by
  by_cases member : t ∈ piece.times
  · exact Or.inl member
  · have cover : piece.times ⊆ (piece.times ∩ Iio t) ∪ (piece.times ∩ Ioi t) := by
      intro s hs
      rcases lt_trichotomy s t with before | equal | after
      · exact Or.inl ⟨hs, before⟩
      · exact False.elim (member (equal ▸ hs))
      · exact Or.inr ⟨hs, after⟩
    have contacted := closure_mono cover touches
    rw [closure_union] at contacted
    rcases contacted with before | after
    · exact Or.inr (Or.inl (Or.inl before))
    · exact Or.inr (Or.inr after)

/-- At a continuous phase, closure contact identifies same-particle maximal
pieces through actual membership, not through equality of their sizes. -/
theorem maximalTrajectoryLinearPiece_eq_of_closure_of_phaseContinuousAt
    {d N : ℕ} {γ : RawTrajectory d N} {horizon : ℝ≥0}
    (first second : MaximalTrajectoryLinearPiece γ horizon)
    (sameParticle : first.1.particle = second.1.particle) {t : ℝ≥0}
    (firstTouches : t ∈ closure first.1.times) (secondTouches : t ∈ closure second.1.times)
    (positionContinuous : PositionContinuousAt γ first.1.particle t)
    (velocityContinuous : VelocityContinuousAt γ first.1.particle t) :
    first = second := by
  have firstMember := maximalTrajectoryLinearPiece_mem_of_mem_closure_of_phaseContinuousAt
    first firstTouches positionContinuous velocityContinuous
  have secondMember := maximalTrajectoryLinearPiece_mem_of_mem_closure_of_phaseContinuousAt
    second secondTouches (by rwa [← sameParticle]) (by rwa [← sameParticle])
  exact maximalTrajectoryLinearPiece_eq_of_mem first second sameParticle firstMember secondMember

/-- Global physical admissibility discharges both continuity requirements at
every noncollision, including a terminal time approached from the right. -/
theorem maximalTrajectoryLinearPiece_eq_of_closure_of_not_collision
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {horizon : ℝ≥0}
    (admissible : AdmissibleTrajectory ε γ)
    (first second : MaximalTrajectoryLinearPiece γ horizon)
    (sameParticle : first.1.particle = second.1.particle) {t : ℝ≥0}
    (firstTouches : t ∈ closure first.1.times) (secondTouches : t ∈ closure second.1.times)
    (noCollision : ¬ CollisionAt ε γ t) : first = second := by
  have velocity : VelocityContinuousAt γ first.1.particle t := by
    by_contra discontinuous
    exact noCollision (admissible.collisionLaw ⟨first.1.particle, discontinuous⟩)
  exact maximalTrajectoryLinearPiece_eq_of_closure_of_phaseContinuousAt first second sameParticle
    firstTouches secondTouches (admissible.positionContinuous _).continuousAt velocity

/-- A same-particle change of source line at a common closure time can only
occur at an actual collision of the globally admissible physical trajectory. -/
theorem TopologicalReduction.collisionAt_of_distinctLine_closure
    {d N : ℕ} {data : MoleculeData} {ε : ℝ} {γ : RawTrajectory d N} {τ : ℝ≥0}
    (reduction : TopologicalReduction data ε γ τ) (admissible : AdmissibleTrajectory ε γ)
    {first second : data.incidence.Edge}
    (different : data.incidence.lineOfEdge first ≠ data.incidence.lineOfEdge second)
    (sameParticle : reduction.lineParticle (data.incidence.lineOfEdge first) =
      reduction.lineParticle (data.incidence.lineOfEdge second)) {t : ℝ≥0}
    (firstTouches : t ∈ closure
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf first)).1.times)
    (secondTouches : t ∈ closure
      (reduction.segmentPieceEquiv (data.incidence.maximalOvSegmentOf second)).1.times) :
    CollisionAt ε γ t := by
  by_contra noCollision
  rw [reduction.lineParticle_lineOfEdge, reduction.lineParticle_lineOfEdge] at sameParticle
  have piecesEqual := maximalTrajectoryLinearPiece_eq_of_closure_of_not_collision admissible
    _ _ sameParticle firstTouches secondTouches noCollision
  have segmentsEqual := reduction.segmentPieceEquiv.injective piecesEqual
  have secondMember : second ∈ data.incidence.maximalOvSegmentEdges first := by
    change second ∈ (data.incidence.maximalOvSegmentOf first).1
    rw [segmentsEqual]
    exact data.incidence.mem_maximalOvSegmentOf second
  exact different (data.incidence.lineOfEdge_eq_of_sameMaximalOvSegment
    ((data.incidence.mem_maximalOvSegmentEdges first second).mp secondMember))

end Boltzmann.Molecule
