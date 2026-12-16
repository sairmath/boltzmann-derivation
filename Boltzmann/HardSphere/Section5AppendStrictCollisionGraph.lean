module

public import Boltzmann.Molecule.Cutting.ToyTrajectoryAppendOccurrences
public import Boltzmann.HardSphere.Section4ActualHistoryGate

/-!
# The strict collision graph of two independent actual trajectories

The existing time-preserving append occurrence equivalence gives a graph
isomorphism retaining both complete particle blocks and each original
strict event. No spatial separation or absence of cross contacts is used:
only the actual velocity-event disjointness needed by admissibility.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule Boltzmann.Combinatorics
open scoped NNReal
noncomputable section

private theorem restrict_admissible {d n : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d n}
    (admissible : AdmissibleTrajectory epsilon gamma) (times : Set ℝ≥0) :
    AdmissibleTrajectoryOn epsilon gamma times where
  piecewiseAffine particle := by
    obtain ⟨breaks, discrete, flight⟩ := admissible.piecewiseAffine particle
    exact ⟨breaks, discrete.mono Set.inter_subset_left,
      fun a b _ _ ordered separate => flight a b ordered separate⟩
  positionContinuous particle := (admissible.positionContinuous particle).continuousOn
  velocityLeftContinuous particle time _ :=
    (admissible.velocityLeftContinuous particle time).mono Set.inter_subset_right
  discontinuityTimesDiscrete := admissible.discontinuityTimesDiscrete.mono Set.inter_subset_left
  collisionLaw _ jump := admissible.collisionLaw jump

/-- Disjoint physical graph blocks keep all particle and edge identities. -/
def section5AppendPhysicalGraph {n m : ℕ} {E F : Type*} [Fintype E] [Fintype F]
    (first : FiniteUndirectedMultigraph (Fin n) E)
    (second : FiniteUndirectedMultigraph (Fin m) F) :
    FiniteUndirectedMultigraph (Fin (n + m)) (E ⊕ F) where
  endpoints := Sum.elim (fun edge => Sym2.map (Fin.castAdd m) (first.endpoints edge))
    (fun edge => Sym2.map (Fin.natAdd n) (second.endpoints edge))

/-- The exact strict-event graph of the native append is the disjoint
physical graph of the two exact strict-event carriers, including time zero. -/
def section5AppendStrictCollisionGraphIso
    {d n m : ℕ} {epsilon : ℝ} {first : RawTrajectory d n} {second : RawTrajectory d m}
    {query : ℝ≥0}
    (firstRegular : RegularTrajectoryOn epsilon first query)
    (secondRegular : RegularTrajectoryOn epsilon second query)
    (appendRegular : RegularTrajectoryOn epsilon (toyAppendTrajectory first second) query)
    (disjoint : Disjoint (velocityDiscontinuityTimes first ∩ Set.Icc 0 query)
      (velocityDiscontinuityTimes second ∩ Set.Icc 0 query)) :
    letI := firstRegular.strictPastCollisionOccurrenceFintype
    letI := secondRegular.strictPastCollisionOccurrenceFintype
    letI := appendRegular.strictPastCollisionOccurrenceFintype
    FiniteUndirectedMultigraphIso
      (section5AppendPhysicalGraph
        (@strictCollisionEventGraph d n epsilon first query firstRegular.strictPastCollisionOccurrenceFintype)
        (@strictCollisionEventGraph d m epsilon second query secondRegular.strictPastCollisionOccurrenceFintype))
      (@strictCollisionEventGraph d (n + m) epsilon (toyAppendTrajectory first second) query
        appendRegular.strictPastCollisionOccurrenceFintype) := by
  letI := firstRegular.strictPastCollisionOccurrenceFintype
  letI := secondRegular.strictPastCollisionOccurrenceFintype
  letI := appendRegular.strictPastCollisionOccurrenceFintype
  let closed := toyAppendTrajectory_collisionOccurrenceEquiv first second epsilon query
    (restrict_admissible firstRegular.admissible _) (restrict_admissible secondRegular.admissible _) disjoint
  let strict :
      ({event : CollisionOccurrenceOn epsilon first query // event.time < query} ⊕
        {event : CollisionOccurrenceOn epsilon second query // event.time < query}) ≃
      {event : CollisionOccurrenceOn epsilon (toyAppendTrajectory first second) query // event.time < query} :=
    (Equiv.subtypeSum (p := fun event => Sum.elim CollisionOccurrenceOn.time
      CollisionOccurrenceOn.time event < query)).symm.trans
      (Equiv.subtypeEquiv closed (by intro event; cases event <;> rfl))
  refine { vertexEquiv := Equiv.refl _
           edgeEquiv := strict
           endpoints_map := ?_ }
  intro edge
  cases edge with
  | inl event =>
      obtain ⟨i, j, normal, collision⟩ := event.1.collisionAt
      have other : ∀ particle, VelocityContinuousAt second particle event.1.time := by
        intro particle
        by_contra jump
        exact Set.disjoint_left.mp disjoint
          ⟨⟨i, collision.discontinuities.first⟩, event.1.time_mem_window⟩
          ⟨⟨particle, jump⟩, event.1.time_mem_window⟩
      have moved := toyAppendTrajectory_collision_castAdd first second collision other
      change (strict (Sum.inl event)).1.particlePair =
        Sym2.map (Equiv.refl _) (Sym2.map (Fin.castAdd m) event.1.particlePair)
      rw [(strict (Sum.inl event)).1.particlePair_eq_of_collisionAtPair moved,
        event.1.particlePair_eq_of_collisionAtPair collision]
      simp only [Sym2.map_mk, Equiv.refl_apply]
  | inr event =>
      obtain ⟨i, j, normal, collision⟩ := event.1.collisionAt
      have other : ∀ particle, VelocityContinuousAt first particle event.1.time := by
        intro particle
        by_contra jump
        exact Set.disjoint_left.mp disjoint
          ⟨⟨particle, jump⟩, event.1.time_mem_window⟩
          ⟨⟨i, collision.discontinuities.first⟩, event.1.time_mem_window⟩
      have moved := toyAppendTrajectory_collision_natAdd first second collision other
      change (strict (Sum.inr event)).1.particlePair =
        Sym2.map (Equiv.refl _) (Sym2.map (Fin.natAdd n) event.1.particlePair)
      rw [(strict (Sum.inr event)).1.particlePair_eq_of_collisionAtPair moved,
        event.1.particlePair_eq_of_collisionAtPair collision]
      simp only [Sym2.map_mk, Equiv.refl_apply]

end
end Boltzmann.HardSphere
