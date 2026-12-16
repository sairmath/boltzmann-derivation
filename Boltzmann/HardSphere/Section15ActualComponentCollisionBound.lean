module

public import Boltzmann.HardSphere.Section15SubsystemCollisionBound
public import Boltzmann.HardSphere.PrescribedCollisionEventGraph
public import Boltzmann.Combinatorics.MultigraphIsoComponentSubgraphs

/-!
# Actual closed-history components and the original G bound

Source: Proposition 15.2 and the generating component in (5.96), printed
pages 59--60 and 179. Select actual collision occurrences by their literal
physical collision-graph component. This selection is closed under every
event involving a selected particle, hence is line-convex. Its exact edge
count and actual participating-particle bound give the printed G bound on
the SAME E trajectory, with only the independent subsystem BFK input.

No prescribed dynamics is identified with E-dynamics, no free continuation
is certified, and no condition is asserted for every point of Q's support.
The component may be chosen after inspecting the original finite history;
no almost-everywhere result is specialized to that choice.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule Boltzmann.Combinatorics Classical
open scoped NNReal
noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}

/-- Actual participation is membership in the SAME original unordered
physical endpoint pair, without selecting new labels. -/
theorem section15ActualTouches_iff_particlePair
    (event : CollisionOccurrenceOn epsilon gamma horizon) (particle : Fin N) :
    actualTouches event particle ↔ particle ∈ event.particlePair := by
  obtain ⟨first, second, normal, collision⟩ := event.collisionAt
  rw [event.particlePair_eq_of_collisionAtPair collision, Sym2.mem_iff]
  constructor
  · rintro ⟨other, otherNormal, otherCollision⟩
    rcases otherCollision.eq_or_swap collision with same | swapped
    · exact Or.inl same.1
    · exact Or.inr swapped.1
  · rintro (rfl | rfl)
    · exact ⟨second, normal, collision⟩
    · exact ⟨first, -normal, collision.swap⟩

variable [Fintype (CollisionOccurrenceOn epsilon gamma horizon)]

/-- The selected events are the literal closed occurrences belonging to
one actual physical collision component. -/
def section15ActualComponentEvents
    (component : (@closedCollisionEventGraph d N epsilon gamma horizon _).Component) :
    Finset (CollisionOccurrenceOn epsilon gamma horizon) :=
  Finset.univ.filter (closedCollisionEventGraph.EdgeInComponent component)

/-- Membership retains the genuine component-edge predicate. -/
theorem section15ActualComponentEvents_mem
    (component : (@closedCollisionEventGraph d N epsilon gamma horizon _).Component)
    (event : CollisionOccurrenceOn epsilon gamma horizon) :
    event ∈ section15ActualComponentEvents component ↔
      closedCollisionEventGraph.EdgeInComponent component event := by
  simp [section15ActualComponentEvents]

/-- Every original participant of a selected event belongs to the same
original particle component. -/
theorem section15ActualComponentEvents_particle
    (component : (@closedCollisionEventGraph d N epsilon gamma horizon _).Component)
    {event : CollisionOccurrenceOn epsilon gamma horizon} {particle : Fin N}
    (member : event ∈ section15ActualComponentEvents component)
    (touches : actualTouches event particle) :
    closedCollisionEventGraph.componentOf particle = component :=
  (section15ActualComponentEvents_mem component event).mp member particle
    ((section15ActualTouches_iff_particlePair event particle).mp touches)

/-- Any event involving a particle in this component is retained; in
particular no collision with an omitted component is silently ignored. -/
theorem section15ActualComponentEvents_of_particle
    (component : (@closedCollisionEventGraph d N epsilon gamma horizon _).Component)
    {event : CollisionOccurrenceOn epsilon gamma horizon} {particle : Fin N}
    (belongs : closedCollisionEventGraph.componentOf particle = component)
    (touches : actualTouches event particle) :
    event ∈ section15ActualComponentEvents component := by
  apply (section15ActualComponentEvents_mem component event).mpr
  intro other otherMember
  exact (closedCollisionEventGraph.componentOf_eq_of_mem_endpoints otherMember
    ((section15ActualTouches_iff_particlePair event particle).mp touches)).trans belongs

/-- Component-event selection satisfies the source's chronological line
convexity on the literal occurrence carrier. -/
theorem section15ActualComponentEvents_lineConvex
    (component : (@closedCollisionEventGraph d N epsilon gamma horizon _).Component) :
    LineConvex actualTouches (section15ActualComponentEvents component) := by
  intro first middle last particle firstMember _ firstTouches middleTouches _ _ _
  exact section15ActualComponentEvents_of_particle component
    (section15ActualComponentEvents_particle component firstMember firstTouches) middleTouches

/-- Selected occurrence multiplicity is exactly component edge
multiplicity, including repeated collisions of the same particle pair. -/
theorem section15ActualComponentEvents_card
    (component : (@closedCollisionEventGraph d N epsilon gamma horizon _).Component) :
    (section15ActualComponentEvents component).card =
      Fintype.card (closedCollisionEventGraph.ComponentEdge component) := by
  simp [section15ActualComponentEvents, FiniteUndirectedMultigraph.ComponentEdge,
    Fintype.card_subtype]

/-- Participating physical labels inject into the actual component vertex
carrier. Isolated spectators are not converted into collisions. -/
theorem section15ActualComponentEvents_particle_card_le
    (component : (@closedCollisionEventGraph d N epsilon gamma horizon _).Component) :
    (participatingParticles actualTouches (section15ActualComponentEvents component)).card ≤
      Fintype.card (closedCollisionEventGraph.ComponentVertex component) := by
  change _ ≤ Fintype.card {particle : Fin N //
    closedCollisionEventGraph.componentOf particle = component}
  rw [Fintype.card_subtype]
  apply Finset.card_le_card
  intro particle member
  obtain ⟨event, eventMember, touches⟩ := (Finset.mem_filter.mp member).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    section15ActualComponentEvents_particle component eventMember touches⟩

/-- The original G bound for one actual physical component, without a
molecular realization or a global prescription oracle as an input. -/
theorem section15ActualComponent_collision_bound
    {initial : Configuration d N} (certificate : ExtendedDynamicsCertificate epsilon initial)
    [Fintype (CollisionOccurrenceOn epsilon certificate.trajectory horizon)]
    (input : SubintervalSubsystemBFKInput) (dimension : 2 ≤ d)
    (component : (@closedCollisionEventGraph d N epsilon certificate.trajectory horizon _).Component) :
    (Fintype.card (closedCollisionEventGraph.ComponentEdge component) : ℝ) ≤
      moleculeCollisionBound (Fintype.card (closedCollisionEventGraph.ComponentVertex component)) := by
  have bound := actual_history_card_le_moleculeCollisionBound certificate input dimension
    (section15ActualComponentEvents component) (section15ActualComponentEvents_lineConvex component)
    (section15ActualComponentEvents_particle_card_le component)
  simpa only [section15ActualComponentEvents_card] using bound

end
end Boltzmann.HardSphere.Section15
