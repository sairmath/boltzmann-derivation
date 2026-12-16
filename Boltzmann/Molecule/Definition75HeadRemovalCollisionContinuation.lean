module

public import Boltzmann.Molecule.Definition75HeadRemovalTrajectoryContinuation
public import Boltzmann.HardSphere.ModifiedDynamics

/-!
# Actual collision germs after canonical smallest-atom removal

Locked source: arXiv:2408.07818v3, COMPLETE Definitions 3.7 and
3.15--3.17 including Footnote 6, printed pages 27 and 29--30, and
Definition 7.3, Remark 7.4 and Proposition 7.5, printed pages 64--67.
The source trajectory has its incoming value at an event, while the
outgoing collision law is a right limit. Equality at the query alone
therefore does not transfer a collision.

The existing canonical head-removal assembly equality holds throughout
the open set of times strictly after the head. Its relative neighborhood
germ transfers velocity continuity for EVERY particle and the joint right
limit of the displayed pair. Thus the existing precollision and complete
collision predicates agree for the exact physical pair transported by the
deletion's particle-count equality, without assuming any target regularity.

The only state hypothesis is strict parent-time order. The existing
removal input still contains source well-formedness, fullness and the
zero schedule index. No dimension, diameter, time-domain, injective-clock,
admissibility, or additional phase-alignment hypothesis is introduced.
The proof does not use O-serial phase descent at a C-head. Empty target
atom carriers and arbitrary real atom clocks are retained.

Both assemblies use the SAME absolute clock for the displayed state.
For inverse-clock associated trajectories one applies the result to the
inverse-clock state with the original layer origin subtracted; there is
no reset to the head time. The strict after-head inequality is essential.
This is not an oracle-acceptance theorem, a modified-dynamics certificate,
or a physical-indicator recursion. In particular, the raw mixed C/O gate
is not identified with its all-O-deleted physical prescription.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Definition75SmallestAtomRemovalInput

open Filter Boltzmann.HardSphere
open scoped NNReal

noncomputable section

/-- Neighborhood equality, not just equality at the query, preserves the
two actual pair predicates. Count equality is used only for literal labels. -/
private theorem pairEvents_iff_of_count_germ
    {d count targetCount : ℕ} (counts : count = targetCount)
    {gamma : RawTrajectory d count} {delta : RawTrajectory d targetCount}
    {query : ℝ≥0}
    (germ : ∀ᶠ time in nhds query, ∀ particle,
      gamma time particle = delta time (finCongr counts particle))
    (epsilon : ℝ) (pair : DistinctParticlePair count) :
    (ParticlePairPrecollisionalAt epsilon gamma query pair ↔
      ParticlePairPrecollisionalAt epsilon delta query
        (mapDistinctLabelPair (finCongr counts) pair)) ∧
    (ParticlePairCollisionAt epsilon gamma query pair ↔
      ParticlePairCollisionAt epsilon delta query
        (mapDistinctLabelPair (finCongr counts) pair)) := by
  cases counts
  have pairReader : mapDistinctLabelPair (finCongr (rfl : count = count)) pair = pair := by
    apply Subtype.ext
    change Sym2.map id pair.1 = pair.1
    exact congrFun Sym2.map_id pair.1
  rw [pairReader]
  have equalNear : gamma =ᶠ[nhds query] delta :=
    germ.mono fun _ equalAt => funext equalAt
  have equalAt : gamma query = delta query := equalNear.eq_of_nhds
  have discontinuous (particle : Fin count) :
      VelocityDiscontinuousAt gamma particle query ↔
        VelocityDiscontinuousAt delta particle query := by
    unfold VelocityDiscontinuousAt VelocityContinuousAt
    apply not_congr
    apply continuousAt_congr
    exact equalNear.mono fun _ equalConfig =>
      congrArg (fun config : Boltzmann.Configuration d count =>
        Boltzmann.velocity (config particle)) equalConfig
  have collision (first second : Fin count) (normal : Boltzmann.Velocity d) :
      CollisionAtPair epsilon gamma query first second normal ↔
        CollisionAtPair epsilon delta query first second normal := by
    have pairGerm : (fun time => (gamma time first, gamma time second))
        =ᶠ[nhdsWithin query (Set.Ioi query)]
          (fun time => (delta time first, delta time second)) :=
      (equalNear.filter_mono nhdsWithin_le_nhds).mono fun _ equalConfig =>
        congrArg (fun config : Boltzmann.Configuration d count =>
          (config first, config second)) equalConfig
    have outgoing (output : Boltzmann.PhasePoint d × Boltzmann.PhasePoint d) :
        HasOutgoingPhasePairAt gamma first second query output ↔
          HasOutgoingPhasePairAt delta first second query output :=
      tendsto_congr' pairGerm
    constructor
    · intro event
      refine ⟨?_, ?_, ?_⟩
      · simpa only [PrecollisionalAt, equalAt] using event.precollisional
      · refine ⟨event.discontinuities.distinct,
          (discontinuous first).mp event.discontinuities.first,
          (discontinuous second).mp event.discontinuities.second, ?_⟩
        intro particle
        exact (discontinuous particle).symm.trans (event.discontinuities.only particle)
      · simpa only [equalAt] using (outgoing _).mp event.outgoing
    · intro event
      refine ⟨?_, ?_, ?_⟩
      · simpa only [PrecollisionalAt, equalAt] using event.precollisional
      · refine ⟨event.discontinuities.distinct,
          (discontinuous first).mpr event.discontinuities.first,
          (discontinuous second).mpr event.discontinuities.second, ?_⟩
        intro particle
        exact (discontinuous particle).trans (event.discontinuities.only particle)
      · apply (outgoing _).mpr
        simpa only [equalAt] using event.outgoing
  constructor
  · simp only [ParticlePairPrecollisionalAt, PrecollisionalAt, equalAt]
  · constructor
    · rintro ⟨first, second, normal, reader, event⟩
      exact ⟨first, second, normal, reader, (collision first second normal).mp event⟩
    · rintro ⟨first, second, normal, reader, event⟩
      exact ⟨first, second, normal, reader, (collision first second normal).mpr event⟩

variable {source : MoleculeData} {d : ℕ}
  (input : Definition75SmallestAtomRemovalInput source)

private theorem retained_trajectory_germ_after_head
    (labels : NormalizedLineLabeling source.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (horder : ∀ parent child, source.incidence.Parent parent child →
      state.2 child < state.2 parent)
    (query : ℝ≥0) (hafter : state.2 input.currentAtom < (query : ℝ)) :
    ∀ᶠ time in nhds query, ∀ particle : Fin source.incidence.lineCount,
      input.wellFormed.linePathWellFormed.definition73AssembledTrajectory
          labels state.1 state.2 time particle =
        input.deletionTarget_wellFormed.linePathWellFormed.definition73AssembledTrajectory
          (input.deletion.definition73TransportNormalizedLineLabeling labels)
          (input.retainedAssociatedVariablesTransport state).1
          (input.retainedAssociatedVariablesTransport state).2
          time (finCongr input.deletion.lineCount_eq particle) := by
  have afterOpen : IsOpen {time : ℝ≥0 | state.2 input.currentAtom < (time : ℝ)} :=
    isOpen_lt continuous_const NNReal.continuous_coe
  filter_upwards [afterOpen.mem_nhds hafter] with time after
  intro particle
  exact (input.definition73AssembledTrajectory_retained_eq_after_head
    labels state horder time after particle).symm

/-- Actual precollision of an unordered physical pair is unchanged strictly
after the head, under the literal canonical particle-count relabeling. -/
theorem particlePairPrecollisionalAt_retained_iff_after_head
    (labels : NormalizedLineLabeling source.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (horder : ∀ parent child, source.incidence.Parent parent child →
      state.2 child < state.2 parent)
    (query : ℝ≥0) (hafter : state.2 input.currentAtom < (query : ℝ))
    (epsilon : ℝ) (pair : DistinctParticlePair source.incidence.lineCount) :
    ParticlePairPrecollisionalAt epsilon
        (input.wellFormed.linePathWellFormed.definition73AssembledTrajectory
          labels state.1 state.2) query pair ↔
      ParticlePairPrecollisionalAt epsilon
        (input.deletionTarget_wellFormed.linePathWellFormed.definition73AssembledTrajectory
          (input.deletion.definition73TransportNormalizedLineLabeling labels)
          (input.retainedAssociatedVariablesTransport state).1
          (input.retainedAssociatedVariablesTransport state).2) query
        (mapDistinctLabelPair (finCongr input.deletion.lineCount_eq) pair) :=
  (pairEvents_iff_of_count_germ input.deletion.lineCount_eq
    (input.retained_trajectory_germ_after_head labels state horder query hafter)
    epsilon pair).1

/-- Actual collision, including the exactly-two velocity discontinuities
and outgoing joint right limit, is unchanged strictly after the head. -/
theorem particlePairCollisionAt_retained_iff_after_head
    (labels : NormalizedLineLabeling source.incidence)
    (state : Definition73AllEdgeRealAssociatedVariables d source.incidence)
    (horder : ∀ parent child, source.incidence.Parent parent child →
      state.2 child < state.2 parent)
    (query : ℝ≥0) (hafter : state.2 input.currentAtom < (query : ℝ))
    (epsilon : ℝ) (pair : DistinctParticlePair source.incidence.lineCount) :
    ParticlePairCollisionAt epsilon
        (input.wellFormed.linePathWellFormed.definition73AssembledTrajectory
          labels state.1 state.2) query pair ↔
      ParticlePairCollisionAt epsilon
        (input.deletionTarget_wellFormed.linePathWellFormed.definition73AssembledTrajectory
          (input.deletion.definition73TransportNormalizedLineLabeling labels)
          (input.retainedAssociatedVariablesTransport state).1
          (input.retainedAssociatedVariablesTransport state).2) query
        (mapDistinctLabelPair (finCongr input.deletion.lineCount_eq) pair) :=
  (pairEvents_iff_of_count_germ input.deletion.lineCount_eq
    (input.retained_trajectory_germ_after_head labels state horder query hafter)
    epsilon pair).2

end

end Boltzmann.Molecule.Definition75SmallestAtomRemovalInput
