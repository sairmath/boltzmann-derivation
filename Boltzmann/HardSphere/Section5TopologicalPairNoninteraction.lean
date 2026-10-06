module

public import Boltzmann.HardSphere.Section5ActualPairUnionHistory
public import Boltzmann.HardSphere.Section5TopologicalCrossContactEdges

/-!
# The actual equivalence (5.9) and finite product (5.5)

At the first actual cross-component collision the original union and
composition have the same incoming history. The original contact lies on
both genuine maximal pieces, and the same causal gate is true. Existing
AE contact-time uniqueness excludes the alternative disabled contact.
Conversely, no actual cross collision makes every original edge contact
disabled. No total realization or equivalence premise is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

private theorem precollision_of_configuration_eq
    {d K : ℕ} {epsilon : ℝ} {first second : RawTrajectory d K} {time : ℝ≥0}
    (same : first time = second time) {pair : DistinctParticlePair K}
    (contact : ParticlePairPrecollisionalAt epsilon first time pair) :
    ParticlePairPrecollisionalAt epsilon second time pair := by
  obtain ⟨left, right, normal, pairEq, different, contact⟩ := contact
  exact ⟨left, right, normal, pairEq, different, by simpa only [same] using contact⟩

private theorem composed_gate_eq_certificate
    {d K : ℕ} {epsilon : ℝ} {Lambda Gamma : ℕ} {initial : Configuration d K}
    (certificate : ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) initial)
    {composed : RawTrajectory d K} {time : ℝ≥0}
    (same : TrajectoryPrefixEquivalent time certificate.trajectory composed)
    (pair : DistinctParticlePair K) :
    rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma composed time pair =
      section4CausalHistoryGoverning .particleLineCount Lambda Gamma time
        (certificate.history time) pair :=
  rawCausalGoverningValue_eq_governing Lambda Gamma composed time pair
    (certificate.history time) same.symm

private theorem first_cross_collision
    {d N ell : ℕ} {hd : 2 ≤ d} {epsilon : ℝ} {positive : 0 < epsilon}
    {Lambda Gamma : ℕ} {tau : ℝ≥0} (molecules : Definition53DisjointMoleculePair N ell)
    (initial : Definition51FullConfiguration d N)
    (regular : RegularTrajectoryOn epsilon
      (unionPartialTrajectory hd positive Lambda Gamma molecules initial) tau)
    (crossing : ¬ NoCrossCollision hd positive Lambda Gamma tau molecules initial) :
    ∃ time : ℝ≥0, time ∈ Set.Icc 0 tau ∧
      (∀ earlier < time, NoCrossCollision hd positive Lambda Gamma earlier molecules initial) ∧
      ∃ (first : Definition51SubsetLabel molecules.first.particleSet)
        (second : Definition51SubsetLabel molecules.second.particleSet),
        ParticlePairCollisionAt epsilon
          (unionPartialTrajectory hd positive Lambda Gamma molecules initial) time
          (distinctParticlePair
            (molecules.unionLabelEquivFin (molecules.firstLabelInUnion first))
            (molecules.unionLabelEquivFin (molecules.secondLabelInUnion second)) (by
              apply molecules.unionLabelEquivFin.injective.ne
              exact molecules.firstLabelInUnion_ne_secondLabelInUnion _ _)) := by
  let crosses := fun time : ℝ≥0 =>
    ∃ (first : Definition51SubsetLabel molecules.first.particleSet)
      (second : Definition51SubsetLabel molecules.second.particleSet),
      ParticlePairCollisionAt epsilon
        (unionPartialTrajectory hd positive Lambda Gamma molecules initial) time
        (distinctParticlePair
          (molecules.unionLabelEquivFin (molecules.firstLabelInUnion first))
          (molecules.unionLabelEquivFin (molecules.secondLabelInUnion second)) (by
            apply molecules.unionLabelEquivFin.injective.ne
            exact molecules.firstLabelInUnion_ne_secondLabelInUnion _ _))
  let events := regular.collisionTimeFinset.filter crosses
  have eventSpec (time : ℝ≥0) : time ∈ events ↔ time ≤ tau ∧ crosses time := by
    constructor
    · intro member
      obtain ⟨event, cross⟩ := Finset.mem_filter.mp member
      exact ⟨(regular.mem_collisionTimeFinset.mp event).2, cross⟩
    · rintro ⟨bounded, first, second, collision⟩
      refine Finset.mem_filter.mpr ⟨?_, first, second, collision⟩
      obtain ⟨left, right, normal, _pair, collision⟩ := collision
      exact regular.mem_collisionTimeFinset.mpr ⟨⟨left, right, normal, collision⟩, bounded⟩
  have nonempty : events.Nonempty := by
    by_contra empty
    apply crossing
    intro time window first second collision
    exact empty ⟨time, (eventSpec time).mpr ⟨window.2, first, second, collision⟩⟩
  let time := events.min' nonempty
  have selected := (eventSpec time).mp (Finset.min'_mem events nonempty)
  refine ⟨time, ⟨zero_le, selected.1⟩, ?_, selected.2⟩
  intro earlier before query window first second collision
  have event : query ∈ events := (eventSpec query).mpr
    ⟨window.2.trans (before.le.trans selected.1), first, second, collision⟩
  exact (not_le_of_gt (window.2.trans_lt before)) (Finset.min'_le events query event)

/-- Equation (5.9) for the actual original trajectories and BODY witnesses:
UNION no-cross iff every original edge pair is noninteracting. ONE original
input conull set precedes every actual context and edge pair. -/
theorem ae_noCrossCollision_iff_all_edgeNoninteractions
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ context : EdgeContext hd positive Lambda Gamma tau molecules initial,
        NoCrossCollision hd positive Lambda Gamma tau molecules initial ↔
          ∀ (firstEdge : molecules.first.data.incidence.Edge)
            (secondEdge : molecules.second.data.incidence.Edge),
            EdgeNoninteraction context firstEdge secondEdge := by
  filter_upwards [ae_allSubset_certificates (N := N) hd positive Lambda Gamma,
    ae_unionPartialTrajectory_eq_composed_of_noCross (N := N) hd positive Lambda Gamma,
    ae_unionPartialTrajectory_eq_composed_before_cross (N := N) hd positive Lambda Gamma,
    ae_edgePrecollisionAt_time_unique hd positive Lambda Gamma tau molecules]
    with initial certificates closedComparison firstComparison unique
  obtain ⟨certificate, actual, regular⟩ := certificates molecules.unionParticleSet
  intro context
  constructor
  · intro noCross firstEdge secondEdge
    by_cases contactExists : ∃ time, EdgePrecollisionAt context firstEdge secondEdge time
    · obtain ⟨time, contact⟩ := contactExists
      refine Or.inr ⟨time, contact, ?_⟩
      have same : TrajectoryPrefixEquivalent time certificate.trajectory
          (composedUnionTrajectory hd positive Lambda Gamma molecules initial) := by
        apply trajectoryPrefixEquivalent_iff.mpr
        intro query bounded
        rw [actual]
        exact trajectoryPrefixEquivalent_iff.mp (closedComparison ell molecules tau noCross)
          query (bounded.trans contact.1.2)
      have rawEq := composed_gate_eq_certificate certificate same (molecules.edgeParticlePair firstEdge secondEdge)
      cases decision : rawCausalGoverningValue (epsilon := epsilon) Lambda Gamma
          (composedUnionTrajectory hd positive Lambda Gamma molecules initial) time
          (molecules.edgeParticlePair firstEdge secondEdge) with
      | false => rfl
      | true =>
          have enabled : section4CausalHistoryGoverning .particleLineCount Lambda Gamma time
              (certificate.history time) (molecules.edgeParticlePair firstEdge secondEdge) = true :=
            rawEq.symm.trans decision
          have pre := precollision_of_configuration_eq
            (trajectoryPrefixEquivalent_iff.mp same time le_rfl).symm contact.2.2.2
          have collision := (certificate.collision_iff_enabled time _).mpr ⟨pre, enabled⟩
          apply False.elim
          apply noCross time contact.1
            (molecules.first.lineLabelEquiv (molecules.first.data.incidence.lineOfEdge firstEdge))
            (molecules.second.lineLabelEquiv (molecules.second.data.incidence.lineOfEdge secondEdge))
          simpa only [actual, unionPartialTrajectory, Definition53DisjointMoleculePair.edgeParticlePair,
            Definition53DisjointMoleculePair.firstEdgeParticle, Definition53DisjointMoleculePair.secondEdgeParticle]
            using collision
    · exact Or.inl (fun time contact => contactExists ⟨time, contact⟩)
  · intro noninteractions
    by_contra crossing
    have unionRegular : RegularTrajectoryOn epsilon
        (unionPartialTrajectory hd positive Lambda Gamma molecules initial) tau := by
      simpa only [actual, unionPartialTrajectory] using regular tau
    obtain ⟨time, window, before, first, second, collision⟩ :=
      first_cross_collision molecules initial unionRegular crossing
    have history := firstComparison ell molecules time before
    have same : TrajectoryPrefixEquivalent time certificate.trajectory
        (composedUnionTrajectory hd positive Lambda Gamma molecules initial) := by
      simpa only [actual, unionPartialTrajectory] using history
    have composedContact := precollision_of_configuration_eq
      (trajectoryPrefixEquivalent_iff.mp history time le_rfl) collision.precollisional
    obtain ⟨firstEdge, secondEdge, firstEq, secondEq, contact⟩ :=
      exists_edgePrecollisionAt_of_crossPrecollision context time window first second composedContact
    have certificateCollision : ParticlePairCollisionAt epsilon certificate.trajectory time
        (molecules.edgeParticlePair firstEdge secondEdge) := by
      simpa only [actual, unionPartialTrajectory, Definition53DisjointMoleculePair.edgeParticlePair,
        firstEq, secondEq] using collision
    have enabled := ((certificate.collision_iff_enabled time _).mp certificateCollision).2
    have decision := (composed_gate_eq_certificate certificate same
      (molecules.edgeParticlePair firstEdge secondEdge)).trans enabled
    rcases noninteractions firstEdge secondEdge with noOverlap | truncated
    · exact noOverlap time contact
    · obtain ⟨otherTime, otherContact, disabled⟩ := truncated
      have sameTime := unique context context firstEdge secondEdge time otherTime contact otherContact
      rw [← sameTime, decision] at disabled
      exact Bool.noConfusion disabled

/-- Equation (5.5): the original actual pair-UNION no-cross indicator is
exactly the complete finite product over BOTH original edge carriers. -/
theorem ae_noCrossCollision_indicator_eq_edgeProduct
    {d N ell : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) (molecules : Definition53DisjointMoleculePair N ell) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ context : EdgeContext hd positive Lambda Gamma tau molecules initial,
        (if NoCrossCollision hd positive Lambda Gamma tau molecules initial then (1 : ℝ) else 0) =
          ∏ firstEdge : molecules.first.data.incidence.Edge,
            ∏ secondEdge : molecules.second.data.incidence.Edge,
              if EdgeNoninteraction context firstEdge secondEdge then (1 : ℝ) else 0 := by
  filter_upwards [ae_noCrossCollision_iff_all_edgeNoninteractions hd positive Lambda Gamma tau molecules]
    with initial equivalent
  intro context
  rw [propext (equivalent context)]
  simp_rw [definition55_finiteIndicatorProduct_eq_indicator_forall]
  split_ifs <;> rfl

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
