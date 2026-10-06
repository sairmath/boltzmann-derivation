module

public import Boltzmann.HardSphere.Section5ActualComponentOrderedConditions
public import Boltzmann.HardSphere.Section5ActualSubsetComparison
public import Boltzmann.HardSphere.Section5ActualAEComposedAdmissibility

/-!
# Actual pair-union history before a cross-component collision

Existing isolated-subset comparison supplies each original physical
coordinate of the actual union. It therefore agrees with the actual
composition on a collision-free closed window. Left continuity extends
agreement before the first cross collision to its incoming endpoint.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory Boltzmann.Molecule Filter
open scoped NNReal Topology
noncomputable section

private theorem first_inclusion_read {N ell : ℕ}
    (molecules : Definition53DisjointMoleculePair N ell)
    (label : Definition51SubsetLabel molecules.first.particleSet) :
    subsetInclusionEmbedding (show molecules.first.particleSet ⊆ molecules.unionParticleSet
      from Finset.subset_union_left) ((Fintype.equivFin _) label) =
      molecules.unionLabelEquivFin (molecules.firstLabelInUnion label) := by
  simp only [subsetInclusionEmbedding, Function.Embedding.coeFn_mk, Equiv.symm_apply_apply]
  rfl

private theorem first_isolated {d N ell : ℕ} {epsilon : ℝ}
    (molecules : Definition53DisjointMoleculePair N ell)
    (gamma : RawTrajectory d (Fintype.card (Definition51SubsetLabel molecules.unionParticleSet)))
    (tau : ℝ≥0)
    (noCross : ∀ time ∈ Set.Icc 0 tau,
      ∀ (first : Definition51SubsetLabel molecules.first.particleSet)
        (second : Definition51SubsetLabel molecules.second.particleSet) (normal : Velocity d),
        ¬ CollisionAtPair epsilon gamma time
          (molecules.unionLabelEquivFin (molecules.firstLabelInUnion first))
          (molecules.unionLabelEquivFin (molecules.secondLabelInUnion second)) normal) :
    let embed := subsetInclusionEmbedding (show molecules.first.particleSet ⊆ molecules.unionParticleSet
      from Finset.subset_union_left)
    ∀ time ∈ Set.Icc 0 tau,
      ∀ first other normal, CollisionAtPair epsilon gamma time (embed first) other normal →
        other ∈ Set.range embed := by
  dsimp only
  intro time window first other normal collision
  let label := molecules.unionLabelEquivFin.symm other
  by_cases inside : label.1 ∈ molecules.first.particleSet
  · refine ⟨(Fintype.equivFin _) ⟨label.1, inside⟩, ?_⟩
    rw [first_inclusion_read]
    have same : molecules.firstLabelInUnion ⟨label.1, inside⟩ = label := Subtype.ext rfl
    rw [same]
    exact molecules.unionLabelEquivFin.apply_symm_apply other
  · have second : label.1 ∈ molecules.second.particleSet :=
      (Finset.mem_union.mp label.2).resolve_left inside
    have firstEq := first_inclusion_read molecules ((Fintype.equivFin _).symm first)
    rw [Equiv.apply_symm_apply] at firstEq
    have secondEq : molecules.unionLabelEquivFin (molecules.secondLabelInUnion ⟨label.1, second⟩) = other := by
      have same : molecules.secondLabelInUnion ⟨label.1, second⟩ = label := Subtype.ext rfl
      rw [same]
      exact molecules.unionLabelEquivFin.apply_symm_apply other
    exact (noCross time window ((Fintype.equivFin _).symm first) ⟨label.1, second⟩ normal
      (by simpa only [firstEq, secondEq] using collision)).elim

/-- On one input conull set the actual union reads its first independently
selected subset at every closed-window query when there is no cross collision. -/
theorem ae_unionPartialTrajectory_first_of_noCross
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (molecules : Definition53DisjointMoleculePair N ell) (tau : ℝ≥0),
        NoCrossCollision hd positive Lambda Gamma tau molecules initial →
        ∀ query ≤ tau, ∀ label : Definition51SubsetLabel molecules.first.particleSet,
          unionPartialTrajectory hd positive Lambda Gamma molecules initial query
              (molecules.unionLabelEquivFin (molecules.firstLabelInUnion label)) =
            subsetRawTrajectory hd positive Lambda Gamma molecules.first.particleSet
              (definition51RestrictConfiguration molecules.first.particleSet initial) query
              ((Fintype.equivFin _) label) := by
  filter_upwards [ae_nestedSubset_prefixEquivalent_of_isolated (N := N) hd positive Lambda Gamma]
    with initial comparison
  intro ell molecules tau noCross
  have isolated := first_isolated molecules (unionPartialTrajectory hd positive Lambda Gamma molecules initial)
    tau (by
      intro time window first second normal collision
      exact noCross time window first second
        ((particlePairCollisionAt_distinctParticlePair_iff _).mpr ⟨normal, collision⟩))
  have same := comparison molecules.first.particleSet molecules.unionParticleSet
    Finset.subset_union_left tau isolated
  intro query bounded label
  have value := congrFun (trajectoryPrefixEquivalent_iff.mp same query bounded) ((Fintype.equivFin _) label)
  rw [first_inclusion_read] at value
  exact value.symm

/-- The actual UNION and actual COMPOSITION agree on the original CLOSED
window under the original no-cross event, uniformly over all molecule pairs. -/
theorem ae_unionPartialTrajectory_eq_composed_of_noCross
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (molecules : Definition53DisjointMoleculePair N ell) (tau : ℝ≥0),
        NoCrossCollision hd positive Lambda Gamma tau molecules initial →
        TrajectoryPrefixEquivalent tau
          (unionPartialTrajectory hd positive Lambda Gamma molecules initial)
          (composedUnionTrajectory hd positive Lambda Gamma molecules initial) := by
  filter_upwards [ae_unionPartialTrajectory_first_of_noCross (N := N) hd positive Lambda Gamma]
    with initial firstReads
  intro ell molecules tau noCross
  have first := firstReads ell molecules tau noCross
  have second := firstReads ell (definition53SwapDisjointMoleculePair molecules) tau
    ((noCrossCollision_swap hd positive Lambda Gamma tau molecules initial).mp noCross)
  apply trajectoryPrefixEquivalent_iff.mpr
  intro query bounded
  funext particle
  let label := molecules.unionLabelEquivFin.symm particle
  have represented : molecules.unionLabelEquivFin label = particle := molecules.unionLabelEquivFin.apply_symm_apply particle
  rcases Finset.mem_union.mp label.2 with inFirst | inSecond
  · have named : molecules.firstLabelInUnion ⟨label.1, inFirst⟩ = label := Subtype.ext rfl
    have read := first query bounded ⟨label.1, inFirst⟩
    rw [← composedTrajectory_firstLabel hd positive Lambda Gamma molecules initial query] at read
    simpa only [named, represented] using read
  · have named : molecules.secondLabelInUnion ⟨label.1, inSecond⟩ = label := Subtype.ext rfl
    have swappedLabel : definition53SwapUnionIndexEquiv molecules particle =
        (definition53SwapDisjointMoleculePair molecules).unionLabelEquivFin
          ((definition53SwapDisjointMoleculePair molecules).firstLabelInUnion ⟨label.1, inSecond⟩) := by
      change (Fintype.equivFin _) (definition53SwapUnionCastEquiv molecules
        ((Fintype.equivFin (Definition51SubsetLabel molecules.unionParticleSet)).symm particle)) = _
      rfl
    have read := second query bounded ⟨label.1, inSecond⟩
    rw [← composedTrajectory_firstLabel hd positive Lambda Gamma
      (definition53SwapDisjointMoleculePair molecules) initial query] at read
    rw [← swappedLabel] at read
    exact (unionPartialTrajectory_swap hd positive Lambda Gamma molecules initial query particle).trans
      (read.trans (composedUnionTrajectory_swap hd positive Lambda Gamma molecules initial query particle).symm)

private theorem incoming_eq_of_agreement_below
    {d K : ℕ} {epsilon : ℝ} {first second : RawTrajectory d K}
    (firstAdmissible : AdmissibleTrajectory epsilon first)
    (secondAdmissible : AdmissibleTrajectory epsilon second)
    (sameZero : first 0 = second 0) (cut : ℝ≥0)
    (sameBefore : ∀ time < cut, first time = second time) : first cut = second cut := by
  by_cases zero : cut = 0
  · simpa only [zero] using sameZero
  have positive : 0 < cut := pos_iff_ne_zero.mpr zero
  letI : (𝓝[<] cut).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, positive⟩
  funext particle
  have firstPosition := (firstAdmissible.positionContinuous particle).continuousAt.tendsto.mono_left
    (show 𝓝[<] cut ≤ 𝓝 cut from nhdsWithin_le_nhds)
  have secondPosition := (secondAdmissible.positionContinuous particle).continuousAt.tendsto.mono_left
    (show 𝓝[<] cut ≤ 𝓝 cut from nhdsWithin_le_nhds)
  have firstVelocity := (firstAdmissible.velocityLeftContinuous particle cut).mono_left
    (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
  have secondVelocity := (secondAdmissible.velocityLeftContinuous particle cut).mono_left
    (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
  have same : (fun time => first time particle) =ᶠ[𝓝[<] cut] fun time => second time particle := by
    filter_upwards [self_mem_nhdsWithin] with time earlier
    exact congrFun (sameBefore time earlier) particle
  exact tendsto_nhds_unique_of_eventuallyEq (firstPosition.prodMk_nhds firstVelocity)
    (secondPosition.prodMk_nhds secondVelocity) same

/-- Absence of cross collisions before a cut gives agreement INCLUDING
its incoming endpoint. This is the history used at the first cross event
in (5.9), without assuming agreement or isolation at that event. -/
theorem ae_unionPartialTrajectory_eq_composed_before_cross
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (ell : ℕ) (molecules : Definition53DisjointMoleculePair N ell) (cut : ℝ≥0),
        (∀ earlier < cut, NoCrossCollision hd positive Lambda Gamma earlier molecules initial) →
        TrajectoryPrefixEquivalent cut
          (unionPartialTrajectory hd positive Lambda Gamma molecules initial)
          (composedUnionTrajectory hd positive Lambda Gamma molecules initial) := by
  filter_upwards [ae_unionPartialTrajectory_eq_composed_of_noCross (N := N) hd positive Lambda Gamma,
    ae_allSubset_certificates (N := N) hd positive Lambda Gamma,
    ae_composedUnionTrajectory_admissible_allMolecules (N := N) hd positive Lambda Gamma]
    with initial comparisons certificates composedAdmissible
  intro ell molecules cut before
  obtain ⟨certificate, actual, _regular⟩ := certificates molecules.unionParticleSet
  have unionAdmissible : AdmissibleTrajectory epsilon
      (unionPartialTrajectory hd positive Lambda Gamma molecules initial) := by
    simpa only [actual, unionPartialTrajectory] using certificate.admissible
  have sameZero : unionPartialTrajectory hd positive Lambda Gamma molecules initial 0 =
      composedUnionTrajectory hd positive Lambda Gamma molecules initial 0 := by
    unfold unionPartialTrajectory composedUnionTrajectory
    rw [subsetRawTrajectory_zero, ambientComposedPartialFlowMap_zero]
  have sameBefore (time : ℝ≥0) (earlier : time < cut) :
      unionPartialTrajectory hd positive Lambda Gamma molecules initial time =
        composedUnionTrajectory hd positive Lambda Gamma molecules initial time :=
    trajectoryPrefixEquivalent_iff.mp (comparisons ell molecules time (before time earlier)) time le_rfl
  have boundary := incoming_eq_of_agreement_below unionAdmissible (composedAdmissible ell molecules)
    sameZero cut sameBefore
  apply trajectoryPrefixEquivalent_iff.mpr
  intro time bounded
  rcases lt_or_eq_of_le bounded with earlier | rfl
  · exact sameBefore time earlier
  · exact boundary

end
end Boltzmann.HardSphere.Section5ActualAE
