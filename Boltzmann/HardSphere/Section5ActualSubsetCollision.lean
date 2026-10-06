module

public import Boltzmann.HardSphere.Section5ActualSubsetComparison
public import Boltzmann.HardSphere.Section5ActualSubsystemCollision
public import Boltzmann.HardSphere.Section5ActualAECanonicalReduction

/-!
# Actual collisions in an isolated selected subset lift to its source

The existing actual subset comparison identifies the original closed
histories. The existing two-jump argument lifts every interior collision
to the same physical pair in the admissible larger trajectory. Existing
fixed-time collision nullity handles the original closed endpoint on one
input conull set. No comparison or collision-lifting premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- On the original CLOSED interval, every actual collision of an isolated
subset is an actual collision of the same physical source pair. All subset
choices and isolation witnesses follow one initial AE set. -/
theorem ae_nestedSubset_collision_lifts_of_isolated
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (Lambda Gamma : ℕ) (tau : ℝ≥0) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (small large : Definition51ParticleSubset N) (included : small ⊆ large),
        let embed := subsetInclusionEmbedding included
        let source := subsetRawTrajectory hd positive Lambda Gamma large
          (definition51RestrictConfiguration large initial)
        let localPath := subsetRawTrajectory hd positive Lambda Gamma small
          (definition51RestrictConfiguration small initial)
        (∀ time ∈ Set.Icc 0 tau,
          ∀ (first : Fin (Fintype.card (Definition51SubsetLabel small)))
            (other : Fin (Fintype.card (Definition51SubsetLabel large))) (normal : Velocity d),
            CollisionAtPair epsilon source time (embed first) other normal → other ∈ Set.range embed) →
        ∀ time ≤ tau, ∀ first second normal,
          CollisionAtPair epsilon localPath time first second normal →
            ∃ normal, CollisionAtPair epsilon source time (embed first) (embed second) normal := by
  filter_upwards [ae_nestedSubset_prefixEquivalent_of_isolated (N := N) hd positive Lambda Gamma,
    ae_allSubset_certificates (N := N) hd positive Lambda Gamma,
    ae_allSubset_noCollisionAt (N := N) hd positive Lambda Gamma tau]
    with initial comparisons certificates noTerminal
  intro small large included
  dsimp only
  intro isolated time bounded first second normal collision
  have before : time < tau := lt_of_le_of_ne bounded (by
    intro equal
    exact noTerminal small (equal ▸ ⟨first, second, normal, collision⟩))
  have historyEq := comparisons small large included tau isolated
  have restricted := (historyEq.collisionAtPair_iff_of_lt before epsilon first second normal).mp collision
  obtain ⟨certificate, selected, _regular⟩ := certificates large
  have admissible := certificate.admissible
  rw [selected] at admissible
  exact lift_restricted_collision admissible (subsetInclusionEmbedding included) restricted

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
