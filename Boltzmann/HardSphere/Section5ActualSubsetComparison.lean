module

public import Boltzmann.HardSphere.Section5ActualAEPartialDynamics

/-!
# Actual closed-prefix comparison on nested physical subsets

The existing causal subsystem theorem applies to independently selected
actual subset certificates on one full-input conull set. The literal
physical inclusion fixes the native finite-label embedding and the local
initial configuration. All subsets, horizons, and isolation conditions
are after AE; no certificate or finite-history premise is supplied.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE
open Classical MeasureTheory
open scoped NNReal
noncomputable section

/-- The canonical finite-coordinate embedding of an ORIGINAL physical
subset inclusion. Every particle retains its original physical label. -/
def subsetInclusionEmbedding {N : ℕ} {small large : Definition51ParticleSubset N}
    (included : small ⊆ large) :
    Fin (Fintype.card (Definition51SubsetLabel small)) ↪
      Fin (Fintype.card (Definition51SubsetLabel large)) where
  toFun particle := (Fintype.equivFin (Definition51SubsetLabel large))
    ⟨((Fintype.equivFin (Definition51SubsetLabel small)).symm particle).1,
      included ((Fintype.equivFin (Definition51SubsetLabel small)).symm particle).2⟩
  inj' := by
    intro first second same
    apply (Fintype.equivFin (Definition51SubsetLabel small)).symm.injective
    exact Subtype.ext (congrArg (fun point : Definition51SubsetLabel large => point.1)
      ((Fintype.equivFin (Definition51SubsetLabel large)).injective same))

private theorem transported_initial_trajectory {d K : ℕ} {epsilon : ℝ}
    {governing : ModifiedGoverningProperty d K epsilon} {first second : Configuration d K}
    (same : first = second) (certificate : ModifiedDynamicsCertificate epsilon governing second) :
    (Eq.mpr (congrArg (fun initial => ModifiedDynamicsCertificate epsilon governing initial) same)
      certificate).trajectory = certificate.trajectory := by
  cases same
  rfl

/-- The actual independently selected nested subset trajectories coincide
on the original closed prefix whenever every large-system collision
touching the small subset keeps its partner there. All original inputs,
including their selected exceptional extensions, remain the same objects;
their genuine certificates and finite histories are derived on one AE set. -/
theorem ae_nestedSubset_prefixEquivalent_of_isolated
    {d N : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ) :
    ∀ᵐ initial : Definition51FullConfiguration d N ∂volume,
      ∀ (small large : Definition51ParticleSubset N) (included : small ⊆ large) (tau : ℝ≥0),
        let embed := subsetInclusionEmbedding included
        let source := subsetRawTrajectory hd positive Lambda Gamma large
          (definition51RestrictConfiguration large initial)
        let localPath := subsetRawTrajectory hd positive Lambda Gamma small
          (definition51RestrictConfiguration small initial)
        (∀ time ∈ Set.Icc 0 tau,
          ∀ (first : Fin (Fintype.card (Definition51SubsetLabel small)))
            (other : Fin (Fintype.card (Definition51SubsetLabel large))) (normal : Velocity d),
            CollisionAtPair epsilon source time (embed first) other normal → other ∈ Set.range embed) →
        TrajectoryPrefixEquivalent tau localPath (fun time particle => source time (embed particle)) := by
  filter_upwards [ae_allSubset_certificates (N := N) hd positive Lambda Gamma] with initial certificates
  intro small large included tau
  dsimp only
  intro isolated
  obtain ⟨source, sourcePath, sourceRegular⟩ := certificates large
  obtain ⟨localSource, localPath, localRegular⟩ := certificates small
  let embed := subsetInclusionEmbedding included
  have initialEq : (fun particle => definition51SubsetConfigurationEquiv d large
      (definition51RestrictConfiguration large initial) (embed particle)) =
      definition51SubsetConfigurationEquiv d small (definition51RestrictConfiguration small initial) := by
    funext particle
    change initial (((Fintype.equivFin (Definition51SubsetLabel large)).symm
      ((Fintype.equivFin (Definition51SubsetLabel large))
        ⟨((Fintype.equivFin (Definition51SubsetLabel small)).symm particle).1, _⟩)).1) =
      initial ((Fintype.equivFin (Definition51SubsetLabel small)).symm particle).1
    rw [Equiv.symm_apply_apply]
  let localCertificate := Eq.mpr
    (congrArg (fun point => ModifiedDynamicsCertificate epsilon
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma) point) initialEq) localSource
  have localRead : localCertificate.trajectory = localSource.trajectory :=
    transported_initial_trajectory initialEq localSource
  have closedIsolation : ∀ time ∈ Set.Icc 0 tau,
      ∀ (first : Fin (Fintype.card (Definition51SubsetLabel small)))
        (other : Fin (Fintype.card (Definition51SubsetLabel large))) (normal : Velocity d),
        CollisionAtPair epsilon source.trajectory time (embed first) other normal → other ∈ Set.range embed := by
    simpa only [sourcePath] using isolated
  have localFinite : (collisionTimesUpTo epsilon localCertificate.trajectory tau).Finite := by
    rw [localRead]
    exact (localRegular tau).collisionTimesFinite
  have comparison := section4Causal_subsystem_prefixEquivalent .particleLineCount Lambda Gamma
    source embed localCertificate tau (sourceRegular tau).collisionTimesFinite localFinite closedIsolation
  simpa only [localRead, sourcePath, localPath] using comparison

end
end Boltzmann.HardSphere.Section5ActualAE
