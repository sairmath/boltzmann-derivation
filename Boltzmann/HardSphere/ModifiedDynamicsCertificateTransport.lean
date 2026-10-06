module

public import Boltzmann.Molecule.AssociatedReductionIsoTransport

/-!
# Coordinate transport of an actual modified-dynamics certificate

The target trajectory is the literal inverse-coordinate reindexing of a
specified source certificate.  Full-axis admissibility, the exact unordered
collision iff, the pointwise free-flight equation (including the `toNNReal`
extension at zero), and the initial configuration are all derived.

The governing properties must agree on coordinate-conjugate admissible
histories.  This is an explicit ordinary compatibility hypothesis, not a
claim about arbitrary prescribed-oracle choices.  Comparing the transported
certificate with a separately selected target additionally requires the
existing `ModifiedDynamicsWellDefinedAt` at that exact target gate and input.
No flow existence, almost-everywhere upgrade, or associated integral is claimed.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

private theorem particlePairCollisionAt_iff_of_conjugate
    {d n n' : ℕ} {gamma : RawTrajectory d n}
    {gamma' : RawTrajectory d n'} {e : Fin n ≃ Fin n'}
    (h : TrajectoryConjugate gamma gamma' e) (epsilon : ℝ) (t : ℝ≥0)
    (pair : DistinctParticlePair n) :
    ParticlePairCollisionAt epsilon gamma t pair ↔
      ParticlePairCollisionAt epsilon gamma' t
        (distinctLabelPairCongr e pair) := by
  constructor
  · rintro ⟨i, j, omega, hpair, hcollision⟩
    refine ⟨e i, e j, omega, ?_,
      (h.collisionAtPair_iff epsilon t i j omega).mp hcollision⟩
    change Sym2.map e pair.1 = _
    rw [hpair, Sym2.map_mk]
  · rintro ⟨i, j, omega, hpair, hcollision⟩
    refine ⟨e.symm i, e.symm j, omega, ?_, ?_⟩
    · have hpull := congrArg (Sym2.map ⇑e.symm) hpair
      rw [distinctLabelPairCongr_coe, Sym2.map_map, Equiv.symm_comp_self,
        Sym2.map_id, id_eq, Sym2.map_mk] at hpull
      exact hpull
    · have hback := (h.collisionAtPair_iff epsilon t
        (e.symm i) (e.symm j) omega).mpr
      rw [e.apply_symm_apply, e.apply_symm_apply] at hback
      exact hback hcollision

namespace ModifiedDynamicsCertificate

variable {d n n' : ℕ} {epsilon : ℝ}
  {sourcePro : ModifiedGoverningProperty d n epsilon}
  {targetPro : ModifiedGoverningProperty d n' epsilon}
  {z : Boltzmann.Configuration d n'}
  (e : Fin n ≃ Fin n')
  (source : ModifiedDynamicsCertificate epsilon sourcePro (fun i => z (e i)))
  (hgate : ∀ (t : ℝ≥0)
    (historyS : AdmissibleHistory d n epsilon t)
    (historyT : AdmissibleHistory d n' epsilon t),
    (∀ (s : HistoryTime t) (i : Fin n), historyS.1 s i = historyT.1 s (e i)) →
    ∀ pair : DistinctParticlePair n,
      sourcePro t historyS pair =
        targetPro t historyT (distinctLabelPairCongr e pair))

include hgate

/-- Construct the genuine target certificate by inverse particle reindexing.
The compatibility hypothesis is only about the two actual governing properties
on coordinate-conjugate admissible prefixes. -/
def reindex_of_governing_compatibility :
    ModifiedDynamicsCertificate epsilon targetPro z := by
  let gammaT : RawTrajectory d n' := fun t j => source.trajectory t (e.symm j)
  have hconj : TrajectoryConjugate source.trajectory gammaT e := by
    intro t i
    simp only [gammaT, Equiv.symm_apply_apply]
  have hadm : AdmissibleTrajectory epsilon gammaT :=
    hconj.admissibleTrajectory_map source.admissible
  have henabled (t : ℝ≥0) (pair : DistinctParticlePair n) :
      ModifiedCollisionEnabledAt sourcePro source.trajectory source.admissible t pair ↔
        ModifiedCollisionEnabledAt targetPro gammaT hadm t
          (distinctLabelPairCongr e pair) := by
    unfold ModifiedCollisionEnabledAt
    rw [hconj.particlePairPrecollisionalAt_iff epsilon t pair,
      hgate t (admissibleHistoryOfTrajectory source.trajectory source.admissible t)
        (admissibleHistoryOfTrajectory gammaT hadm t) (fun s i => hconj s.1 i) pair]
  refine
    { dimension_at_least_two := source.dimension_at_least_two
      diameter_positive := source.diameter_positive
      trajectory := gammaT
      admissible := hadm
      initial := ?_
      collision_iff_enabled := ?_
      freeFlight := ?_ }
  · funext j
    change source.trajectory 0 (e.symm j) = z j
    rw [source.initial]
    exact congrArg z (e.apply_symm_apply j)
  · intro t pairT
    obtain ⟨pair, rfl⟩ := (distinctLabelPairCongr e).surjective pairT
    exact (particlePairCollisionAt_iff_of_conjugate hconj epsilon t pair).symm.trans
      ((source.collision_iff_enabled t pair).trans (henabled t pair))
  · intro j t hnot
    have hsource : ¬ ModifiedParticleEnabledAt sourcePro source.trajectory
        source.admissible (e.symm j) t := by
      rintro ⟨k, hne, hk⟩
      have hneT : j ≠ e k := by
        simpa only [e.apply_symm_apply] using e.injective.ne hne
      apply hnot
      refine ⟨e k, hneT, ?_⟩
      have hmapped := (henabled t (distinctParticlePair (e.symm j) k hne)).mp hk
      have hpair : distinctLabelPairCongr e (distinctParticlePair (e.symm j) k hne) =
          distinctParticlePair j (e k) hneT := by
        apply Subtype.ext
        simp only [distinctLabelPairCongr_coe, distinctParticlePair_val,
          Sym2.map_mk, Equiv.apply_symm_apply]
      exact hpair ▸ hmapped
    -- This is the same real-time path even at zero: its argument remains `s.toNNReal`.
    change OriginalFreeFlightAt (fun s k => source.trajectory s (e.symm k)) j t
    exact source.freeFlight (e.symm j) t hsource

/-- The constructed certificate keeps the literal inverse-coordinate trajectory. -/
theorem reindex_of_governing_compatibility_trajectory :
    (reindex_of_governing_compatibility e source hgate).trajectory =
      fun t j => source.trajectory t (e.symm j) := rfl

/-- A separately selected target certificate agrees at every time and particle,
provided the exact target gate and initial configuration are well defined.
The uniqueness premise is not an almost-everywhere statement. -/
theorem trajectoryConjugate_of_reindex_wellDefinedAt
    (target : ModifiedDynamicsCertificate epsilon targetPro z)
    (hunique : ModifiedDynamicsWellDefinedAt epsilon targetPro z) :
    TrajectoryConjugate source.trajectory target.trajectory e := by
  obtain ⟨selected, hselected⟩ := hunique
  have heq := (hselected (reindex_of_governing_compatibility e source hgate)).trans
    (hselected target).symm
  rw [reindex_of_governing_compatibility_trajectory] at heq
  intro t i
  simpa only [Equiv.symm_apply_apply] using congrFun (congrFun heq t) (e i)

end ModifiedDynamicsCertificate

end

end Boltzmann.HardSphere
