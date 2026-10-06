module

public import Boltzmann.HardSphere.Section5CausalReplayGoverningNaturality
public import Boltzmann.HardSphere.ModifiedDynamicsCertificateTransport
public import Boltzmann.HardSphere.CertifiedFiniteHistoryUniqueness

/-!
# Actual certificate transport and finite-history covariance for replay dynamics

Source boundary: Definitions 3.15--3.17 and the coordinate change needed
for (5.15), arXiv:2408.07818v3, pp.29--30,42. The proved TOTAL finite-replay
governing covariance discharges the old transport theorem's entire
governing-compatibility premise. Conjugate actual admissible histories are
identified with the literal admissibleHistoryEquiv by their coordinate values.
The transported certificate retains the literal inverse-coordinate trajectory.

A separately supplied target certificate is compared by the existing proved
finite-collision history uniqueness, NOT by assumed WellDefinedAt or selected
flow equality. Actual closed collision sets must be finite only on the
specified query horizon. Incoming endpoints and zero are retained.
The rule remains the constructed finite-replay rule; this is not closure of
the geometric Footnote-6 interpretation of Definition 3.17 or AE flow covariance.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {sourceData targetData : MoleculeData}
  (iso : MoleculeDataIso sourceData targetData)
  (wellFormed : sourceData.WellFormed)
  {sourceLabels : NormalizedLineLabeling sourceData.incidence}
  {targetLabels : NormalizedLineLabeling targetData.incidence}
  (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
  {d : ℕ} {epsilon : ℝ} {initial : Configuration d targetData.incidence.lineCount}
  (source : ModifiedDynamicsCertificate epsilon (section5CausalReplayGoverning sourceLabels)
    (fun particle => initial (iso.lineFinEquiv particle)))

/-- Construct a genuine target certificate of the constructed total
replay rule. Its all-history compatibility is PROVED, not assumed. -/
def section5CausalReplayReindex :
    ModifiedDynamicsCertificate epsilon (section5CausalReplayGoverning targetLabels) initial := by
  apply reindex_of_governing_compatibility iso.lineFinEquiv source
  intro query historyS historyT same pair
  have targetHistory : admissibleHistoryEquiv iso.lineFinEquiv epsilon query historyS = historyT := by
    apply Subtype.ext
    funext time particle
    change historyS.1 time (iso.lineFinEquiv.symm particle) = historyT.1 time particle
    simpa only [Equiv.apply_symm_apply] using same time (iso.lineFinEquiv.symm particle)
  rw [← targetHistory]
  exact (section5CausalReplayGoverning_iso iso wellFormed compatible historyS pair).symm

/-- The complete transported trajectory is the literal inverse-coordinate
copy; no independently selected dynamics has been identified here. -/
theorem section5CausalReplayReindex_trajectory :
    (source.section5CausalReplayReindex iso wellFormed compatible).trajectory =
      fun time particle => source.trajectory time (iso.lineFinEquiv.symm particle) := rfl

include wellFormed compatible

/-- Two genuine replay-rule certificates with matched physical initial
configurations are coordinate-conjugate on every supplied finite closed
history. The comparison uses proved finite-history uniqueness only. -/
theorem section5CausalReplayReindex_prefixEquivalent_of_finiteCollisions
    (target : ModifiedDynamicsCertificate epsilon (section5CausalReplayGoverning targetLabels) initial)
    (query : ℝ≥0)
    (sourceFinite : (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (targetFinite : (collisionTimesUpTo epsilon target.trajectory query).Finite) :
    TrajectoryPrefixEquivalent query
      (fun time particle => source.trajectory time (iso.lineFinEquiv.symm particle))
      target.trajectory := by
  let moved := source.section5CausalReplayReindex iso wellFormed compatible
  have conjugacy : TrajectoryConjugate source.trajectory moved.trajectory iso.lineFinEquiv := by
    intro time particle
    change source.trajectory time particle =
      source.trajectory time (iso.lineFinEquiv.symm (iso.lineFinEquiv particle))
    rw [Equiv.symm_apply_apply]
  let sourceRegular : RegularTrajectoryOn epsilon source.trajectory query :=
    ⟨source.admissible, sourceFinite⟩
  have movedFinite : (collisionTimesUpTo epsilon moved.trajectory query).Finite :=
    (conjugacy.section5_regularTrajectoryOn_map sourceRegular).collisionTimesFinite
  exact moved.prefixEquivalent_of_finiteCollisions target rfl query movedFinite targetFinite

/-- Pointwise finite-query covariance between TWO actual certificates,
derived from the same actual finite-history comparison. -/
theorem section5CausalReplayConjugateOn_of_finiteCollisions
    (target : ModifiedDynamicsCertificate epsilon (section5CausalReplayGoverning targetLabels) initial)
    (query : ℝ≥0)
    (sourceFinite : (collisionTimesUpTo epsilon source.trajectory query).Finite)
    (targetFinite : (collisionTimesUpTo epsilon target.trajectory query).Finite) :
    ∀ time : ℝ≥0, time ≤ query → ∀ particle : Fin sourceData.incidence.lineCount,
      source.trajectory time particle = target.trajectory time (iso.lineFinEquiv particle) := by
  have history := source.section5CausalReplayReindex_prefixEquivalent_of_finiteCollisions
    iso wellFormed compatible target query sourceFinite targetFinite
  intro time bounded particle
  have same := congrFun ((trajectoryPrefixEquivalent_iff.mp history) time bounded)
    (iso.lineFinEquiv particle)
  simpa only [Equiv.symm_apply_apply] using same

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
