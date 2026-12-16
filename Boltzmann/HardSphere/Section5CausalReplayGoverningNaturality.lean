module

public import Boltzmann.HardSphere.Section5CausalReplayGoverning
public import Boltzmann.HardSphere.Section5ConstructedReplayViewNaturality
public import Boltzmann.HardSphere.AdmissibleHistoryReindex

/-!
# Total finite-replay governing covariance on actual admissible histories

Source boundary: Definition 3.17 and the coordinate change needed for
(5.15), arXiv:2408.07818v3, pp.30,42. Actual regular extensions are transported
in BOTH directions by the literal finite-coordinate trajectory equivalence.
Admissibility is transported by the proved physical trajectory theorem;
finiteness follows from equality of the original collision-time sets.
The existing actual replay-decision covariance then proves the TOTAL rule
covariance on the actual admissible-history equivalence.

The statement includes histories without regular extensions: no extension
or exceptional-domain assumption is supplied. Both such fallback branches
are covered by the two-sided existential transport. No independently selected
flows are identified. This remains finite-replay covariance, not closure of
the Footnote-6 geometric relative-prefix interpretation of Definition 3.17.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TrajectoryConjugate
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Physical coordinate conjugacy preserves regularity on the SAME closed
horizon because its exact collision-time set is unchanged. -/
theorem section5_regularTrajectoryOn_map
    {d N N' : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    {gamma : RawTrajectory d N} {delta : RawTrajectory d N'} {e : Fin N ≃ Fin N'}
    (conjugacy : TrajectoryConjugate gamma delta e)
    (regular : RegularTrajectoryOn epsilon gamma query) :
    RegularTrajectoryOn epsilon delta query where
  admissible := conjugacy.admissibleTrajectory_map regular.admissible
  collisionTimesFinite := by
    have exactTimes : collisionTimesUpTo epsilon gamma query =
        collisionTimesUpTo epsilon delta query := by
      ext time
      exact and_congr (conjugacy.collisionAt_iff epsilon time) Iff.rfl
    rw [← exactTimes]
    exact regular.collisionTimesFinite

end
end Boltzmann.Molecule.TrajectoryConjugate

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The positive total-rule predicate is transported on EVERY admissible
history, by transporting its genuine regular extensions in both directions. -/
theorem section5CausalReplayGate_iso_iff
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (wellFormed : source.WellFormed)
    {sourceLabels : NormalizedLineLabeling source.incidence}
    {targetLabels : NormalizedLineLabeling target.incidence}
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    (history : AdmissibleHistory d source.incidence.lineCount epsilon query)
    (pair : DistinctParticlePair source.incidence.lineCount) :
    Section5CausalReplayGate targetLabels
        (admissibleHistoryEquiv iso.lineFinEquiv epsilon query history)
        (distinctLabelPairCongr iso.lineFinEquiv pair) ↔
      Section5CausalReplayGate sourceLabels history pair := by
  constructor
  · rintro ⟨delta, targetRegular, targetSame, targetGate⟩
    let gamma := finiteLabelTrajectoryEquiv iso.lineFinEquiv.symm delta
    have conjugacy : TrajectoryConjugate gamma delta iso.lineFinEquiv := by
      intro time particle
      rfl
    let sourceRegular := conjugacy.symm.section5_regularTrajectoryOn_map targetRegular
    have sourceSame : restrictTrajectory gamma query = history.1 := by
      funext time particle
      have same := congrFun (congrFun targetSame time) (iso.lineFinEquiv particle)
      change delta time.1 (iso.lineFinEquiv particle) =
        history.1 time (iso.lineFinEquiv.symm (iso.lineFinEquiv particle)) at same
      change delta time.1 (iso.lineFinEquiv particle) = history.1 time particle
      simpa only [Equiv.symm_apply_apply] using same
    refine ⟨gamma, sourceRegular, sourceSame, ?_⟩
    have decisionEq := section5_actualReplayDecision_isoMap iso wellFormed compatible
      conjugacy sourceRegular targetRegular pair
    exact decisionEq.symm.trans targetGate
  · rintro ⟨gamma, sourceRegular, sourceSame, sourceGate⟩
    let delta := finiteLabelTrajectoryEquiv iso.lineFinEquiv gamma
    have conjugacy : TrajectoryConjugate gamma delta iso.lineFinEquiv := by
      intro time particle
      change gamma time particle = gamma time (iso.lineFinEquiv.symm (iso.lineFinEquiv particle))
      rw [Equiv.symm_apply_apply]
    let targetRegular := conjugacy.section5_regularTrajectoryOn_map sourceRegular
    have targetSame : restrictTrajectory delta query =
        (admissibleHistoryEquiv iso.lineFinEquiv epsilon query history).1 := by
      funext time particle
      change gamma time.1 (iso.lineFinEquiv.symm particle) =
        history.1 time (iso.lineFinEquiv.symm particle)
      exact congrFun (congrFun sourceSame time) (iso.lineFinEquiv.symm particle)
    refine ⟨delta, targetRegular, targetSame, ?_⟩
    have decisionEq := section5_actualReplayDecision_isoMap iso wellFormed compatible
      conjugacy sourceRegular targetRegular pair
    exact decisionEq.trans sourceGate

/-- Covariance of the TOTAL governing Boolean on the literal admissible
history equivalence, including failed replay and nonregular-extension
histories. No independent prescribed-flow conjugacy is assumed. -/
theorem section5CausalReplayGoverning_iso
    {source target : MoleculeData} (iso : MoleculeDataIso source target)
    (wellFormed : source.WellFormed)
    {sourceLabels : NormalizedLineLabeling source.incidence}
    {targetLabels : NormalizedLineLabeling target.incidence}
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    (history : AdmissibleHistory d source.incidence.lineCount epsilon query)
    (pair : DistinctParticlePair source.incidence.lineCount) :
    section5CausalReplayGoverning targetLabels query
        (admissibleHistoryEquiv iso.lineFinEquiv epsilon query history)
        (distinctLabelPairCongr iso.lineFinEquiv pair) =
      section5CausalReplayGoverning sourceLabels query history pair := by
  classical
  unfold section5CausalReplayGoverning
  simp only [section5CausalReplayGate_iso_iff iso wellFormed compatible history pair]

end
end Boltzmann.HardSphere
