module

public import Boltzmann.Molecule.Section5PrescribedReplayNaturality

/-!
# Actual chronological history and replay under physical coordinate transport

Source: Definitions 3.7--3.8 and 3.17, and the coordinate change needed for
(5.15), arXiv:2408.07818v3, pp.27--30,42.
The actual strict event times, their chronological indices, and their
unordered physical pairs are transported, with repeated pairs retained.
For two supplied conjugate trajectories this gives the actual replay
correspondence with no event-alignment or oracle-view premise.
Conjugacy of independently selected prescribed flows is NOT asserted:
the explicit trajectory conjugacy here is only a coordinate-copy input.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TrajectoryConjugate
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

variable {d N N' : ℕ} {epsilon : ℝ}
  {gamma : RawTrajectory d N} {delta : RawTrajectory d N'}
  {e : Fin N ≃ Fin N'} {query : ℝ≥0}
  (conjugacy : TrajectoryConjugate gamma delta e)
  (source : RegularTrajectoryOn epsilon gamma query)
  (target : RegularTrajectoryOn epsilon delta query)

include conjugacy

/-- The exact finite set of strict collision times is unchanged. -/
theorem section5_strictPastCollisionTimeFinset_eq :
    source.strictPastCollisionTimeFinset = target.strictPastCollisionTimeFinset := by
  ext time
  rw [source.mem_strictPastCollisionTimeFinset, target.mem_strictPastCollisionTimeFinset]
  exact and_congr (conjugacy.collisionAt_iff epsilon time) Iff.rfl

/-- Actual event counts agree because their time sets are equal. -/
theorem section5_strictPastCollisionCount_eq :
    source.strictPastCollisionCount = target.strictPastCollisionCount :=
  congrArg Finset.card (conjugacy.section5_strictPastCollisionTimeFinset_eq source target)

/-- The same sorted position has the same actual event time. -/
theorem section5_strictPastCollisionTime_eq
    (index : Fin source.strictPastCollisionCount) :
    source.strictPastCollisionTime index =
      target.strictPastCollisionTime
        (Fin.cast (conjugacy.section5_strictPastCollisionCount_eq source target) index) := by
  have unique :
      (fun position : Fin source.strictPastCollisionCount =>
        target.strictPastCollisionTime
          (Fin.cast (conjugacy.section5_strictPastCollisionCount_eq source target) position)) =
        source.strictPastCollisionTime := by
    apply Finset.orderEmbOfFin_unique rfl
    · intro position
      rw [conjugacy.section5_strictPastCollisionTimeFinset_eq source target]
      exact target.strictPastCollisionTimeFinset.orderEmbOfFin_mem rfl _
    · exact target.strictMono_strictPastCollisionTime.comp
        (Fin.cast_strictMono (conjugacy.section5_strictPastCollisionCount_eq source target))
  exact (congrFun unique index).symm

/-- Exactly-two-particle collision rigidity determines the mapped
physical pair, independently of the chosen witness orientation. -/
theorem section5_strictPastCollisionOrderedPair_map
    (index : Fin source.strictPastCollisionCount) :
    Sym2.map e (Sym2.mk (source.strictPastCollisionOrderedPair index).1.1
        (source.strictPastCollisionOrderedPair index).1.2) =
      Sym2.mk
        (target.strictPastCollisionOrderedPair
          (Fin.cast (conjugacy.section5_strictPastCollisionCount_eq source target) index)).1.1
        (target.strictPastCollisionOrderedPair
          (Fin.cast (conjugacy.section5_strictPastCollisionCount_eq source target) index)).1.2 := by
  obtain ⟨sourceNormal, sourceCollision⟩ := source.strictPastCollisionOrderedPair_collision index
  obtain ⟨targetNormal, targetCollision⟩ := target.strictPastCollisionOrderedPair_collision
    (Fin.cast (conjugacy.section5_strictPastCollisionCount_eq source target) index)
  have moved := (conjugacy.collisionAtPair_iff epsilon _ _ _ sourceNormal).mp sourceCollision
  rw [conjugacy.section5_strictPastCollisionTime_eq source target index] at moved
  rw [Sym2.map_mk]
  exact Sym2.eq_iff.mpr (moved.eq_or_swap targetCollision)

/-- Every original event index is retained in the actual mapped history
word. No arbitrary equal-cardinality matching is chosen. -/
theorem section5DistinctCollisionWord_map :
    source.section5DistinctCollisionWord.map (distinctLabelPairCongr e) =
      target.section5DistinctCollisionWord := by
  unfold RegularTrajectoryOn.section5DistinctCollisionWord
    RegularTrajectoryOn.strictPastCollisionOrderedPairs
  rw [List.map_ofFn, List.map_ofFn, List.map_ofFn,
    List.ofFn_congr (conjugacy.section5_strictPastCollisionCount_eq source target)]
  apply congrArg List.ofFn
  funext index
  apply Subtype.ext
  have same := conjugacy.section5_strictPastCollisionOrderedPair_map source target
    (Fin.cast (conjugacy.section5_strictPastCollisionCount_eq source target).symm index)
  simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
    distinctParticlePair, distinctLabelPairCongr_coe] using same

end
end Boltzmann.Molecule.TrajectoryConjugate

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Genuine physical history replay commutes with the actual data map.
The word covariance is derived above, not supplied as an extra premise.
The two trajectories are explicit coordinate copies, not identified flows. -/
theorem section5_actualHistoryReplaysTo_iso_iff
    {sourceData targetData : MoleculeData} (iso : MoleculeDataIso sourceData targetData)
    {sourceLabels : NormalizedLineLabeling sourceData.incidence}
    {targetLabels : NormalizedLineLabeling targetData.incidence}
    (compatible : iso.NormalizedLineLabelingCompatible sourceLabels targetLabels)
    {d : ℕ} {epsilon : ℝ} {query : ℝ≥0}
    {gamma : RawTrajectory d sourceData.incidence.lineCount}
    {delta : RawTrajectory d targetData.incidence.lineCount}
    (conjugacy : TrajectoryConjugate gamma delta iso.lineFinEquiv)
    (source : RegularTrajectoryOn epsilon gamma query)
    (target : RegularTrajectoryOn epsilon delta query)
    (completed : AtomSubmolecule sourceData) :
    target.Section5ReplaysTo targetLabels
        (completed.map iso.incidenceIso.atomEquiv.toEmbedding) ↔
      source.Section5ReplaysTo sourceLabels completed := by
  unfold RegularTrajectoryOn.Section5ReplaysTo
  rw [← conjugacy.section5DistinctCollisionWord_map source target]
  simpa only [Finset.map_empty] using
    Section5PrescribedAtomReplay.isoMap_iff iso compatible ∅ completed
      source.section5DistinctCollisionWord

end
end Boltzmann.Molecule

