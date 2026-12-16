module

public import Boltzmann.HardSphere.Section4PrecollisionalRuleTransport
public import Boltzmann.HardSphere.Section5CausalReductionCollisionLaw
public import Boltzmann.Molecule.LabeledAssociatedTopologicalReduction

/-!
# Incoming replay agreement from the actual labeled source reduction

Source: Definitions 3.8, 3.15 and 3.17 and Remark 3.16, printed pages
28--30, arXiv:2408.07818v3. The same certified source trajectory supplies a
genuine labeled C-reduction. Its actual collision law determines the replay
gate on source pre-collisional histories; its finite collision-atom carrier
supplies source finiteness. Neither fact is an independent caller premise.

The existing source-only finite-history comparison then identifies the
incoming closed prefix of any same-initial finite replay certificate.
Initial and terminal collisions remain allowed. No outgoing terminal germ,
future extension, target reduction or support-indicator equality is inferred.
The labeled support remains a refinement of bare associated support; this
does not identify the original Footnote-6 prescription or prove full (5.15).
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule
open scoped NNReal

noncomputable section

private theorem lineParticleEquiv_eq
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {gamma : RawTrajectory d data.incidence.lineCount}
    {labels : NormalizedLineLabeling data.incidence}
    (actual : LabeledAssociatedTopologicalReduction data epsilon gamma tau labels) :
    actual.reduction.lineParticleEquiv = labels := by
  apply Equiv.ext
  intro line
  change (actual.reduction.segmentPieceEquiv
    (data.incidence.maximalOvSegmentOf
      (actual.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1)).1.particle =
    labels line
  simpa only [actual.reduction.moleculeWellFormed.lineEndWellFormed.lineOfEdge_bottomEndOf]
    using actual.matchesLabels
      (actual.reduction.moleculeWellFormed.lineEndWellFormed.bottomEndOf line).1

/-- The SAME actual labeled C-reduction derives source finiteness and local
gate agreement, hence the whole incoming prefix of any finite replay target.
Only target finiteness at the requested query remains a separate input. -/
theorem section5_prefixEquivalent_replay_of_labeledAssociatedReduction
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    {Pro : ModifiedGoverningProperty d data.incidence.lineCount epsilon}
    {initial : Configuration d data.incidence.lineCount}
    {labels : NormalizedLineLabeling data.incidence}
    (source : ModifiedDynamicsCertificate epsilon Pro initial)
    (actual : LabeledAssociatedTopologicalReduction data epsilon
      source.trajectory tau labels)
    (onlyC : data.IsCMolecule)
    (target : ModifiedDynamicsCertificate epsilon
      (section5CausalReplayGoverning labels) initial)
    (query : ℝ≥0)
    (within : query ≤ associatedTransportTime data tau)
    (targetFinite : (collisionTimesUpTo epsilon target.trajectory query).Finite) :
    TrajectoryPrefixEquivalent query source.trajectory target.trajectory := by
  apply source.prefixEquivalent_of_finiteCollisions_of_sourcePrecollisionalAgreement
    target rfl query
    (actual.reduction.section5_regularTrajectoryOn_of_admissible
      source.admissible query within).collisionTimesFinite targetFinite
  intro time before pair pre
  have replayLaw := actual.reduction.section5_causalReplayCollision_iff_of_admissible
    source.admissible (before.le.trans within) onlyC pair
  rw [lineParticleEquiv_eq actual] at replayLaw
  change ParticlePairCollisionAt epsilon source.trajectory time pair ↔
    ParticlePairPrecollisionalAt epsilon source.trajectory time pair ∧
      section5CausalReplayGoverning labels time (source.history time) pair = true at replayLaw
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro enabled
    exact (replayLaw.mp ((source.pairCollision_iff time pair).mpr ⟨pre, enabled⟩)).2
  · intro enabled
    exact ((source.pairCollision_iff time pair).mp (replayLaw.mpr ⟨pre, enabled⟩)).2

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
