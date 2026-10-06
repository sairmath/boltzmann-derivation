module

public import Boltzmann.HardSphere.GeneralProjectedStrictTimedWord

/-!
# Exact strict timed collision words of actual component projections

Locked source: arXiv:2408.07818v3, Definitions 3.7--3.8 and
3.15--3.17, including Footnote 6, and Definition 5.14.

The trajectory is the ACTUAL canonical component projection of a supplied
molecule-prescribed dynamics certificate. Its regularity on the query
horizon is derived from the ambient finite collision history and the
existing projection collision laws. No independent local regularity,
collision-word alignment, selected oracle agreement, or local flow is
supplied.

The existing strictPastCollisionEvent reader supplies each original real
event time and its unordered physical particle pair. The whole projected
list, mapped through the literal component particle embedding, equals the
ambient list FILTERED to pairs whose two endpoints lie in that embedding's
range. Strict ordering of the actual times upgrades exact membership to
list equality; repeated physical pairs remain separate timed entries.

A zero-time event is retained when strictly before the query. A query-time
event is excluded from BOTH words without any terminal noncollision
premise. Empty histories and empty component carriers are included. This
proves finite-event provenance, not a molecule-data isomorphism, an
independently evaluated reduction oracle, semantic restriction closure,
or a prescribed-flow factorization. The exact shared chronological-list
proof now lives with the general-prescription extension.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (z0 : Configuration d M.1.data.incidence.lineCount)
    (certificate : ModifiedDynamicsCertificate epsilon
      (moleculePrescribedGoverningProperty context ambientLabels) z0)
    (part : Option (Definition514SingleRoot M Hprev))
    (componentLabels : NormalizedLineLabeling
      (definition514ComponentPart M Hprev part).data.incidence)

/-- Ambient finite regular history gives finite regular history of the
ACTUAL component projection. Local admissibility and every local event's
ambient ancestry are derived from the existing physical projection laws. -/
theorem definition514ProjectedComponent_regularTrajectoryOn
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    RegularTrajectoryOn epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory) query := by
  refine ⟨definition514ProjectedComponentTrajectory_admissible M Hprev context
    ambientLabels z0 certificate part componentLabels, ?_⟩
  apply regular.collisionTimesFinite.subset
  intro time member
  change CollisionAt epsilon
      (definition514ProjectedComponentTrajectory M Hprev ambientLabels part
        componentLabels certificate.trajectory) time ∧ time ≤ query at member
  change CollisionAt epsilon certificate.trajectory time ∧ time ≤ query
  obtain ⟨⟨first, second, normal, localCollision⟩, before⟩ := member
  obtain ⟨ambientNormal, ambientCollision⟩ :=
    (definition514ProjectedComponentExistsCollisionAtPair_iff M Hprev context
      ambientLabels z0 certificate part componentLabels time first second
      localCollision.discontinuities.distinct).mp ⟨normal, localCollision⟩
  exact ⟨⟨_, _, ambientNormal, ambientCollision⟩, before⟩

/-- Exact chronological LIST equality, retaining the actual event times,
repeated unordered pairs and literal physical labels. The local history is
independently enumerated from the actual projected trajectory; it is NOT
defined by this ambient filter. No terminal collision exclusion is needed. -/
theorem definition514ProjectedComponent_strictTimedWord_eq_filter
    {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    (List.ofFn
        (definition514ProjectedComponent_regularTrajectoryOn M Hprev context
          ambientLabels z0 certificate part componentLabels regular
          ).strictPastCollisionEvent).map
        (fun event => (event.1,
          definition514MapComponentPairToAmbient M Hprev ambientLabels part
            componentLabels event.2)) =
      (List.ofFn regular.strictPastCollisionEvent).filter (fun event => decide
        (∀ particle ∈ event.2.1,
          particle ∈ Set.range (definition514ComponentIndexEmbedding M Hprev
            ambientLabels part componentLabels))) :=
  definition514ProjectedStrictTimedWord_eq_filter_of_regular M Hprev ambientLabels
    certificate part componentLabels regular
    (definition514ProjectedComponent_regularTrajectoryOn M Hprev context
      ambientLabels z0 certificate part componentLabels regular)

end

end Boltzmann.HardSphere
