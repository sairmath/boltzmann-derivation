module

public import Boltzmann.HardSphere.CanonicalCollisionEventPhaseTransitions
public import Boltzmann.Molecule.Section15CausalLineWordLabels

/-!
# Exact prefixes of the actual canonical causal collision word

Source: arXiv:2408.07818v3, Definitions 3.7, 3.15 and 4.3,
printed pages 27, 29--30 and 35. The existing canonical line word is
identified with the inverse-label map of the SAME chronological physical
word. Its prefixes and next letters are literal original event positions.
The certificate's already proved physical pre-event gate then proves
that this actual next line pair is enabled on its exact preceding word.

No arbitrary word, graph isomorphism, cap invariant, phase alignment or
trajectory realization is supplied as a new hypothesis. Zero-time events
and repeated physical pairs are retained. These are local carrier facts
for the actual causal-word coverage proof, not that complete proof itself.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

namespace RegularTrajectoryOn

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
  {gamma : RawTrajectory d M.lineCount} {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon gamma query) (labels : NormalizedLineLabeling M)

/-- The already defined canonical line word is exactly the inverse-label
image of its original physical word, without another choice of events. -/
theorem section15_canonicalWord_eq_physicalLines :
    regular.strictPastCanonicalCollisionLineWord labels =
      section15PhysicalWordLines labels regular.strictPastCollisionOrderedPairs := by
  unfold strictPastCanonicalCollisionLineWord section15PhysicalWordLines strictPastCollisionOrderedPairs
  rw [List.map_ofFn]
  rfl

/-- Applying the SAME physical labeling recovers the original actual word. -/
theorem section15_canonicalWord_labels_eq :
    section15LineWordLabels labels (regular.strictPastCanonicalCollisionLineWord labels) =
      regular.strictPastCollisionOrderedPairs := by
  rw [regular.section15_canonicalWord_eq_physicalLines labels,
    section15LineWordLabels_physicalWordLines]

/-- The literal preceding line prefix equals the actual strict history
queried at this event, with no terminal event inserted. -/
theorem section15_canonicalWord_prefix_at_event
    (index : Fin regular.strictPastCollisionCount) :
    (regular.strictPastCanonicalCollisionLineWord labels).take index.val =
      section15PhysicalWordLines labels
        (regular.mono (regular.strictPastCollisionTime_spec index).2.le).strictPastCollisionOrderedPairs := by
  rw [regular.section15_strictHistory_at_event_eq_take index,
    regular.section15_canonicalWord_eq_physicalLines labels]
  simp only [section15PhysicalWordLines, List.map_take]

/-- Dropping the preceding actual events exposes the SAME next event. -/
theorem section15_canonicalWord_drop_event
    (index : Fin regular.strictPastCollisionCount) :
    (regular.strictPastCanonicalCollisionLineWord labels).drop index.val =
      regular.strictPastCollisionLinePair labels index ::
        (regular.strictPastCanonicalCollisionLineWord labels).drop (index.val + 1) := by
  have bound : index.val < (regular.strictPastCanonicalCollisionLineWord labels).length := by
    rw [regular.strictPastCanonicalCollisionLineWord_length labels]
    exact index.isLt
  rw [List.drop_eq_getElem_cons bound]
  congr 1
  exact (regular.strictPastCanonicalCollisionLineWord_get labels ⟨index.val, bound⟩).trans
    (congrArg (regular.strictPastCollisionLinePair labels) (Fin.ext rfl))

/-- The past for the recursive step appends this exact event once. -/
theorem section15_canonicalWord_take_succ_event
    (index : Fin regular.strictPastCollisionCount) :
    (regular.strictPastCanonicalCollisionLineWord labels).take (index.val + 1) =
      (regular.strictPastCanonicalCollisionLineWord labels).take index.val ++
        [regular.strictPastCollisionLinePair labels index] := by
  have bound : index.val < (regular.strictPastCanonicalCollisionLineWord labels).length := by
    rw [regular.strictPastCanonicalCollisionLineWord_length labels]
    exact index.isLt
  rw [List.take_succ_eq_append_getElem bound]
  congr 2
  exact (regular.strictPastCanonicalCollisionLineWord_get labels ⟨index.val, bound⟩).trans
    (congrArg (regular.strictPastCollisionLinePair labels) (Fin.ext rfl))

end RegularTrajectoryOn

/-- A real causal certificate enables this actual next line pair after
precisely its preceding original events; no enabling premise is supplied. -/
theorem ModifiedDynamicsCertificate.section15_canonicalEvent_enabled
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} {initial : Configuration d M.lineCount}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma) initial)
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (labels : NormalizedLineLabeling M) (index : Fin regular.strictPastCollisionCount) :
    section15LineWordPairEnabled reading Lambda Gamma
      ((regular.strictPastCanonicalCollisionLineWord labels).take index.val)
      (regular.strictPastCollisionLinePair labels index).1.1
      (regular.strictPastCollisionLinePair labels index).1.2 := by
  rw [regular.section15_canonicalWord_prefix_at_event labels index,
    section15LineWordPairEnabled_actual_iff labels]
  exact certificate.section15_causal_collision_gate reading Lambda Gamma
    (regular.mono (regular.strictPastCollisionTime_spec index).2.le)
    _ _ (labels.injective.ne (regular.strictPastCollisionLinePair labels index).2)
    (regular.strictPastCollisionLinePair_collision labels index)

end
end Boltzmann.HardSphere
