module

public import Boltzmann.HardSphere.Section15CanonicalExtendedWord
public import Boltzmann.Molecule.Section15CausalWordHistoryCongruence
public import Boltzmann.Molecule.ActualOpenGapHeadTimeMatching
public import Boltzmann.Molecule.ActualOpenGapTerminalWord

/-!
# Actual unordered identity of a matched E-word event

Source: Definitions 3.7 and 4.1 and Appendix A of arXiv:2408.07818v3.
A candidate strict contact at the matched actual event time is a genuine
E collision. Exactly two velocity discontinuities identify its unordered
pair with the SAME canonical original event; its own collision update
has the actual outgoing limit. Opposite ordered witnesses are retained.

The second lemma is independent of the governing rule: uniqueness of
the actual outgoing limit transfers an explicitly supplied post-collision
pre-collision exclusion to the original affine chart. Neither boundary
genericity nor finiteness is asserted for arbitrary trajectories.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Filter Set
open scoped NNReal Topology

noncomputable section

/-- A matched candidate E head is the SAME unordered actual event, and
its OWN full two-line update is the real outgoing phase. -/
theorem ExtendedDynamicsCertificate.section15_extended_matchedHead_update
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M) {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (index : Fin regular.strictPastCollisionCount)
    (phases : Definition73LinePhaseConfiguration d M)
    (reader : ∀ line,
      certificate.trajectory (regular.strictPastCollisionTime index) (labels line) =
        Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ) (phases line))
    (head : {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (member : (phases head.1.1, phases head.1.2) ∈ definition73StrictIncomingContactDomain epsilon)
    (selected : definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2) =
      (regular.strictPastCollisionTime index : ℝ)) :
    Sym2.mk head.1.1 head.1.2 =
        Sym2.mk (regular.strictPastCollisionLinePair labels index).1.1
          (regular.strictPastCollisionLinePair labels index).1.2 ∧
      Tendsto certificate.trajectory
        (𝓝[Ioi (regular.strictPastCollisionTime index)] (regular.strictPastCollisionTime index))
        (𝓝 (fun particle => Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ)
          (definition73ActualCollisionBranch certificate.diameter_positive
            head.1.1 head.1.2 head.2 phases (labels.symm particle)))) := by
  have contact := definition73ActualCollisionContactTime_spec epsilon
    (z := (phases head.1.1, phases head.1.2)) member
  rw [selected] at contact
  have physical : PrecollisionalAt epsilon certificate.trajectory
      (regular.strictPastCollisionTime index) (labels head.1.1) (labels head.1.2)
      (definition73ContactNormal epsilon
        ((regular.strictPastCollisionTime index : ℝ), (phases head.1.1, phases head.1.2))) := by
    refine ⟨labels.injective.ne head.2, ?_⟩
    rw [reader head.1.1, reader head.1.2]
    exact precollisionalAtNormal_freeTransport_of_strictIncomingContact
      certificate.diameter_positive (phases head.1.1, phases head.1.2)
      (regular.strictPastCollisionTime index : ℝ) contact.1 contact.2
  obtain ⟨normal, collision⟩ :=
    (certificate.exists_collisionAtPair_iff_precollisional
      (regular.strictPastCollisionTime index) physical.1).mpr ⟨_, physical⟩
  obtain ⟨actualNormal, actualCollision⟩ := regular.strictPastCollisionLinePair_collision labels index
  refine ⟨?_, ?_⟩
  · apply Sym2.map.injective (f := labels) labels.injective
    simp only [Sym2.map_mk]
    exact Sym2.eq_iff.mpr (collision.eq_or_swap actualCollision)
  · have outgoing := (actualCollision_selectedTime_and_twoLineUpdate_rightGerm
      certificate.diameter_positive certificate.admissible labels phases collision reader).2.2
    apply tendsto_pi_nhds.mpr
    intro particle
    simpa only [labels.apply_symm_apply, definition73ActualCollisionBranch_apply] using
      (tendsto_pi_nhds.mp outgoing) (labels.symm particle)

/-- A genuine outgoing limit and the explicit physical post-collision
exclusion rule out a new affine strict contact at that lower clock. -/
theorem AdmissibleTrajectory.section15_noLowerContact_of_outgoing
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d M.lineCount}
    (admissible : AdmissibleTrajectory epsilon gamma) (he : 0 < epsilon)
    (labels : NormalizedLineLabeling M) {time : ℝ≥0}
    (event : CollisionAt epsilon gamma time)
    (phases : Definition73LinePhaseConfiguration d M)
    (outgoing : Tendsto gamma (𝓝[Ioi time] time)
      (𝓝 (fun particle => Kinetic.freeTransport (time : ℝ) (phases (labels.symm particle)))))
    (noPost : ∀ (first second : Fin M.lineCount) (normal : Velocity d),
      CollisionAtPair epsilon gamma time first second normal →
      ∀ (left right : Fin M.lineCount), left ≠ right → ∀ candidateNormal : Velocity d,
        ¬ PrecollisionalAtNormal epsilon
          (configurationCollisionUpdate (gamma time) first second normal left)
          (configurationCollisionUpdate (gamma time) first second normal right) candidateNormal) :
    ∀ left right : M.Line, left ≠ right →
      ¬ ((time : ℝ) ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          (time : ℝ) • ((phases left).2 - (phases right).2)‖ = epsilon) := by
  obtain ⟨first, second, normal, collision⟩ := event
  have actual := tendsto_nhds_unique outgoing
    (admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair collision)
  have reader (line : M.Line) : Kinetic.freeTransport (time : ℝ) (phases line) =
      configurationCollisionUpdate (gamma time) first second normal (labels line) := by
    simpa only [labels.symm_apply_apply] using congrFun actual (labels line)
  intro left right different contact
  have physical := precollisionalAtNormal_freeTransport_of_strictIncomingContact
    he (phases left, phases right) (time : ℝ) contact.1 contact.2
  rw [reader left, reader right] at physical
  exact noPost first second normal collision (labels left) (labels right)
    (labels.injective.ne different) _ physical

end
end Boltzmann.HardSphere
