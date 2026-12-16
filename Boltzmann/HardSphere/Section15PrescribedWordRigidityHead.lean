module

public import Boltzmann.HardSphere.Section15PrescribedCanonicalWord

/-!
# A prescribed matched head is the same actual unordered event

At a matched actual clock, the exact prescribed history gate turns the
candidate's strict contact into a real collision by the original certificate.
The actual two-particle discontinuity identifies its unordered pair and
supplies the candidate branch's complete outgoing limit. The outgoing free
reader and enabled gap are derived from that same limit. Lower-endpoint
contact exclusion remains an explicit physical boundary condition here.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule Filter Set
open scoped NNReal Topology
noncomputable section

variable {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
  {initial : Configuration d data.incidence.lineCount}
  (labels : NormalizedLineLabeling data.incidence)
  (certificate : ModifiedDynamicsCertificate epsilon
    (section15PrescribedHistoryGoverning labels) initial)
  {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- The actual full outgoing limit supplies both the original line reader
and the prescribed enabled-pair free gap, with the incoming endpoint kept. -/
theorem section15_prescribedLineGap_and_reader_of_outgoing
    {a b : ℝ≥0} (atEnd : RegularTrajectoryOn epsilon certificate.trajectory b)
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (phases : Definition73LinePhaseConfiguration d data.incidence)
    (outgoing : Tendsto certificate.trajectory (𝓝[Ioi a] a)
      (𝓝 (fun particle => Kinetic.freeTransport (a : ℝ) (phases (labels.symm particle))))) :
    (∀ time ∈ Ioc a b, ∀ line,
      certificate.trajectory time (labels line) =
        Kinetic.freeTransport (time : ℝ) (phases line)) ∧
    definition73HistoryWordOpenGap (section15PrescribedLineWordEnabled labels)
      (section15PhysicalWordLines labels atEnd.strictPastCollisionOrderedPairs)
      epsilon (a : ℝ) (b : ℝ) phases := by
  have reader : ∀ time ∈ Ioc a b, ∀ line,
      certificate.trajectory time (labels line) = Kinetic.freeTransport (time : ℝ) (phases line) := by
    intro time inside line
    rw [certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing interval outgoing inside]
    simp only [labels.symm_apply_apply, ← Kinetic.freeTransport_add, sub_add_cancel]
  exact ⟨reader, certificate.section15_prescribedLineGap_of_reader labels atEnd interval phases
    (fun time inside => reader time ⟨inside.1, inside.2.le⟩)⟩

/-- Matching the actual clock and the SAME prior gate turns this candidate
head into a genuine collision of the original certified trajectory. -/
theorem section15_prescribed_matchedHead_collision
    (index : Fin regular.strictPastCollisionCount)
    (phases : Definition73LinePhaseConfiguration d data.incidence)
    (reader : ∀ line,
      certificate.trajectory (regular.strictPastCollisionTime index) (labels line) =
        Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ) (phases line))
    (head : {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2})
    (enabled : section15PrescribedLineWordEnabled labels
      ((regular.strictPastCanonicalCollisionLineWord labels).take index.val) head.1.1 head.1.2)
    (member : (phases head.1.1, phases head.1.2) ∈ definition73StrictIncomingContactDomain epsilon)
    (selected : definition73ActualCollisionContactTime epsilon (phases head.1.1, phases head.1.2) =
      (regular.strictPastCollisionTime index : ℝ)) :
    ∃ normal : Velocity d,
      CollisionAtPair epsilon certificate.trajectory (regular.strictPastCollisionTime index)
        (labels head.1.1) (labels head.1.2) normal := by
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
  rw [regular.section15_canonicalWord_prefix_at_event labels index,
    section15PrescribedLineWordEnabled_actual_iff labels _ _ _ head.2] at enabled
  exact (certificate.exists_collisionAtPair_iff (regular.strictPastCollisionTime index) physical.1).mpr
    ⟨⟨_, physical⟩, enabled⟩

/-- The candidate pair may be reversed. Its unordered event identity and
its OWN actual branch's full outgoing limit are nevertheless both proved. -/
theorem section15_prescribed_matchedHead_update
    (index : Fin regular.strictPastCollisionCount)
    (phases : Definition73LinePhaseConfiguration d data.incidence)
    (reader : ∀ line,
      certificate.trajectory (regular.strictPastCollisionTime index) (labels line) =
        Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ) (phases line))
    (head : {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2})
    (enabled : section15PrescribedLineWordEnabled labels
      ((regular.strictPastCanonicalCollisionLineWord labels).take index.val) head.1.1 head.1.2)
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
  obtain ⟨normal, collision⟩ := certificate.section15_prescribed_matchedHead_collision labels regular index phases reader head enabled member selected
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

/-- The original explicit post-collision boundary condition excludes a
new strict contact at the lower endpoint of this actual outgoing gap. -/
theorem section15_prescribed_noLowerContact_of_outgoing
    (index : Fin regular.strictPastCollisionCount)
    (phases : Definition73LinePhaseConfiguration d data.incidence)
    (outgoing : Tendsto certificate.trajectory
      (𝓝[Ioi (regular.strictPastCollisionTime index)] (regular.strictPastCollisionTime index))
      (𝓝 (fun particle => Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ)
        (phases (labels.symm particle)))))
    (noPost : ∀ (first second : Fin data.incidence.lineCount) (normal : Velocity d),
      CollisionAtPair epsilon certificate.trajectory (regular.strictPastCollisionTime index)
        first second normal →
      ∀ (left right : Fin data.incidence.lineCount), left ≠ right → ∀ candidateNormal : Velocity d,
        ¬ PrecollisionalAtNormal epsilon
          (configurationCollisionUpdate (certificate.trajectory (regular.strictPastCollisionTime index))
            first second normal left)
          (configurationCollisionUpdate (certificate.trajectory (regular.strictPastCollisionTime index))
            first second normal right) candidateNormal) :
    ∀ left right : data.incidence.Line, left ≠ right →
      ¬ ((regular.strictPastCollisionTime index : ℝ) ∈ definition73IncomingTimes
          ((phases left).1 - (phases right).1) ((phases left).2 - (phases right).2) ∧
        ‖(phases left).1 - (phases right).1 +
          (regular.strictPastCollisionTime index : ℝ) •
            ((phases left).2 - (phases right).2)‖ = epsilon) := by
  obtain ⟨first, second, normal, collision⟩ := (regular.strictPastCollisionTime_spec index).1
  have actual := tendsto_nhds_unique outgoing
    (certificate.admissible.tendsto_configurationCollisionUpdate_of_collisionAtPair collision)
  have reader (line : data.incidence.Line) :
      Kinetic.freeTransport (regular.strictPastCollisionTime index : ℝ) (phases line) =
        configurationCollisionUpdate (certificate.trajectory (regular.strictPastCollisionTime index))
          first second normal (labels line) := by
    simpa only [labels.symm_apply_apply] using congrFun actual (labels line)
  intro left right different contact
  have physical := precollisionalAtNormal_freeTransport_of_strictIncomingContact
    certificate.diameter_positive (phases left, phases right)
    (regular.strictPastCollisionTime index : ℝ) contact.1 contact.2
  rw [reader left, reader right] at physical
  exact noPost first second normal collision (labels left) (labels right)
    (labels.injective.ne different) _ physical

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
