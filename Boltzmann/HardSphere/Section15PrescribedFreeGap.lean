module

public import Boltzmann.HardSphere.Section15CausalFreeGap
public import Boltzmann.Molecule.Section15PrescribedHistoryGoverning

/-!
# The computed prescribed rule on an actual collision-free interval

Source: arXiv:2408.07818v3, Definitions 3.7, 3.15 and 3.17, and
Appendix A. Reuse the existing exact strict-word invariance theorem;
the prescribed matcher, including its failure value, therefore stays
constant across every actual free gap. The original certificate excludes
physical pre-collisions of precisely the enabled pairs. The integrated
free-flight law supplies the affine reader from the actual outgoing limit.

No cap-based rule is identified with the prescribed rule. Endpoints may
be collisions; only the open gap excludes contact. Regularity and the
outgoing limit belong to the supplied actual trajectory, with no AE
specialization or assumed whole-flow realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule Filter Set
open scoped NNReal Topology
noncomputable section

/-- The Boolean guard agrees across a free gap because the literal words
agree, not because the two moving physical histories are equal. -/
theorem section15PrescribedHistoryGoverning_eq_on_free_gap
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d data.incidence.lineCount} {a b : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma b)
    (interval : CollisionFreeInterval epsilon gamma a b)
    (labels : NormalizedLineLabeling data.incidence)
    {first second : ℝ≥0} (firstIn : first ∈ Ioc a b) (secondIn : second ∈ Ioc a b)
    (pair : DistinctParticlePair data.incidence.lineCount) :
    section15PrescribedHistoryGoverning labels first
        (admissibleHistoryOfTrajectory gamma regular.admissible first) pair =
      section15PrescribedHistoryGoverning labels second
        (admissibleHistoryOfTrajectory gamma regular.admissible second) pair := by
  apply Bool.eq_iff_iff.mpr
  rw [section15PrescribedHistoryGoverning_regular_iff labels
      (regular.mono firstIn.2) _ rfl,
    section15PrescribedHistoryGoverning_regular_iff labels (regular.mono secondIn.2) _ rfl]
  have words := regular.section15_strictHistory_eq_on_free_gap interval firstIn secondIn
  simp only [RegularTrajectoryOn.section15PrescribedPhysicalWord, words]

/-- An enabled pair has no physical pre-collision at an unlisted time.
The gate is read on the unchanged actual word at the right endpoint. -/
theorem ModifiedDynamicsCertificate.section15_prescribed_no_precollision_in_gap
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {initial : Configuration d data.incidence.lineCount}
    (labels : NormalizedLineLabeling data.incidence)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15PrescribedHistoryGoverning labels) initial)
    {a b : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory b)
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (first second : Fin data.incidence.lineCount) (different : first ≠ second)
    (gate : (section15PrescribedHistoryGoverning labels b (certificate.history b)
        (distinctParticlePair first second different) = true))
    {query : ℝ≥0} (inside : query ∈ Ioo a b) (normal : Velocity d) :
    ¬ PrecollisionalAt epsilon certificate.trajectory query first second normal := by
  intro precollision
  have enabled : section15PrescribedHistoryGoverning labels query
      (certificate.history query) (distinctParticlePair first second different) = true := by
    exact (section15PrescribedHistoryGoverning_eq_on_free_gap regular interval labels
      (show query ∈ Ioc a b from ⟨inside.1, inside.2.le⟩)
      (show b ∈ Ioc a b from ⟨interval.1, le_rfl⟩)
      (distinctParticlePair first second different)).trans gate
  obtain ⟨actualNormal, collision⟩ :=
    (certificate.exists_collisionAtPair_iff query different).mpr
      ⟨⟨normal, precollision⟩, enabled⟩
  exact Set.disjoint_left.mp interval.2 inside ⟨first, second, actualNormal, collision⟩

/-- Exact physical affine readers exclude every STRICT radius contact of
an enabled pair, retaining the original real clock and all phase coordinates. -/
theorem ModifiedDynamicsCertificate.section15_prescribed_no_strictContact_of_gap_reader
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {initial : Configuration d data.incidence.lineCount}
    (labels : NormalizedLineLabeling data.incidence)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15PrescribedHistoryGoverning labels) initial)
    {a b : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory b)
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (phases : Configuration d data.incidence.lineCount)
    (reader : ∀ query ∈ Ioo a b, ∀ particle,
      certificate.trajectory query particle = Kinetic.freeTransport (query : ℝ) (phases particle))
    (first second : Fin data.incidence.lineCount) (different : first ≠ second)
    (gate : (section15PrescribedHistoryGoverning labels b (certificate.history b)
        (distinctParticlePair first second different) = true))
    (time : ℝ) (lower : (a : ℝ) < time) (upper : time < (b : ℝ)) :
    ¬ (time ∈ definition73IncomingTimes
        ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2) ∧
      ‖(phases first).1 - (phases second).1 +
        time • ((phases first).2 - (phases second).2)‖ = epsilon) := by
  intro contact
  let query : ℝ≥0 := ⟨time, a.coe_nonneg.trans lower.le⟩
  have inside : query ∈ Ioo a b := ⟨NNReal.coe_lt_coe.mp lower, NNReal.coe_lt_coe.mp upper⟩
  apply certificate.section15_prescribed_no_precollision_in_gap labels regular interval
    first second different gate inside
    (definition73ContactNormal epsilon (time, (phases first, phases second)))
  refine ⟨different, ?_⟩
  rw [reader query inside first, reader query inside second]
  exact precollisionalAtNormal_freeTransport_of_strictIncomingContact
    certificate.diameter_positive (phases first, phases second) time contact.1 contact.2

/-- The existing integrated free-flight theorem DERIVES the interval
reader from a genuine outgoing limit. No affine agreement is assumed. -/
theorem ModifiedDynamicsCertificate.section15_prescribed_gap_reader_and_no_strictContact
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} {initial : Configuration d data.incidence.lineCount}
    (labels : NormalizedLineLabeling data.incidence)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15PrescribedHistoryGoverning labels) initial)
    {a b : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory b)
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (phases : Configuration d data.incidence.lineCount)
    (outgoingLimit : Tendsto certificate.trajectory (𝓝[Ioi a] a)
      (𝓝 (fun particle => Kinetic.freeTransport (a : ℝ) (phases particle)))) :
    (∀ query ∈ Ioc a b, ∀ particle,
      certificate.trajectory query particle = Kinetic.freeTransport (query : ℝ) (phases particle)) ∧
    (∀ first second : Fin data.incidence.lineCount, ∀ different : first ≠ second,
      (section15PrescribedHistoryGoverning labels b (certificate.history b)
        (distinctParticlePair first second different) = true) →
      ∀ time : ℝ, (a : ℝ) < time → time < (b : ℝ) →
        ¬ (time ∈ definition73IncomingTimes
            ((phases first).1 - (phases second).1) ((phases first).2 - (phases second).2) ∧
          ‖(phases first).1 - (phases second).1 +
            time • ((phases first).2 - (phases second).2)‖ = epsilon)) := by
  have reader : ∀ query ∈ Ioc a b, ∀ particle,
      certificate.trajectory query particle = Kinetic.freeTransport (query : ℝ) (phases particle) := by
    intro query inside particle
    rw [certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing
      interval outgoingLimit inside]
    dsimp only
    rw [← Kinetic.freeTransport_add, sub_add_cancel]
  refine ⟨reader, ?_⟩
  intro first second different gate time lower upper
  exact certificate.section15_prescribed_no_strictContact_of_gap_reader labels
    regular interval phases (fun query inside => reader query ⟨inside.1, inside.2.le⟩)
    first second different gate time lower upper

end
end Boltzmann.HardSphere
