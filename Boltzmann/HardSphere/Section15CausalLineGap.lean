module

public import Boltzmann.HardSphere.Section15CausalFreeGap
public import Boltzmann.Molecule.Section15CausalLineWordLabels

/-!
# Actual causal free intervals in the unchanged original line coordinates

Source: arXiv:2408.07818v3, Definitions 3.15 and 4.3 and Appendix A,
printed pages 29, 35 and 187--188. The exact original labeling transports
the proved enabled-contact exclusion to the literal line-phase gate.
The past is the inverse-label image of the SAME actual strictly-past
collision word at the right endpoint, not an arbitrary graph with matching
counts. The outgoing version derives every affine reader on `(a,b]`.

These are pointwise conclusions for a supplied causal certificate and a
regular horizon. They do not construct a trajectory, assert an E gate,
certify exceptional initial data, or specialize an AE theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate

open Boltzmann.Molecule Filter Set
open scoped NNReal Topology

noncomputable section

/-- The literal line gate follows from the actual physical interval and
its reader through precisely the original particle-label equivalence. -/
theorem section15_causalLineGap_of_reader
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma) initial)
    (labels : NormalizedLineLabeling M)
    {a b : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory b)
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (phases : Definition73LinePhaseConfiguration d M)
    (reader : ∀ query ∈ Ioo a b, ∀ line,
      certificate.trajectory query (labels line) =
        Kinetic.freeTransport (query : ℝ) (phases line)) :
    section15CausalOpenGapGate reading Lambda Gamma
      (section15PhysicalWordLines labels regular.strictPastCollisionOrderedPairs)
      epsilon (a : ℝ) (b : ℝ) phases := by
  rw [section15CausalOpenGapGate_iff_no_strictContact]
  intro first second different enabled time lower upper
  have physicalReader : ∀ query ∈ Ioo a b, ∀ particle,
      certificate.trajectory query particle =
        Kinetic.freeTransport (query : ℝ) (phases (labels.symm particle)) := by
    intro query inside particle
    simpa only [labels.apply_symm_apply] using reader query inside (labels.symm particle)
  have excluded := certificate.section15_causal_no_strictContact_of_gap_reader
    reading Lambda Gamma regular interval (fun particle => phases (labels.symm particle))
    physicalReader (labels first) (labels second)
    (fun equal => different (labels.injective equal))
    ((section15LineWordPairEnabled_actual_iff labels regular reading Lambda Gamma first second).mp
      enabled) time lower upper
  simpa only [labels.symm_apply_apply] using excluded

/-- The actual outgoing limit derives the original line readers and
their cap-qualified open gap. The incoming right endpoint is retained. -/
theorem section15_causalLineGap_and_reader_of_outgoing
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (reading : Definition43ClusterSizeReading) (Lambda Gamma : ℕ)
    (certificate : ModifiedDynamicsCertificate epsilon
      (section15CausalHistoryGoverning reading Lambda Gamma) initial)
    (labels : NormalizedLineLabeling M)
    {a b : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory b)
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (phases : Definition73LinePhaseConfiguration d M)
    (outgoing : Tendsto certificate.trajectory (𝓝[Ioi a] a)
      (𝓝 (fun particle => Kinetic.freeTransport (a : ℝ) (phases (labels.symm particle))))) :
    (∀ query ∈ Ioc a b, ∀ line,
      certificate.trajectory query (labels line) =
        Kinetic.freeTransport (query : ℝ) (phases line)) ∧
    section15CausalOpenGapGate reading Lambda Gamma
      (section15PhysicalWordLines labels regular.strictPastCollisionOrderedPairs)
      epsilon (a : ℝ) (b : ℝ) phases := by
  have reader : ∀ query ∈ Ioc a b, ∀ line,
      certificate.trajectory query (labels line) =
        Kinetic.freeTransport (query : ℝ) (phases line) := by
    intro query inside line
    rw [certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing interval outgoing inside]
    simp only [labels.symm_apply_apply, ← Kinetic.freeTransport_add, sub_add_cancel]
  exact ⟨reader, certificate.section15_causalLineGap_of_reader reading Lambda Gamma labels
    regular interval phases (fun query inside => reader query ⟨inside.1, inside.2.le⟩)⟩

end

end Boltzmann.HardSphere.ModifiedDynamicsCertificate
