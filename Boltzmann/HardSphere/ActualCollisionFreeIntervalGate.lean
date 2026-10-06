module

public import Boltzmann.HardSphere.ExtendedCollisionFreeIntervalReader
public import Boltzmann.HardSphere.ExtendedReductionFrontierContactExclusion
public import Boltzmann.Molecule.ActualCollisionOpenGapGate

/-!
# Actual E collision-free intervals produce the genuine all-pair gap gate

Locked source: arXiv:2408.07818v3, Definitions 3.7 and 4.1,
Remark 4.2 and Appendix A, printed pages 27, 35 and 186--188.
For an actual E-certificate, any strict affine contact on a genuinely
collision-free open interval would be a physical pre-collision and hence
an actual collision. Thus the existing all-pair open-gap gate follows
from an exact interval reader, without a molecule reduction.

A second theorem DERIVES that reader from the actual full outgoing limit
and the certificate's integrated free-flight law. The right endpoint is
included in the reader with its incoming value; only the open interval
enters the gap gate. The physical labeling is an explicit bijection, and
all complementary particles are retained. The outgoing-limit premise is
a pointwise helper interface, not a new genericity or existence axiom.

No separation, finite-count, associated-reduction or Alexander input is
used. These are the interval components of a later finite-history word
constructor, not a complete word construction or converse realization.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate

open Boltzmann.Molecule Filter Set
open scoped NNReal Topology

noncomputable section

/-- A genuine collision-free physical interval and its exact affine reader
force the original all-pair strict-contact open-gap gate. -/
theorem actualOpenGapGate_of_collisionFreeInterval_reader
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73LinePhaseConfiguration d M)
    {a b : ℝ≥0}
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (reader : ∀ query ∈ Ioo a b, ∀ line,
      certificate.trajectory query (labels line) =
        Kinetic.freeTransport (query : ℝ) (phases line)) :
    definition73ActualCollisionOpenGapGate epsilon (a : ℝ) (b : ℝ) phases := by
  rw [definition73ActualCollisionOpenGapGate_iff_no_strictContact]
  intro first second different time lower upper contact
  let query : ℝ≥0 := ⟨time, a.coe_nonneg.trans lower.le⟩
  have inside : query ∈ Ioo a b := ⟨NNReal.coe_lt_coe.mp lower, NNReal.coe_lt_coe.mp upper⟩
  have physical : PrecollisionalAt epsilon certificate.trajectory query
      (labels first) (labels second)
      (definition73ContactNormal epsilon (time, (phases first, phases second))) := by
    refine ⟨fun equal => different (labels.injective equal), ?_⟩
    rw [reader query inside first, reader query inside second]
    exact precollisionalAtNormal_freeTransport_of_strictIncomingContact
      certificate.diameter_positive (phases first, phases second) time contact.1 contact.2
  have event : CollisionAt epsilon certificate.trajectory query :=
    (certificate.collisionAt_iff_exists_precollisional query).mpr
      ⟨labels first, labels second, _, physical⟩
  exact Set.disjoint_left.mp interval.2 inside event

/-- The actual full outgoing limit DERIVES the complete interval reader
and its all-pair gate. The endpoint b retains its incoming phase. -/
theorem actualOpenGapGate_and_reader_of_outgoing
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M)
    (phases : Definition73LinePhaseConfiguration d M)
    {a b : ℝ≥0}
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (outgoingLimit : Tendsto certificate.trajectory (𝓝[Ioi a] a)
      (𝓝 (fun particle => Kinetic.freeTransport (a : ℝ) (phases (labels.symm particle))))) :
    (∀ query ∈ Ioc a b, ∀ line,
      certificate.trajectory query (labels line) =
        Kinetic.freeTransport (query : ℝ) (phases line)) ∧
      definition73ActualCollisionOpenGapGate epsilon (a : ℝ) (b : ℝ) phases := by
  have reader : ∀ query ∈ Ioc a b, ∀ line,
      certificate.trajectory query (labels line) =
        Kinetic.freeTransport (query : ℝ) (phases line) := by
    intro query inside line
    have full := certificate.eq_freeTransport_of_collisionFreeInterval_of_outgoing
      interval outgoingLimit inside
    rw [full]
    simp only [labels.symm_apply_apply, ← Kinetic.freeTransport_add, sub_add_cancel]
  refine ⟨reader, certificate.actualOpenGapGate_of_collisionFreeInterval_reader
    labels phases interval ?_⟩
  intro query inside line
  exact reader query ⟨inside.1, inside.2.le⟩ line

end

end Boltzmann.HardSphere.ExtendedDynamicsCertificate
