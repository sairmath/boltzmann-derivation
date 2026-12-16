module

public import Boltzmann.HardSphere.AlexanderOrdinaryIncomingEquiv
public import Boltzmann.HardSphere.AlexanderRealTimeQuotientContinuity

/-!
# The actual invariant original flow on its genuine quotient image

The past-complete carrier consists of actual incoming configurations. It is
not replaced by the whole ordinary quotient or assumed invariant under each
instantaneous reflection. Instead its literal canonical projection has an
image in the already defined quotient. Strict-incoming uniqueness makes that
projection injective, producing a genuine equivalence with its image.

Conjugation transfers the proved original real-time group to that same image.
Its orbits are the projections of the actual original trajectories and are
continuous in the quotient-image subtype topology. No initial-data
continuity, homeomorphism with a Euclidean incoming slice, smooth atlas,
residual good set, or nonsimultaneity certificate is asserted or assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open scoped NNReal Topology

/-- Every point of the actual past-complete carrier is a strictly incoming
ordinary configuration. Both properties follow from its actual original
future at time zero, including when that zero is a collision. -/
def alexanderInvariantCoreIncomingConfiguration
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Z : alexanderOriginalInvariantCarrier d N ε) :
    AlexanderIncomingOrdinaryConfiguration d N ε := by
  let original := alexanderOriginalTrajectory_spec Z.property.1
  refine ⟨⟨⟨Z, originalDynamicsExistsDomain_subset_nonoverlap Z.property.1⟩, ?_⟩, ?_⟩
  · simpa only [original.initial] using
      original.alexanderOrdinaryCollisionState_of_original hε 0
  · simpa only [original.initial] using original.allActiveContactsStrictIncoming hε 0

/-- The incoming lift keeps the literal labeled configuration unchanged. -/
theorem coe_alexanderInvariantCoreIncomingConfiguration
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Z : alexanderOriginalInvariantCarrier d N ε) :
    (alexanderInvariantCoreIncomingConfiguration hε Z).1.1.1 =
      (Z : Boltzmann.Configuration d N) := rfl

/-- Project the actual invariant carrier by the existing ordinary elastic
gluing map, with no alternative equivalence relation or clock. -/
def alexanderInvariantCoreQuotientProjection
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Z : alexanderOriginalInvariantCarrier d N ε) :
    AlexanderCollisionQuotient d N ε hε :=
  alexanderCollisionQuotientMk hε (alexanderInvariantCoreIncomingConfiguration hε Z).1

/-- Canonical projection is injective on this actual incoming carrier.
The proof uses genuine incoming representative uniqueness, not cardinalities. -/
theorem injective_alexanderInvariantCoreQuotientProjection
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (alexanderInvariantCoreQuotientProjection (d := d) (N := N) hε) := by
  intro Z W equal
  have incomingEqual : alexanderInvariantCoreIncomingConfiguration hε Z =
      alexanderInvariantCoreIncomingConfiguration hε W :=
    (alexanderIncomingOrdinaryEquivQuotient hε).injective equal
  apply Subtype.ext
  exact congrArg (fun X : AlexanderIncomingOrdinaryConfiguration d N ε => X.1.1.1)
    incomingEqual

/-- The precise quotient carrier: the image of actual past-complete
incoming configurations under the genuine canonical projection. No claim
that every ordinary quotient point belongs to this image is inserted. -/
def alexanderOriginalInvariantQuotientCarrier (d N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Set (AlexanderCollisionQuotient d N ε hε) :=
  Set.range (alexanderInvariantCoreQuotientProjection (d := d) (N := N) hε)

/-- The actual projection is a set equivalence onto its own genuine image. -/
def alexanderInvariantCoreEquivQuotientImage
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    alexanderOriginalInvariantCarrier d N ε ≃
      alexanderOriginalInvariantQuotientCarrier d N hε :=
  Equiv.ofInjective (alexanderInvariantCoreQuotientProjection hε)
    (injective_alexanderInvariantCoreQuotientProjection hε)

/-- The image equivalence has exactly the existing quotient projection as
its underlying value. Its inverse was justified by actual injectivity. -/
theorem coe_alexanderInvariantCoreEquivQuotientImage_apply
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (Z : alexanderOriginalInvariantCarrier d N ε) :
    (alexanderInvariantCoreEquivQuotientImage hε Z :
      AlexanderCollisionQuotient d N ε hε) =
        alexanderInvariantCoreQuotientProjection hε Z := rfl

/-- The actual real-time group on the precise invariant quotient image,
obtained by conjugating the already proved physical core equivalence. -/
def alexanderInvariantQuotientRealTimeEquiv
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    alexanderOriginalInvariantQuotientCarrier d N hε ≃
      alexanderOriginalInvariantQuotientCarrier d N hε :=
  (alexanderInvariantCoreEquivQuotientImage hε).symm.trans
    ((alexanderOriginalRealTimeEquiv hε t).trans
      (alexanderInvariantCoreEquivQuotientImage hε))

/-- The quotient-image physical group has the exact zero identity. -/
theorem alexanderInvariantQuotientRealTimeEquiv_zero
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    alexanderInvariantQuotientRealTimeEquiv (d := d) (N := N) hε 0 =
      Equiv.refl (alexanderOriginalInvariantQuotientCarrier d N hε) := by
  ext q
  simp only [alexanderInvariantQuotientRealTimeEquiv, alexanderOriginalRealTimeEquiv_zero,
    Equiv.trans_apply, Equiv.refl_apply, Equiv.apply_symm_apply]

/-- Composition on the genuine quotient image has the same chronological
order as the actual original flow: first `s`, then `t`. -/
theorem alexanderInvariantQuotientRealTimeEquiv_add
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (s t : ℝ) :
    alexanderInvariantQuotientRealTimeEquiv (d := d) (N := N) hε (s + t) =
      (alexanderInvariantQuotientRealTimeEquiv hε s).trans
        (alexanderInvariantQuotientRealTimeEquiv hε t) := by
  ext q
  simp only [alexanderInvariantQuotientRealTimeEquiv, alexanderOriginalRealTimeEquiv_add,
    Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Negative time is the actual inverse on this same quotient-image carrier. -/
theorem alexanderInvariantQuotientRealTimeEquiv_neg
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    alexanderInvariantQuotientRealTimeEquiv (d := d) (N := N) hε (-t) =
      (alexanderInvariantQuotientRealTimeEquiv hε t).symm := by
  apply Equiv.ext
  intro q
  exact congrArg
    (fun e : Equiv.Perm (alexanderOriginalInvariantCarrier d N ε) =>
      alexanderInvariantCoreEquivQuotientImage hε
        (e ((alexanderInvariantCoreEquivQuotientImage hε).symm q)))
    (alexanderOriginalRealTimeEquiv_neg hε t)

/-- The conjugated quotient-image action agrees pointwise with the actual
core action followed by the genuine projection equivalence. -/
theorem alexanderInvariantQuotientRealTimeEquiv_apply_coreEquiv
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (Z : alexanderOriginalInvariantCarrier d N ε) :
    alexanderInvariantQuotientRealTimeEquiv hε t
        (alexanderInvariantCoreEquivQuotientImage hε Z) =
      alexanderInvariantCoreEquivQuotientImage hε (alexanderOriginalRealTimeEquiv hε t Z) := by
  simp only [alexanderInvariantQuotientRealTimeEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply]

/-- An orbit value is exactly the ordinary quotient projection of the
literal original real-time phase path. Incoming collision values and all
simultaneous disjoint contacts are preserved by the same projection. -/
theorem coe_alexanderInvariantQuotientRealTimeEquiv_physicalValue
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℝ)
    (Z : alexanderOriginalInvariantCarrier d N ε) :
    (alexanderInvariantQuotientRealTimeEquiv hε t
        (alexanderInvariantCoreEquivQuotientImage hε Z) :
          AlexanderCollisionQuotient d N ε hε) =
      (alexanderOriginalRealTimeTrajectory_spec hε Z).alexanderCollisionQuotientTrajectory hε t := by
  rw [alexanderInvariantQuotientRealTimeEquiv_apply_coreEquiv,
    coe_alexanderInvariantCoreEquivQuotientImage_apply]
  apply congrArg (alexanderCollisionQuotientMk hε)
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- Every actual quotient-image orbit is continuous in its genuine
subspace topology. This is continuity in physical time, not continuity
of the group action as a function of initial data. -/
theorem continuous_alexanderInvariantQuotientRealTimeEquiv_orbit
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (q : alexanderOriginalInvariantQuotientCarrier d N hε) :
    Continuous (fun t : ℝ => alexanderInvariantQuotientRealTimeEquiv hε t q) := by
  let Z := (alexanderInvariantCoreEquivQuotientImage hε).symm q
  have represented : alexanderInvariantCoreEquivQuotientImage hε Z = q :=
    (alexanderInvariantCoreEquivQuotientImage hε).apply_symm_apply q
  have values : (fun t : ℝ =>
      (alexanderInvariantQuotientRealTimeEquiv hε t q :
        AlexanderCollisionQuotient d N ε hε)) =
      (alexanderOriginalRealTimeTrajectory_spec hε Z).alexanderCollisionQuotientTrajectory hε := by
    funext t
    calc
      (alexanderInvariantQuotientRealTimeEquiv hε t q :
          AlexanderCollisionQuotient d N ε hε) =
        (alexanderInvariantQuotientRealTimeEquiv hε t
          (alexanderInvariantCoreEquivQuotientImage hε Z) :
            AlexanderCollisionQuotient d N ε hε) := by rw [represented]
      _ = _ := coe_alexanderInvariantQuotientRealTimeEquiv_physicalValue hε t Z
  have ambient : Continuous (fun t : ℝ =>
      (alexanderInvariantQuotientRealTimeEquiv hε t q :
        AlexanderCollisionQuotient d N ε hε)) := by
    rw [values]
    exact (alexanderOriginalRealTimeTrajectory_spec hε Z).continuous_alexanderCollisionQuotientTrajectory hε
  exact ambient.subtype_mk (fun t => (alexanderInvariantQuotientRealTimeEquiv hε t q).property)

end Boltzmann.HardSphere
