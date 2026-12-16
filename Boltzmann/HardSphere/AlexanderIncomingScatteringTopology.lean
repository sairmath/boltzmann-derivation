module

public import Boltzmann.HardSphere.AlexanderNonsimultaneousScatteringMeasure

/-!
# The incoming raw scattering carrier and its closed ambient complement

The carrier is the literal strict-incoming part of the ordinary preimage of
the constructed nonsimultaneous quotient domain. It is open relative to the
CLOSED physical nonoverlap space, including its incoming collision boundary.
Its complement there therefore has a closed image in ambient phase space.
This is not a claim that the discontinuous incoming section is continuous.
Nullity and physical invariance are separate subsequent obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set

/-- Strict incoming orientation is an open condition on the full raw
configuration space: the forbidden active nonincoming locus is closed for
each of the finitely many ordered label pairs. -/
theorem isOpen_setOf_allActiveContactsStrictIncoming
    {d N : ℕ} (ε : ℝ) :
    IsOpen {Z : Boltzmann.Configuration d N | AllActiveContactsStrictIncoming ε Z} := by
  have description : {Z : Boltzmann.Configuration d N | AllActiveContactsStrictIncoming ε Z} =
      ⋂ i : Fin N, ⋂ j : Fin N,
        ({Z | ActiveContact ε Z i j} ∩ {Z | 0 ≤ contactNormalVelocityScalar Z i j})ᶜ := by
    ext Z
    simp only [AllActiveContactsStrictIncoming, mem_ofPred_eq, mem_iInter, mem_compl_iff,
      mem_inter_iff, not_and, not_le]
  rw [description]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  exact ((isClosed_setOf_activeContact ε i j).inter
    (isClosed_le continuous_const (continuous_contactNormalVelocityScalar i j))).isOpen_compl

/-- The actual ordinary representatives whose orientations are incoming
and whose genuine quotient class is in the constructed nonsimultaneous
scattering domain. Both conditions refer to the same literal phase. -/
def alexanderIncomingScatteringOrdinaryDomain
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) :
    Set (AlexanderOrdinaryConfiguration d N ε) :=
  {z | AllActiveContactsStrictIncoming ε z.1.1 ∧
    alexanderCollisionQuotientMk positive z ∈
      alexanderNonsimultaneousScatteringQuotientDomain positive}

/-- Openness retains all incoming collision representatives, not just
the strictly separated interior. The forward quotient projection is the
continuous map used here; no continuity of an inverse is assumed. -/
theorem isOpen_alexanderIncomingScatteringOrdinaryDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    IsOpen (alexanderIncomingScatteringOrdinaryDomain (d := d) (N := N) positive) := by
  exact ((isOpen_setOf_allActiveContactsStrictIncoming ε).preimage
    (continuous_subtype_val.comp continuous_subtype_val)).inter
      ((isOpen_alexanderNonsimultaneousScatteringQuotientDomain dimension positive).preimage
        (continuous_alexanderCollisionQuotientMk positive))

/-- The same raw carrier, viewed in the actual nonoverlap subtype. -/
def alexanderIncomingScatteringNonoverlapDomain
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) :
    Set (NonoverlapConfiguration d N ε) :=
  Subtype.val '' alexanderIncomingScatteringOrdinaryDomain (d := d) (N := N) positive

/-- Removing the ordinary-subtype wrapper preserves openness because
the ordinary locus is open in the physical nonoverlap space. -/
theorem isOpen_alexanderIncomingScatteringNonoverlapDomain
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    IsOpen (alexanderIncomingScatteringNonoverlapDomain (d := d) (N := N) positive) := by
  exact (isOpen_setOf_alexanderOrdinaryNonoverlap ε).isOpenEmbedding_subtypeVal.isOpenMap _
    (isOpen_alexanderIncomingScatteringOrdinaryDomain dimension positive)

/-- The explicit ambient exceptional set: the image of the complement
of the SAME incoming scattering carrier in the physical nonoverlap space.
Overlapping configurations are not silently added to this set. -/
def alexanderIncomingScatteringExceptionalSet
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) :
    Set (Boltzmann.Configuration d N) :=
  Subtype.val '' (alexanderIncomingScatteringNonoverlapDomain (d := d) (N := N) positive)ᶜ

/-- The displayed exceptional set is contained in the literal
nonoverlap carrier required by the original-flow consumer. -/
theorem alexanderIncomingScatteringExceptionalSet_subset_nonoverlap
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) :
    alexanderIncomingScatteringExceptionalSet (d := d) (N := N) positive ⊆
      Boltzmann.nonoverlapSet d N ε := by
  rintro Z ⟨z, _outside, rfl⟩
  exact z.2

/-- Closedness in AMBIENT Euclidean configuration space, not only in
the collision quotient. It uses the closed nonoverlap inclusion and the
proved relatively open incoming carrier. -/
theorem isClosed_alexanderIncomingScatteringExceptionalSet
    {d N : ℕ} {ε : ℝ} (dimension : 2 ≤ d) (positive : 0 < ε) :
    IsClosed (alexanderIncomingScatteringExceptionalSet (d := d) (N := N) positive) := by
  exact (Boltzmann.isClosed_nonoverlapSet d N ε).isClosedEmbedding_subtypeVal.isClosedMap _
    (isOpen_alexanderIncomingScatteringNonoverlapDomain dimension positive).isClosed_compl

/-- Exact membership in the EXISTING consumer's regular set, using
the literal ordinary inclusion and the genuine physical quotient map. -/
theorem mem_originalRegularSet_incomingScattering_iff
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) (Z : Boltzmann.Configuration d N) :
    Z ∈ originalRegularSet d N ε (alexanderIncomingScatteringExceptionalSet positive) ↔
      ∃ z : AlexanderOrdinaryConfiguration d N ε,
        z.1.1 = Z ∧ z ∈ alexanderIncomingScatteringOrdinaryDomain positive := by
  constructor
  · rintro ⟨physical, outside⟩
    have member : (⟨Z, physical⟩ : NonoverlapConfiguration d N ε) ∈
        alexanderIncomingScatteringNonoverlapDomain positive := by
      by_contra absent
      exact outside ⟨⟨Z, physical⟩, absent, rfl⟩
    obtain ⟨z, good, equal⟩ := member
    exact ⟨z, congrArg Subtype.val equal, good⟩
  · rintro ⟨z, rfl, good⟩
    refine ⟨z.1.2, ?_⟩
    rintro ⟨w, outside, equal⟩
    have same : w = z.1 := Subtype.ext equal
    apply outside
    exact ⟨z, good, same.symm⟩

/-- Set-level identity with the existing raw regular carrier. It is
an actual image equality, not an almost-everywhere replacement. -/
theorem originalRegularSet_incomingScattering_eq_image
    {d N : ℕ} {ε : ℝ} (positive : 0 < ε) :
    originalRegularSet d N ε (alexanderIncomingScatteringExceptionalSet positive) =
      (fun z : AlexanderOrdinaryConfiguration d N ε => z.1.1) ''
        alexanderIncomingScatteringOrdinaryDomain positive := by
  ext Z
  rw [mem_originalRegularSet_incomingScattering_iff positive]
  exact ⟨fun ⟨z, equal, member⟩ => ⟨z, member, equal⟩,
    fun ⟨z, member, equal⟩ => ⟨z, equal, member⟩⟩

end Boltzmann.HardSphere
