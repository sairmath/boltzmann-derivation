module

public import Boltzmann.HardSphere.AlexanderModifiedCollisionCrossing
public import Boltzmann.HardSphere.ExtendedDynamics
public import Boltzmann.HardSphere.AlexanderContactRegularity
public import Boltzmann.HardSphere.AlexanderSeparationContinuation
public import Boltzmann.HardSphere.AlexanderWellDefinedness

/-!
# Actual one-way separation for extended hard-sphere trajectories

Remark 4.2 and the proof of Proposition 4.5(2) use a geometric barrier:
after an unordered pair reaches distance at least the positive diameter,
it cannot enter the overlap region again. The local argument below uses
the actual outgoing affine germ and the oriented hard-sphere reflection.
Incoming values at a collision are not identified with outgoing values.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open scoped NNReal InnerProductSpace

/-- A contacting pair with nonnegative outgoing normal relative velocity
stays separated along its actual positive free flight. The oriented unit
normal and the exact contact equation are retained. -/
theorem contact_separation_along_freeTransport
    {d : ℕ} {ε : ℝ} (z w : Boltzmann.PhasePoint d)
    (ω : Boltzmann.Velocity d)
    (contact : ContactAtNormal ε z.1 w.1 ω)
    (outgoing : 0 ≤ collisionCoefficient z.2 w.2 ω)
    (u : ℝ) (hu : 0 ≤ u) :
    ε ≤ dist (Boltzmann.Kinetic.freeTransport u z).1
      (Boltzmann.Kinetic.freeTransport u w).1 := by
  have hr : (z.1 + u • z.2) - (w.1 + u • w.2) =
      ε • ω + u • (z.2 - w.2) := by
    rw [← contact.1]
    module
  have hb := real_inner_le_norm ((z.1 + u • z.2) - (w.1 + u • w.2)) ω
  rw [contact.2, mul_one] at hb
  have hinner : inner ℝ ((z.1 + u • z.2) - (w.1 + u • w.2)) ω =
      ε + u * collisionCoefficient z.2 w.2 ω := by
    rw [hr, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, contact.2]
    simp [collisionCoefficient]
  rw [hinner] at hb
  change ε ≤ ‖(z.1 + u • z.2) - (w.1 + u • w.2)‖
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hu outgoing)) hb

/-- At a genuine E-collision the same ordered pair has a separated right
germ. The sign reversal is deduced from the elastic update, not assumed
for an abstract branch. -/
theorem ExtendedDynamicsCertificate.exists_separated_right_interval_of_collision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (c : ExtendedDynamicsCertificate ε Z) {a : ℝ≥0}
    {i j : Fin N} {ω : Boltzmann.Velocity d}
    (collision : CollisionAtPair ε c.trajectory a i j ω) :
    ∃ b : ℝ≥0, a < b ∧ ∀ s ∈ Set.Ioc a b,
      ε ≤ dist (c.trajectory s i).1 (c.trajectory s j).1 := by
  obtain ⟨b, hab, affine⟩ := c.exists_postCollision_affine_right_interval collision
  let W := configurationCollisionUpdate (c.trajectory a) i j ω
  have hcontact : ContactAtNormal ε (W i).1 (W j).1 ω := by
    have hp (k : Fin N) : (W k).1 = (c.trajectory a k).1 :=
      position_configurationCollisionUpdate _ _ _ _ _ collision.precollisional.1
    rw [hp i, hp j]
    exact collision.precollisional.2.1
  have hsign : 0 ≤ collisionCoefficient (W i).2 (W j).2 ω := by
    dsimp [W]
    rw [configurationCollisionUpdate_apply_first _ _ _ _ collision.precollisional.1,
      configurationCollisionUpdate_apply_second]
    change 0 ≤ collisionCoefficient
      (postVelocity (c.trajectory a i).2 (c.trajectory a j).2 ω)
      (postPartnerVelocity (c.trajectory a i).2 (c.trajectory a j).2 ω) ω
    rw [collisionCoefficient_post _ _ _ collision.precollisional.2.1.2]
    exact neg_nonneg.mpr collision.precollisional.2.2
  refine ⟨b, hab, ?_⟩
  intro s hs
  rw [affine s hs i, affine s hs j]
  exact contact_separation_along_freeTransport (W i) (W j) ω hcontact hsign
    ((s : ℝ) - (a : ℝ)) (sub_nonneg.mpr (by exact_mod_cast hs.1.le))

/-- At a noncollision contact, the E-gate forces the normal relative
velocity to be strictly outgoing. The source differential equation and
all-contact nongrazing provide the actual affine right interval. -/
theorem ExtendedDynamicsCertificate.exists_separated_right_interval_of_no_collision
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (c : ExtendedDynamicsCertificate ε Z) {a : ℝ≥0}
    (none : ¬ CollisionAt ε c.trajectory a)
    (nongrazing : HasNoGrazingContact ε (c.trajectory a))
    {i j : Fin N} (hij : i ≠ j)
    (contact : dist (c.trajectory a i).1 (c.trajectory a j).1 = ε) :
    ∃ b : ℝ≥0, a < b ∧ ∀ s ∈ Set.Ioc a b,
      ε ≤ dist (c.trajectory s i).1 (c.trajectory s j).1 := by
  obtain ⟨ω, hω⟩ := (exists_contactAtNormal_iff_dist_eq c.diameter_positive _ _).mpr contact
  have hsign : 0 < collisionCoefficient (c.trajectory a i).2 (c.trajectory a j).2 ω := by
    by_contra hn
    obtain ⟨ν, hc⟩ := (c.exists_collisionAtPair_iff_precollisional a hij).mpr
      ⟨ω, hij, hω, le_of_not_gt hn⟩
    exact none ⟨i, j, ν, hc⟩
  obtain ⟨b, hab, affine⟩ := c.exists_affine_right_interval_of_nongrazing a none nongrazing
  refine ⟨b, hab, ?_⟩
  intro s hs
  rw [affine s hs i, affine s hs j]
  exact contact_separation_along_freeTransport _ _ ω hω hsign.le
    ((s : ℝ) - (a : ℝ)) (sub_nonneg.mpr (by exact_mod_cast hs.1.le))

/-- At every ordinary geometric contact, the unordered-pair uniqueness
condition identifies a simultaneous actual collision with this same pair.
Both ordered orientations and the noncollision outward-contact case are
kept in the proof. -/
theorem ExtendedDynamicsCertificate.exists_separated_right_interval_of_contactRegular
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (c : ExtendedDynamicsCertificate ε Z) (a : ℝ≥0)
    (uniquePair : HasUniqueContactPair ε (c.trajectory a))
    (nongrazing : HasNoGrazingContact ε (c.trajectory a))
    {i j : Fin N} (hij : i ≠ j)
    (contact : dist (c.trajectory a i).1 (c.trajectory a j).1 = ε) :
    ∃ b : ℝ≥0, a < b ∧ ∀ s ∈ Set.Ioc a b,
      ε ≤ dist (c.trajectory s i).1 (c.trajectory s j).1 := by
  by_cases actual : CollisionAt ε c.trajectory a
  · obtain ⟨k, l, ω, collision⟩ := actual
    rcases uniquePair i j k l hij collision.precollisional.1 contact
        (contactAtNormal_dist c.diameter_positive.le collision.precollisional.2.1) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact c.exists_separated_right_interval_of_collision collision
    · exact c.exists_separated_right_interval_of_collision collision.swap
  · exact c.exists_separated_right_interval_of_no_collision actual nongrazing hij contact

/-- The actual geometric regularity invariants imply Remark 4.2's full
one-way separation conclusion. This intermediate lemma exposes both
invariants; the source-facing corollary below derives them from the
constructed conull set, rather than assuming separation. -/
theorem ExtendedDynamicsCertificate.separationPreserved_of_contactRegular
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (c : ExtendedDynamicsCertificate ε Z)
    (uniquePair : ∀ a : ℝ≥0, HasUniqueContactPair ε (c.trajectory a))
    (nongrazing : ∀ a : ℝ≥0, HasNoGrazingContact ε (c.trajectory a)) :
    ExtendedSeparationPreserved c := by
  intro i j hij s t hst hs
  exact separation_of_continuous_of_contact_right_interval
    (fun a => dist (c.trajectory a i).1 (c.trajectory a j).1) ε
    ((c.admissible.positionContinuous i).dist (c.admissible.positionContinuous j))
    (fun a contact => c.exists_separated_right_interval_of_contactRegular a
      (uniquePair a) (nongrazing a) hij contact) s t hst hs

/-- Every actual modified certificate from a regular initial point has
the geometric invariants of the constructed path, by genuine trajectory
uniqueness. This also applies to history-dependent gates and disabled
contacts; it does not assert separation for those gates. -/
theorem ModifiedDynamicsCertificate.contactRegular_of_notMem_exceptional
    {d N : ℕ} {ε : ℝ} {Pro : ModifiedGoverningProperty d N ε}
    {Z : Boltzmann.Configuration d N} (c : ModifiedDynamicsCertificate ε Pro Z)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε) :
    (∀ a : ℝ≥0, HasNoGrazingContact ε (c.trajectory a)) ∧
      (∀ a : ℝ≥0, HasUniqueContactPair ε (c.trajectory a)) := by
  obtain ⟨constructed, nongrazing, uniquePair, _⟩ :=
    exists_modifiedDynamicsCertificate_contactRegular_of_notMem_dynamicalExceptionalSet
      c.dimension_at_least_two c.diameter_positive Pro Z regular
  have he := constructed.trajectory_eq_of_nongrazing c (fun a _ => nongrazing a)
  rw [he] at nongrazing uniquePair
  exact ⟨nongrazing, uniquePair⟩

/-- Source-facing Remark 4.2 for every actual E-certificate from a point
outside the single explicit Alexander exceptional set. Pair uniqueness
and nongrazing are conclusions of the real trajectory construction.
No separation, nonoverlap, collision-count or realization premise occurs. -/
theorem ExtendedDynamicsCertificate.separationPreserved_of_notMem_exceptional
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (c : ExtendedDynamicsCertificate ε Z)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε) :
    ExtendedSeparationPreserved c := by
  obtain ⟨nongrazing, uniquePair⟩ := c.contactRegular_of_notMem_exceptional regular
  exact c.separationPreserved_of_contactRegular uniquePair nongrazing

/-- A regular initial state in the literal nonoverlap carrier remains in
that carrier at every time under E-dynamics. This is the separation part
of Proposition 4.5(2), not yet the complete original-flow identification. -/
theorem ExtendedDynamicsCertificate.nonoverlap_of_notMem_exceptional
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (c : ExtendedDynamicsCertificate ε Z)
    (regular : Z ∉ alexanderDynamicalExceptionalSet d N ε)
    (initial : Boltzmann.Nonoverlap ε Z) (t : ℝ≥0) :
    Boltzmann.Nonoverlap ε (c.trajectory t) := by
  intro i j hij
  apply c.separationPreserved_of_notMem_exceptional regular i j hij 0 t zero_le
  rw [c.initial]
  exact initial i j hij

end Boltzmann.HardSphere
