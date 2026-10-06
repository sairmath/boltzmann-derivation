module

public import Boltzmann.HardSphere.Contact

/-!
# Collision-glued hard-sphere phase spaces

Alexander's construction of the hard-sphere flow uses a phase-space manifold
obtained by identifying the incoming and outgoing representatives at an
ordinary collision.  This file formalizes the set-theoretic foundation of that
construction on the paper's labeled non-overlap domain.

The first quotient below is deliberately raw: its carrier is the full
non-overlap domain, including grazing and shared-particle multiple-contact
states.  The second quotient restricts first to Alexander's ordinary locus:
active contact pairs form a matching and every active contact has nonzero
normal relative velocity.  Thus separated simultaneous collisions are
retained, while triple and grazing collision states are removed before the
incoming/outgoing identification, as in Alexander's construction.

Neither quotient is yet equipped with a smooth-manifold structure.  In
particular, this file does not turn the left-continuous representative of the
flow on `D_N` into an ambient diffeomorphism.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open scoped InnerProductSpace

noncomputable section

/-! ## Alexander's ordinary collision locus -/

/-- A distinct labeled pair is in active hard-sphere contact.  This is the
scalar contact equation in Definition 1.1, with distinctness made explicit. -/
def ActiveContact {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) (i j : Fin N) : Prop :=
  i ≠ j ∧
    dist (Boltzmann.position (z i)) (Boltzmann.position (z j)) = ε

/-- Active contact is independent of the order of the two labels. -/
theorem activeContact_symm {d N : ℕ} {ε : ℝ}
    {z : Boltzmann.Configuration d N} {i j : Fin N}
    (h : ActiveContact ε z i j) : ActiveContact ε z j i := by
  exact ⟨h.1.symm, by simpa [dist_comm] using h.2⟩

/-- For positive diameter, scalar active contact is exactly the existence of
the paper's oriented unit contact normal. -/
theorem activeContact_iff_exists_contactAtNormal {d N : ℕ} {ε : ℝ}
    (hε : 0 < ε) (z : Boltzmann.Configuration d N) (i j : Fin N) :
    ActiveContact ε z i j ↔
      i ≠ j ∧ ∃ ω : Boltzmann.Velocity d,
        ContactAtNormal ε (Boltzmann.position (z i))
          (Boltzmann.position (z j)) ω := by
  constructor
  · rintro ⟨hij, hdist⟩
    exact ⟨hij, (exists_contactAtNormal_iff_dist_eq hε _ _).2 hdist⟩
  · rintro ⟨hij, ω, hcontact⟩
    exact ⟨hij, contactAtNormal_dist hε.le hcontact⟩

/-- A shared-particle multiple contact: one label is simultaneously in
contact with two distinct partners.  In the wall-free setting of the paper,
this is Alexander's triple-collision part of the singular boundary set. -/
def HasTripleContact {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) : Prop :=
  ∃ i j k : Fin N,
    ActiveContact ε z i j ∧ ActiveContact ε z i k ∧ j ≠ k

/-- The active contact graph is a matching: every label has at most one
active contact partner.  Disjoint simultaneous contacts are allowed. -/
def ActiveContactsFormMatching {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) : Prop :=
  ∀ ⦃i j k : Fin N⦄,
    ActiveContact ε z i j → ActiveContact ε z i k → j = k

/-- The matching condition is exactly the absence of shared-particle triple
contacts. -/
theorem activeContactsFormMatching_iff_not_hasTripleContact
    {d N : ℕ} {ε : ℝ} {z : Boltzmann.Configuration d N} :
    ActiveContactsFormMatching ε z ↔ ¬ HasTripleContact ε z := by
  constructor
  · intro hmatching
    rintro ⟨i, j, k, hij, hik, hjk⟩
    exact hjk (hmatching hij hik)
  · intro hnot i j k hij hik
    by_contra hjk
    exact hnot ⟨i, j, k, hij, hik, hjk⟩

/-- The normal relative-velocity scalar written without choosing a contact
normal.  At contact and positive diameter it is `ε` times the collision
coefficient from equation (1.2). -/
def contactNormalVelocityScalar {d N : ℕ}
    (z : Boltzmann.Configuration d N) (i j : Fin N) : ℝ :=
  ⟪Boltzmann.velocity (z i) - Boltzmann.velocity (z j),
    Boltzmann.position (z i) - Boltzmann.position (z j)⟫_ℝ

/-- At an oriented contact, the source-facing scalar is exactly the diameter
times the equation-(1.2) collision coefficient. -/
theorem contactNormalVelocityScalar_eq_mul_collisionCoefficient
    {d N : ℕ} {ε : ℝ} (z : Boltzmann.Configuration d N)
    (i j : Fin N) (ω : Boltzmann.Velocity d)
    (hcontact : ContactAtNormal ε (Boltzmann.position (z i))
      (Boltzmann.position (z j)) ω) :
    contactNormalVelocityScalar z i j =
      ε * collisionCoefficient (Boltzmann.velocity (z i))
        (Boltzmann.velocity (z j)) ω := by
  simp only [contactNormalVelocityScalar, hcontact.1,
    real_inner_smul_right, collisionCoefficient]

/-- For positive diameter, Alexander's grazing equation is equivalent to a
zero equation-(1.2) collision coefficient. -/
theorem contactNormalVelocityScalar_eq_zero_iff_collisionCoefficient_eq_zero
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : Boltzmann.Configuration d N) (i j : Fin N)
    (ω : Boltzmann.Velocity d)
    (hcontact : ContactAtNormal ε (Boltzmann.position (z i))
      (Boltzmann.position (z j)) ω) :
    contactNormalVelocityScalar z i j = 0 ↔
      collisionCoefficient (Boltzmann.velocity (z i))
        (Boltzmann.velocity (z j)) ω = 0 := by
  rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient
    z i j ω hcontact, mul_eq_zero]
  simp [hε.ne']

/-- The contact normal-velocity scalar is independent of pair orientation. -/
theorem contactNormalVelocityScalar_swap {d N : ℕ}
    (z : Boltzmann.Configuration d N) (i j : Fin N) :
    contactNormalVelocityScalar z j i =
      contactNormalVelocityScalar z i j := by
  have hv : Boltzmann.velocity (z j) - Boltzmann.velocity (z i) =
      -(Boltzmann.velocity (z i) - Boltzmann.velocity (z j)) := by
    abel
  have hx : Boltzmann.position (z j) - Boltzmann.position (z i) =
      -(Boltzmann.position (z i) - Boltzmann.position (z j)) := by
    abel
  simp only [contactNormalVelocityScalar, hv, hx, inner_neg_left,
    inner_neg_right, neg_neg]

/-- Alexander's grazing two-body boundary predicate: an active contact has
zero normal relative velocity. -/
def HasGrazingContact {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) : Prop :=
  ∃ i j : Fin N,
    ActiveContact ε z i j ∧ contactNormalVelocityScalar z i j = 0

/-- Every active contact has nonzero normal relative velocity. -/
def HasNoGrazingContact {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) : Prop :=
  ∀ ⦃i j : Fin N⦄,
    ActiveContact ε z i j → contactNormalVelocityScalar z i j ≠ 0

/-- The pointwise non-grazing condition is exactly the negation of the
existential grazing predicate. -/
theorem hasNoGrazingContact_iff_not_hasGrazingContact
    {d N : ℕ} {ε : ℝ} {z : Boltzmann.Configuration d N} :
    HasNoGrazingContact ε z ↔ ¬ HasGrazingContact ε z := by
  constructor
  · intro hno
    rintro ⟨i, j, hcontact, hgrazing⟩
    exact hno hcontact hgrazing
  · intro hnot i j hcontact hgrazing
    exact hnot ⟨i, j, hcontact, hgrazing⟩

/-- Alexander's wall-free singular collision set `D`: shared-particle
multiple contacts together with grazing two-body contacts. -/
def AlexanderBadCollisionState {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) : Prop :=
  HasTripleContact ε z ∨ HasGrazingContact ε z

/-- The ordinary collision locus on which Alexander performs the elastic
boundary identification. -/
def AlexanderOrdinaryCollisionState {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) : Prop :=
  ¬ AlexanderBadCollisionState ε z

/-- Alexander's ordinary locus is exactly matching active contacts with a
nonzero normal relative velocity at each active contact. -/
theorem alexanderOrdinaryCollisionState_iff {d N : ℕ} {ε : ℝ}
    {z : Boltzmann.Configuration d N} :
    AlexanderOrdinaryCollisionState ε z ↔
      ActiveContactsFormMatching ε z ∧ HasNoGrazingContact ε z := by
  constructor
  · intro hord
    refine ⟨activeContactsFormMatching_iff_not_hasTripleContact.2 ?_,
      hasNoGrazingContact_iff_not_hasGrazingContact.2 ?_⟩
    · intro htriple
      exact hord (Or.inl htriple)
    · intro hgrazing
      exact hord (Or.inr hgrazing)
  · rintro ⟨hmatching, hnoGrazing⟩ (htriple | hgrazing)
    · exact (activeContactsFormMatching_iff_not_hasTripleContact.1
        hmatching) htriple
    · exact (hasNoGrazingContact_iff_not_hasGrazingContact.1
        hnoGrazing) hgrazing

/-! ### Topology of the singular set -/

/-- For fixed labels, the scalar active-contact locus is closed in labeled
configuration space. -/
theorem isClosed_setOf_activeContact {d N : ℕ} (ε : ℝ) (i j : Fin N) :
    IsClosed {z : Boltzmann.Configuration d N | ActiveContact ε z i j} := by
  by_cases hij : i = j
  · subst j
    simp [ActiveContact]
  · have hcontinuous : Continuous
        (fun z : Boltzmann.Configuration d N =>
          dist (Boltzmann.position (z i)) (Boltzmann.position (z j))) := by
      unfold Boltzmann.position
      fun_prop
    simpa [ActiveContact, hij] using
      isClosed_eq hcontinuous (continuous_const : Continuous
        (fun _ : Boltzmann.Configuration d N => ε))

/-- The normal relative-velocity scalar for fixed labels is continuous. -/
theorem continuous_contactNormalVelocityScalar {d N : ℕ} (i j : Fin N) :
    Continuous (fun z : Boltzmann.Configuration d N =>
      contactNormalVelocityScalar z i j) := by
  unfold contactNormalVelocityScalar Boltzmann.position Boltzmann.velocity
  fun_prop

/-- For fixed labels, the grazing-contact locus is closed. -/
theorem isClosed_setOf_activeContact_and_grazing {d N : ℕ}
    (ε : ℝ) (i j : Fin N) :
    IsClosed {z : Boltzmann.Configuration d N |
      ActiveContact ε z i j ∧ contactNormalVelocityScalar z i j = 0} := by
  exact (isClosed_setOf_activeContact ε i j).inter
    (isClosed_eq (continuous_contactNormalVelocityScalar i j)
      (continuous_const : Continuous
        (fun _ : Boltzmann.Configuration d N => (0 : ℝ))))

/-- Alexander's shared-particle triple-contact locus is closed.  The proof is
a finite union over the three labels. -/
theorem isClosed_setOf_hasTripleContact {d N : ℕ} (ε : ℝ) :
    IsClosed {z : Boltzmann.Configuration d N | HasTripleContact ε z} := by
  rw [show {z : Boltzmann.Configuration d N | HasTripleContact ε z} =
      ⋃ i : Fin N, ⋃ j : Fin N, ⋃ k : Fin N,
        {z : Boltzmann.Configuration d N |
          ActiveContact ε z i j ∧ ActiveContact ε z i k ∧ j ≠ k} by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, HasTripleContact]]
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  apply isClosed_iUnion_of_finite
  intro k
  by_cases hjk : j = k
  · subst k
    simp
  · have hset :
        {z : Boltzmann.Configuration d N |
          ActiveContact ε z i j ∧ ActiveContact ε z i k ∧ j ≠ k} =
          {z : Boltzmann.Configuration d N | ActiveContact ε z i j} ∩
            {z : Boltzmann.Configuration d N | ActiveContact ε z i k} := by
      ext z
      simp [hjk]
    rw [hset]
    exact (isClosed_setOf_activeContact ε i j).inter
      (isClosed_setOf_activeContact ε i k)

/-- Alexander's two-body grazing-contact locus is closed.  The proof is a
finite union over the ordered pair of labels. -/
theorem isClosed_setOf_hasGrazingContact {d N : ℕ} (ε : ℝ) :
    IsClosed {z : Boltzmann.Configuration d N | HasGrazingContact ε z} := by
  rw [show {z : Boltzmann.Configuration d N | HasGrazingContact ε z} =
      ⋃ i : Fin N, ⋃ j : Fin N,
        {z : Boltzmann.Configuration d N |
          ActiveContact ε z i j ∧ contactNormalVelocityScalar z i j = 0} by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, HasGrazingContact]]
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro j
  exact isClosed_setOf_activeContact_and_grazing ε i j

/-- Alexander's wall-free singular collision set is closed in labeled
configuration space.  No nullity or codimension claim is used here. -/
theorem isClosed_setOf_alexanderBadCollisionState {d N : ℕ} (ε : ℝ) :
    IsClosed {z : Boltzmann.Configuration d N |
      AlexanderBadCollisionState ε z} := by
  simpa only [AlexanderBadCollisionState, Set.setOf_or] using
    (isClosed_setOf_hasTripleContact (d := d) (N := N) ε).union
      (isClosed_setOf_hasGrazingContact (d := d) (N := N) ε)

/-- Alexander's wall-free singular collision set is Borel measurable. -/
theorem measurableSet_setOf_alexanderBadCollisionState {d N : ℕ} (ε : ℝ) :
    MeasurableSet {z : Boltzmann.Configuration d N |
      AlexanderBadCollisionState ε z} :=
  (isClosed_setOf_alexanderBadCollisionState (d := d) (N := N) ε).measurableSet

/-- The complement of Alexander's singular collision set is open. -/
theorem isOpen_setOf_alexanderOrdinaryCollisionState {d N : ℕ} (ε : ℝ) :
    IsOpen {z : Boltzmann.Configuration d N |
      AlexanderOrdinaryCollisionState ε z} := by
  exact (isClosed_setOf_alexanderBadCollisionState
    (d := d) (N := N) ε).isOpen_compl

/-- Alexander's ordinary collision locus is Borel measurable. -/
theorem measurableSet_setOf_alexanderOrdinaryCollisionState
    {d N : ℕ} (ε : ℝ) :
    MeasurableSet {z : Boltzmann.Configuration d N |
      AlexanderOrdinaryCollisionState ε z} :=
  (isOpen_setOf_alexanderOrdinaryCollisionState
    (d := d) (N := N) ε).measurableSet

/-- Update exactly two labeled phase points by the elastic collision map.
The order of the two `Function.update`s is immaterial when `i != j`; the
chosen order is fixed here to make later quotient definitions canonical. -/
def configurationCollisionUpdate {d N : ℕ}
    (z : Boltzmann.Configuration d N) (i j : Fin N)
    (ω : Boltzmann.Velocity d) : Boltzmann.Configuration d N :=
  Function.update
    (Function.update z i (phaseCollisionMap (z i) (z j) ω).1)
    j (phaseCollisionMap (z i) (z j) ω).2

@[simp]
theorem configurationCollisionUpdate_apply_first {d N : ℕ}
    (z : Boltzmann.Configuration d N) (i j : Fin N)
    (ω : Boltzmann.Velocity d) (hij : i ≠ j) :
    configurationCollisionUpdate z i j ω i =
      (phaseCollisionMap (z i) (z j) ω).1 := by
  simp [configurationCollisionUpdate, hij]

@[simp]
theorem configurationCollisionUpdate_apply_second {d N : ℕ}
    (z : Boltzmann.Configuration d N) (i j : Fin N)
    (ω : Boltzmann.Velocity d) :
    configurationCollisionUpdate z i j ω j =
      (phaseCollisionMap (z i) (z j) ω).2 := by
  simp [configurationCollisionUpdate]

@[simp]
theorem configurationCollisionUpdate_apply_other {d N : ℕ}
    (z : Boltzmann.Configuration d N) (i j k : Fin N)
    (ω : Boltzmann.Velocity d) (hki : k ≠ i) (hkj : k ≠ j) :
    configurationCollisionUpdate z i j ω k = z k := by
  simp [configurationCollisionUpdate, hki, hkj]

/-- The collision update leaves every particle position unchanged. -/
theorem position_configurationCollisionUpdate {d N : ℕ}
    (z : Boltzmann.Configuration d N) (i j k : Fin N)
    (ω : Boltzmann.Velocity d) (hij : i ≠ j) :
    Boltzmann.position (configurationCollisionUpdate z i j ω k) =
      Boltzmann.position (z k) := by
  by_cases hki : k = i
  · subst k
    simp [hij]
  · by_cases hkj : k = j
    · subst k
      simp
    · rw [configurationCollisionUpdate_apply_other z i j k ω hki hkj]

/-- Because positions do not change, the elastic update preserves the entire
pairwise non-overlap predicate. -/
theorem nonoverlap_configurationCollisionUpdate_iff {d N : ℕ} {ε : ℝ}
    (z : Boltzmann.Configuration d N) (i j : Fin N)
    (ω : Boltzmann.Velocity d) (hij : i ≠ j) :
    Boltzmann.Nonoverlap ε (configurationCollisionUpdate z i j ω) ↔
      Boltzmann.Nonoverlap ε z := by
  constructor
  · intro h k l hkl
    simpa only [position_configurationCollisionUpdate z i j k ω hij,
      position_configurationCollisionUpdate z i j l ω hij] using h k l hkl
  · intro h k l hkl
    simpa only [position_configurationCollisionUpdate z i j k ω hij,
      position_configurationCollisionUpdate z i j l ω hij] using h k l hkl

/-- Applying the same two-particle elastic update twice gives back the
original labeled configuration. -/
theorem configurationCollisionUpdate_twice {d N : ℕ}
    (z : Boltzmann.Configuration d N) (i j : Fin N)
    (ω : Boltzmann.Velocity d) (hij : i ≠ j) (hω : ‖ω‖ = 1) :
    configurationCollisionUpdate
        (configurationCollisionUpdate z i j ω) i j ω = z := by
  funext k
  by_cases hki : k = i
  · subst k
    rw [configurationCollisionUpdate_apply_first _ i j ω hij,
      configurationCollisionUpdate_apply_first z i j ω hij,
      configurationCollisionUpdate_apply_second]
    exact congrArg Prod.fst (phaseCollisionMap_twice (z i) (z j) ω hω)
  · by_cases hkj : k = j
    · subst k
      rw [configurationCollisionUpdate_apply_second,
        configurationCollisionUpdate_apply_first z i j ω hij,
        configurationCollisionUpdate_apply_second]
      exact congrArg Prod.snd (phaseCollisionMap_twice (z i) (z j) ω hω)
    · rw [configurationCollisionUpdate_apply_other _ i j k ω hki hkj,
        configurationCollisionUpdate_apply_other z i j k ω hki hkj]

/-- The collision update with reversed particle order and normal is the same
labeled configuration. -/
theorem configurationCollisionUpdate_swap_neg {d N : ℕ}
    (z : Boltzmann.Configuration d N) (i j : Fin N)
    (ω : Boltzmann.Velocity d) (hij : i ≠ j) :
    configurationCollisionUpdate z j i (-ω) =
      configurationCollisionUpdate z i j ω := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [configurationCollisionUpdate, hij, phaseCollisionMap_swap_neg]
  · by_cases hkj : k = j
    · subst k
      simp [configurationCollisionUpdate, hki, phaseCollisionMap_swap_neg]
    · simp [configurationCollisionUpdate, hki, hkj]

/-! ## Preservation of Alexander's ordinary locus -/

/-- Since collision reflection fixes every position, it preserves every
active-contact predicate. -/
theorem activeContact_configurationCollisionUpdate_iff
    {d N : ℕ} {ε : ℝ} (z : Boltzmann.Configuration d N)
    (i j k l : Fin N) (ω : Boltzmann.Velocity d) (hij : i ≠ j) :
    ActiveContact ε (configurationCollisionUpdate z i j ω) k l ↔
      ActiveContact ε z k l := by
  constructor <;> rintro ⟨hkl, hdist⟩ <;> refine ⟨hkl, ?_⟩
  · simpa only [position_configurationCollisionUpdate z i j k ω hij,
      position_configurationCollisionUpdate z i j l ω hij] using hdist
  · simpa only [position_configurationCollisionUpdate z i j k ω hij,
      position_configurationCollisionUpdate z i j l ω hij] using hdist

/-- Collision reflection preserves the assertion that active contacts form a
matching. -/
theorem activeContactsFormMatching_configurationCollisionUpdate_iff
    {d N : ℕ} {ε : ℝ} (z : Boltzmann.Configuration d N)
    (i j : Fin N) (ω : Boltzmann.Velocity d) (hij : i ≠ j) :
    ActiveContactsFormMatching ε (configurationCollisionUpdate z i j ω) ↔
      ActiveContactsFormMatching ε z := by
  constructor
  · intro hmatching k l m hkl hkm
    exact hmatching
      ((activeContact_configurationCollisionUpdate_iff
        z i j k l ω hij).2 hkl)
      ((activeContact_configurationCollisionUpdate_iff
        z i j k m ω hij).2 hkm)
  · intro hmatching k l m hkl hkm
    exact hmatching
      ((activeContact_configurationCollisionUpdate_iff
        z i j k l ω hij).1 hkl)
      ((activeContact_configurationCollisionUpdate_iff
        z i j k m ω hij).1 hkm)

/-- Relative to one edge of a matching, every other active-contact edge is
the same edge, the reversed edge, or label-disjoint from it. -/
theorem ActiveContactsFormMatching.eq_or_swap_or_disjoint
    {d N : ℕ} {ε : ℝ} {z : Boltzmann.Configuration d N}
    (hmatching : ActiveContactsFormMatching ε z)
    {i j k l : Fin N} (hij : ActiveContact ε z i j)
    (hkl : ActiveContact ε z k l) :
    (k = i ∧ l = j) ∨ (k = j ∧ l = i) ∨
      (k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j) := by
  by_cases hki : k = i
  · subst k
    exact Or.inl ⟨rfl, (hmatching hij hkl).symm⟩
  · by_cases hkj : k = j
    · subst k
      exact Or.inr (Or.inl
        ⟨rfl, (hmatching (activeContact_symm hij) hkl).symm⟩)
    · by_cases hli : l = i
      · subst l
        exact Or.inr (Or.inl
          ⟨(hmatching hij (activeContact_symm hkl)).symm, rfl⟩)
      · by_cases hlj : l = j
        · subst l
          exact Or.inl
            ⟨(hmatching (activeContact_symm hij)
              (activeContact_symm hkl)).symm, rfl⟩
        · exact Or.inr (Or.inr ⟨hki, hkj, hli, hlj⟩)

/-- At a reflected active contact, the source-facing normal-velocity scalar
changes sign. -/
theorem contactNormalVelocityScalar_configurationCollisionUpdate_same
    {d N : ℕ} {ε : ℝ} (z : Boltzmann.Configuration d N)
    (i j : Fin N) (ω : Boltzmann.Velocity d) (hij : i ≠ j)
    (hcontact : ContactAtNormal ε (Boltzmann.position (z i))
      (Boltzmann.position (z j)) ω) :
    contactNormalVelocityScalar (configurationCollisionUpdate z i j ω) i j =
      -contactNormalVelocityScalar z i j := by
  simp only [contactNormalVelocityScalar,
    configurationCollisionUpdate_apply_first z i j ω hij,
    configurationCollisionUpdate_apply_second z i j ω,
    phaseCollisionMap_first_velocity, phaseCollisionMap_second_velocity,
    phaseCollisionMap_first_position, phaseCollisionMap_second_position]
  rw [hcontact.1, real_inner_smul_right,
    ← collisionCoefficient]
  rw [collisionCoefficient_post _ _ _ hcontact.2]
  simp only [real_inner_smul_right, collisionCoefficient]
  ring

/-- Reflecting a label-disjoint pair leaves the normal-velocity scalar of an
active contact unchanged. -/
theorem contactNormalVelocityScalar_configurationCollisionUpdate_other
    {d N : ℕ} (z : Boltzmann.Configuration d N)
    (i j k l : Fin N) (ω : Boltzmann.Velocity d)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    contactNormalVelocityScalar (configurationCollisionUpdate z i j ω) k l =
      contactNormalVelocityScalar z k l := by
  simp only [contactNormalVelocityScalar,
    configurationCollisionUpdate_apply_other z i j k ω hki hkj,
    configurationCollisionUpdate_apply_other z i j l ω hli hlj]

/-- On a matching contact graph, reflecting one active contact preserves
non-grazing of every active contact.  Disjoint simultaneous contacts are
unchanged, while the selected contact's nonzero scalar merely changes sign. -/
theorem hasNoGrazingContact_configurationCollisionUpdate
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : Boltzmann.Configuration d N) (i j : Fin N)
    (ω : Boltzmann.Velocity d) (hij : i ≠ j)
    (hmatching : ActiveContactsFormMatching ε z)
    (hnoGrazing : HasNoGrazingContact ε z)
    (hcontact : ContactAtNormal ε (Boltzmann.position (z i))
      (Boltzmann.position (z j)) ω) :
    HasNoGrazingContact ε (configurationCollisionUpdate z i j ω) := by
  intro k l hactiveUpdate
  have hactive : ActiveContact ε z k l :=
    (activeContact_configurationCollisionUpdate_iff
      z i j k l ω hij).1 hactiveUpdate
  have hselected : ActiveContact ε z i j :=
    ⟨hij, contactAtNormal_dist hε.le hcontact⟩
  rcases hmatching.eq_or_swap_or_disjoint hselected hactive with
    hsame | hswap | hdisjoint
  · rcases hsame with ⟨hki, hlj⟩
    subst k
    subst l
    rw [contactNormalVelocityScalar_configurationCollisionUpdate_same
      z i j ω hij hcontact]
    exact neg_ne_zero.mpr (hnoGrazing hselected)
  · rcases hswap with ⟨hkj, hli⟩
    subst k
    subst l
    rw [contactNormalVelocityScalar_swap,
      contactNormalVelocityScalar_configurationCollisionUpdate_same
        z i j ω hij hcontact]
    exact neg_ne_zero.mpr (hnoGrazing hselected)
  · rcases hdisjoint with ⟨hki, hkj, hli, hlj⟩
    rw [contactNormalVelocityScalar_configurationCollisionUpdate_other
      z i j k l ω hki hkj hli hlj]
    exact hnoGrazing hactive

/-- An elastic reflection at an active contact preserves Alexander's ordinary
collision locus. -/
theorem alexanderOrdinaryCollisionState_configurationCollisionUpdate
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : Boltzmann.Configuration d N) (i j : Fin N)
    (ω : Boltzmann.Velocity d) (hij : i ≠ j)
    (hordinary : AlexanderOrdinaryCollisionState ε z)
    (hcontact : ContactAtNormal ε (Boltzmann.position (z i))
      (Boltzmann.position (z j)) ω) :
    AlexanderOrdinaryCollisionState ε
      (configurationCollisionUpdate z i j ω) := by
  rcases alexanderOrdinaryCollisionState_iff.1 hordinary with
    ⟨hmatching, hnoGrazing⟩
  apply alexanderOrdinaryCollisionState_iff.2
  exact ⟨
    (activeContactsFormMatching_configurationCollisionUpdate_iff
      z i j ω hij).2 hmatching,
    hasNoGrazingContact_configurationCollisionUpdate hε z i j ω hij
      hmatching hnoGrazing hcontact⟩

/-! ## Raw full-boundary reflection quotient -/

/-- The labeled non-overlap domain used as the carrier of the raw collision
reflection quotient. -/
abbrev NonoverlapConfiguration (d N : ℕ) (ε : ℝ) :=
  Subtype (Boltzmann.nonoverlapSet d N ε)

/-- Collision update as an endomap of the non-overlap subtype. -/
def nonoverlapCollisionUpdate {d N : ℕ} {ε : ℝ}
    (z : NonoverlapConfiguration d N ε) (i j : Fin N)
    (ω : Boltzmann.Velocity d) (hij : i ≠ j) :
    NonoverlapConfiguration d N ε := by
  refine ⟨configurationCollisionUpdate
    (z : Boltzmann.Configuration d N) i j ω, ?_⟩
  exact (nonoverlap_configurationCollisionUpdate_iff
    (z : Boltzmann.Configuration d N) i j ω hij).2 z.property

@[simp]
theorem coe_nonoverlapCollisionUpdate {d N : ℕ} {ε : ℝ}
    (z : NonoverlapConfiguration d N ε) (i j : Fin N)
    (ω : Boltzmann.Velocity d) (hij : i ≠ j) :
    (nonoverlapCollisionUpdate z i j ω hij :
      Boltzmann.Configuration d N) =
      configurationCollisionUpdate (z : Boltzmann.Configuration d N) i j ω :=
  rfl

/-- One elementary collision-boundary reflection step on the full non-overlap
domain.  This raw relation intentionally includes Alexander's singular
boundary set.  The contact normal is oriented from the second particle to the
first, and no pre-collisional sign is included. -/
def RawCollisionBoundaryGluingStep {d N : ℕ} (ε : ℝ)
    (z z' : NonoverlapConfiguration d N ε) : Prop :=
  ∃ (i j : Fin N) (ω : Boltzmann.Velocity d) (hij : i ≠ j),
    ContactAtNormal ε
        (Boltzmann.position ((z : Boltzmann.Configuration d N) i))
        (Boltzmann.position ((z : Boltzmann.Configuration d N) j)) ω ∧
      z' = nonoverlapCollisionUpdate z i j ω hij

/-- Backward-compatible name for the raw full-boundary reflection step. -/
abbrev CollisionBoundaryGluingStep {d N : ℕ} (ε : ℝ) :=
  @RawCollisionBoundaryGluingStep d N ε

/-- A collision gluing step is symmetric because equation (1.2) is an
involution and leaves the contact geometry unchanged. -/
theorem collisionBoundaryGluingStep_symm {d N : ℕ} {ε : ℝ}
    {z z' : NonoverlapConfiguration d N ε}
    (h : CollisionBoundaryGluingStep ε z z') :
    CollisionBoundaryGluingStep ε z' z := by
  rcases h with ⟨i, j, ω, hij, hcontact, rfl⟩
  refine ⟨i, j, ω, hij, ?_, Subtype.ext ?_⟩
  · simpa only [coe_nonoverlapCollisionUpdate,
      position_configurationCollisionUpdate _ i j i ω hij,
      position_configurationCollisionUpdate _ i j j ω hij] using hcontact
  · exact (configurationCollisionUpdate_twice
      (z : Boltzmann.Configuration d N) i j ω hij hcontact.2).symm

/-- Raw equivalence relation generated by all collision-boundary reflections,
before Alexander's grazing and triple-contact strata are removed. -/
def RawCollisionGluingSetoid (d N : ℕ) (ε : ℝ) :
    Setoid (NonoverlapConfiguration d N ε) :=
  Relation.EqvGen.setoid (RawCollisionBoundaryGluingStep ε)

/-- Backward-compatible name for the raw full-boundary reflection setoid. -/
abbrev CollisionGluingSetoid (d N : ℕ) (ε : ℝ) :=
  RawCollisionGluingSetoid d N ε

/-- The raw full-boundary reflection quotient.  This is useful for algebraic
reflection lemmas but is strictly larger than Alexander's ordinary-locus
quotient below. -/
def RawCollisionQuotient (d N : ℕ) (ε : ℝ) :=
  Quotient (RawCollisionGluingSetoid d N ε)

/-- Backward-compatible name for the raw full-boundary reflection quotient. -/
abbrev CollisionQuotient (d N : ℕ) (ε : ℝ) :=
  RawCollisionQuotient d N ε

/-- Canonical map from a left- or right-continuous representative in the
non-overlap domain to the collision-glued phase space. -/
def collisionQuotientMk {d N : ℕ} {ε : ℝ}
    (z : NonoverlapConfiguration d N ε) : CollisionQuotient d N ε :=
  Quotient.mk (CollisionGluingSetoid d N ε) z

/-- Every elementary incoming/outgoing collision pair has the same image in
the collision quotient. -/
theorem collisionQuotientMk_eq_of_step {d N : ℕ} {ε : ℝ}
    {z z' : NonoverlapConfiguration d N ε}
    (h : CollisionBoundaryGluingStep ε z z') :
    collisionQuotientMk z = collisionQuotientMk z' := by
  change Quotient.mk (CollisionGluingSetoid d N ε) z =
    Quotient.mk (CollisionGluingSetoid d N ε) z'
  exact Quotient.sound (Relation.EqvGen.rel z z' h)

@[simp]
theorem collisionQuotientMk_nonoverlapCollisionUpdate {d N : ℕ} {ε : ℝ}
    (z : NonoverlapConfiguration d N ε) (i j : Fin N)
    (ω : Boltzmann.Velocity d) (hij : i ≠ j)
    (hcontact : ContactAtNormal ε
      (Boltzmann.position ((z : Boltzmann.Configuration d N) i))
      (Boltzmann.position ((z : Boltzmann.Configuration d N) j)) ω) :
    collisionQuotientMk (nonoverlapCollisionUpdate z i j ω hij) =
      collisionQuotientMk z := by
  symm
  exact collisionQuotientMk_eq_of_step
    ⟨i, j, ω, hij, hcontact, rfl⟩

/-- Equality in the quotient is exactly the equivalence closure of elastic
collision-boundary identifications. -/
theorem collisionQuotientMk_eq_iff {d N : ℕ} {ε : ℝ}
    (z z' : NonoverlapConfiguration d N ε) :
    collisionQuotientMk z = collisionQuotientMk z' ↔
      Relation.EqvGen (CollisionBoundaryGluingStep ε) z z' :=
  Quotient.eq

/-! ## Exact set-level Alexander ordinary-locus quotient -/

/-- Non-overlapping configurations outside Alexander's wall-free singular
collision set.  Positivity of the diameter is required by the public quotient
construction below rather than stored redundantly in every element. -/
abbrev AlexanderOrdinaryConfiguration (d N : ℕ) (ε : ℝ) :=
  {z : NonoverlapConfiguration d N ε //
    AlexanderOrdinaryCollisionState ε
      (z : Boltzmann.Configuration d N)}

/-- Elastic collision reflection as an endomap of Alexander's ordinary
non-overlap locus. -/
def alexanderOrdinaryCollisionUpdate {d N : ℕ} {ε : ℝ}
    (hε : 0 < ε) (z : AlexanderOrdinaryConfiguration d N ε)
    (i j : Fin N) (ω : Boltzmann.Velocity d) (hij : i ≠ j)
    (hcontact : ContactAtNormal ε
      (Boltzmann.position ((z.1 : Boltzmann.Configuration d N) i))
      (Boltzmann.position ((z.1 : Boltzmann.Configuration d N) j)) ω) :
    AlexanderOrdinaryConfiguration d N ε := by
  let zAmbient : Boltzmann.Configuration d N :=
    (z.1 : Boltzmann.Configuration d N)
  refine ⟨nonoverlapCollisionUpdate z.1 i j ω hij, ?_⟩
  change AlexanderOrdinaryCollisionState ε
    (configurationCollisionUpdate zAmbient i j ω)
  exact alexanderOrdinaryCollisionState_configurationCollisionUpdate
    hε zAmbient i j ω hij z.2 hcontact

@[simp]
theorem coe_alexanderOrdinaryCollisionUpdate {d N : ℕ} {ε : ℝ}
    (hε : 0 < ε) (z : AlexanderOrdinaryConfiguration d N ε)
    (i j : Fin N) (ω : Boltzmann.Velocity d) (hij : i ≠ j)
    (hcontact : ContactAtNormal ε
      (Boltzmann.position ((z.1 : Boltzmann.Configuration d N) i))
      (Boltzmann.position ((z.1 : Boltzmann.Configuration d N) j)) ω) :
    ((alexanderOrdinaryCollisionUpdate hε z i j ω hij hcontact).1 :
      Boltzmann.Configuration d N) =
      configurationCollisionUpdate (z.1 : Boltzmann.Configuration d N)
        i j ω :=
  rfl

/-- One ordinary collision-boundary gluing step.  Separated simultaneous
contacts remain in the carrier; grazing and shared-particle multiple contacts
do not.  No incoming sign is imposed because the relation identifies both
sides of the reflection. -/
def AlexanderCollisionBoundaryGluingStep {d N : ℕ} (ε : ℝ)
    (hε : 0 < ε)
    (z z' : AlexanderOrdinaryConfiguration d N ε) : Prop :=
  ∃ (i j : Fin N) (ω : Boltzmann.Velocity d) (hij : i ≠ j)
      (hcontact : ContactAtNormal ε
        (Boltzmann.position ((z.1 : Boltzmann.Configuration d N) i))
        (Boltzmann.position ((z.1 : Boltzmann.Configuration d N) j)) ω),
    z' = alexanderOrdinaryCollisionUpdate hε z i j ω hij hcontact

/-- Ordinary collision-boundary gluing is symmetric. -/
theorem alexanderCollisionBoundaryGluingStep_symm
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    {z z' : AlexanderOrdinaryConfiguration d N ε}
    (h : AlexanderCollisionBoundaryGluingStep ε hε z z') :
    AlexanderCollisionBoundaryGluingStep ε hε z' z := by
  rcases h with ⟨i, j, ω, hij, hcontact, rfl⟩
  have hcontact' : ContactAtNormal ε
      (Boltzmann.position
        (((alexanderOrdinaryCollisionUpdate hε z i j ω hij hcontact).1 :
          Boltzmann.Configuration d N) i))
      (Boltzmann.position
        (((alexanderOrdinaryCollisionUpdate hε z i j ω hij hcontact).1 :
          Boltzmann.Configuration d N) j)) ω := by
    simpa only [coe_alexanderOrdinaryCollisionUpdate,
      position_configurationCollisionUpdate _ i j i ω hij,
      position_configurationCollisionUpdate _ i j j ω hij] using hcontact
  refine ⟨i, j, ω, hij, hcontact', ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact (configurationCollisionUpdate_twice
    (z.1 : Boltzmann.Configuration d N) i j ω hij hcontact.2).symm

/-- Equivalence relation generated by ordinary collision-boundary gluing at
positive diameter. -/
def AlexanderCollisionGluingSetoid (d N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Setoid (AlexanderOrdinaryConfiguration d N ε) :=
  Relation.EqvGen.setoid (AlexanderCollisionBoundaryGluingStep ε hε)

/-- Alexander's set-level collision-glued phase space, after removing the
wall-free singular collision set and retaining separated simultaneous
contacts. -/
def AlexanderCollisionQuotient (d N : ℕ) (ε : ℝ) (hε : 0 < ε) :=
  Quotient (AlexanderCollisionGluingSetoid d N ε hε)

/-- Canonical projection from the ordinary non-overlap locus to Alexander's
set-level collision quotient. -/
def alexanderCollisionQuotientMk {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : AlexanderOrdinaryConfiguration d N ε) :
    AlexanderCollisionQuotient d N ε hε :=
  Quotient.mk (AlexanderCollisionGluingSetoid d N ε hε) z

/-- Every ordinary incoming/outgoing reflection pair is identified in
Alexander's quotient. -/
theorem alexanderCollisionQuotientMk_eq_of_step
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    {z z' : AlexanderOrdinaryConfiguration d N ε}
    (h : AlexanderCollisionBoundaryGluingStep ε hε z z') :
    alexanderCollisionQuotientMk hε z =
      alexanderCollisionQuotientMk hε z' := by
  exact Quotient.sound (Relation.EqvGen.rel z z' h)

@[simp]
theorem alexanderCollisionQuotientMk_collisionUpdate
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : AlexanderOrdinaryConfiguration d N ε)
    (i j : Fin N) (ω : Boltzmann.Velocity d) (hij : i ≠ j)
    (hcontact : ContactAtNormal ε
      (Boltzmann.position ((z.1 : Boltzmann.Configuration d N) i))
      (Boltzmann.position ((z.1 : Boltzmann.Configuration d N) j)) ω) :
    alexanderCollisionQuotientMk hε
        (alexanderOrdinaryCollisionUpdate hε z i j ω hij hcontact) =
      alexanderCollisionQuotientMk hε z := by
  symm
  exact alexanderCollisionQuotientMk_eq_of_step
    ⟨i, j, ω, hij, hcontact, rfl⟩

/-- Equality in Alexander's quotient is exactly the equivalence closure of
ordinary collision-boundary identifications. -/
theorem alexanderCollisionQuotientMk_eq_iff
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    (z z' : AlexanderOrdinaryConfiguration d N ε) :
    alexanderCollisionQuotientMk hε z =
      alexanderCollisionQuotientMk hε z' ↔
      Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z z' :=
  Quotient.eq

end

end Boltzmann.HardSphere
