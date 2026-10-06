module

public import Boltzmann.HardSphere.CollisionQuotient

/-!
# Strict-incoming representatives of the ordinary collision quotient

This module is a set-level normal-form kernel for the existing ordinary
collision-gluing relation.  Its carrier retains label-disjoint simultaneous
contacts.  The matching and non-grazing properties are obtained from that
carrier, not added as a uniqueness premise.

The proof keeps the entire active contact graph fixed along gluing.  At each
edge, a sign-selected ordered phase pair is invariant under reflection;
labels without a contact partner are unchanged.  These invariants propagate
through the actual `Relation.EqvGen` defining the quotient.  Existence uses
finite induction over labels, reflecting an outgoing active edge only when
its label has not yet been made incoming.  No equality is inferred from a
cardinality and no global prohibition of simultaneous contacts is imposed.

This does not supply quotient charts or a smooth structure.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

noncomputable section

/-- Every actual active contact has strictly incoming normal relative
velocity.  The scalar is independent of the order of the two labels. -/
def AllActiveContactsStrictIncoming {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) : Prop :=
  ∀ ⦃i j : Fin N⦄, ActiveContact ε z i j →
    contactNormalVelocityScalar z i j < 0

/-- Elastic updates supported on disjoint labeled pairs commute.  No contact
or generic-position assumption is needed for this algebraic identity. -/
theorem configurationCollisionUpdate_comm_of_disjoint {d N : ℕ}
    (z : Boltzmann.Configuration d N) (i j k l : Fin N)
    (ω η : Boltzmann.Velocity d) (hij : i ≠ j) (hkl : k ≠ l)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    configurationCollisionUpdate (configurationCollisionUpdate z i j ω) k l η =
      configurationCollisionUpdate (configurationCollisionUpdate z k l η) i j ω := by
  funext m
  by_cases hmi : m = i
  · subst m
    rw [configurationCollisionUpdate_apply_other _ k l i η hki.symm hli.symm,
      configurationCollisionUpdate_apply_first _ i j ω hij,
      configurationCollisionUpdate_apply_first _ i j ω hij,
      configurationCollisionUpdate_apply_other z k l i η hki.symm hli.symm,
      configurationCollisionUpdate_apply_other z k l j η hkj.symm hlj.symm]
  · by_cases hmj : m = j
    · subst m
      rw [configurationCollisionUpdate_apply_other _ k l j η hkj.symm hlj.symm,
        configurationCollisionUpdate_apply_second _ i j ω,
        configurationCollisionUpdate_apply_second _ i j ω,
        configurationCollisionUpdate_apply_other z k l i η hki.symm hli.symm,
        configurationCollisionUpdate_apply_other z k l j η hkj.symm hlj.symm]
    · by_cases hmk : m = k
      · subst m
        conv_rhs => rw [configurationCollisionUpdate_apply_other _ i j k ω hki hkj,
          configurationCollisionUpdate_apply_first z k l η hkl]
        rw [configurationCollisionUpdate_apply_first _ k l η hkl,
          configurationCollisionUpdate_apply_other z i j k ω hki hkj,
          configurationCollisionUpdate_apply_other z i j l ω hli hlj]
      · by_cases hml : m = l
        · subst m
          conv_rhs => rw [configurationCollisionUpdate_apply_other _ i j l ω hli hlj,
            configurationCollisionUpdate_apply_second z k l η]
          rw [configurationCollisionUpdate_apply_second _ k l η,
            configurationCollisionUpdate_apply_other z i j k ω hki hkj,
            configurationCollisionUpdate_apply_other z i j l ω hli hlj]
        · rw [configurationCollisionUpdate_apply_other _ k l m η hmk hml,
            configurationCollisionUpdate_apply_other _ i j m ω hmi hmj,
            configurationCollisionUpdate_apply_other _ i j m ω hmi hmj,
            configurationCollisionUpdate_apply_other _ k l m η hmk hml]

def incomingNormal {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) (i j : Fin N) : Boltzmann.Velocity d :=
  ε⁻¹ • (Boltzmann.position (z i) - Boltzmann.position (z j))

private theorem incomingNormal_eq_of_contact {d N : ℕ} {ε : ℝ}
    (hε : 0 < ε) (z : Boltzmann.Configuration d N) (i j : Fin N)
    (ω : Boltzmann.Velocity d)
    (hcontact : ContactAtNormal ε (Boltzmann.position (z i))
      (Boltzmann.position (z j)) ω) : incomingNormal ε z i j = ω := by
  unfold incomingNormal
  rw [hcontact.1, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]

private theorem incomingNormal_swap {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) (i j : Fin N) :
    incomingNormal ε z j i = -incomingNormal ε z i j := by
  unfold incomingNormal
  rw [← neg_sub (Boltzmann.position (z i)) (Boltzmann.position (z j)), smul_neg]

/-- The ordered phase pair on the incoming side of one contact.  At an
ordinary active contact, its scalar is nonzero, and this sign selection
identifies the two sides of the genuine elastic involution.  This definition
is an invariant of a pair, not an assumed representative of the full class. -/
def ordinaryIncomingContactPair {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) (i j : Fin N) :
    Boltzmann.PhasePoint d × Boltzmann.PhasePoint d :=
  if contactNormalVelocityScalar z i j < 0 then (z i, z j)
  else phaseCollisionMap (z i) (z j) (incomingNormal ε z i j)

private theorem ordinaryIncomingContactPair_swap {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) (i j : Fin N) :
    ordinaryIncomingContactPair ε z j i =
      ((ordinaryIncomingContactPair ε z i j).2,
        (ordinaryIncomingContactPair ε z i j).1) := by
  classical
  unfold ordinaryIncomingContactPair
  rw [contactNormalVelocityScalar_swap z i j]
  by_cases h : contactNormalVelocityScalar z i j < 0
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, incomingNormal_swap ε z i j, phaseCollisionMap_swap_neg]

private theorem ordinaryIncomingContactPair_update_same
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : Boltzmann.Configuration d N) (i j : Fin N)
    (ω : Boltzmann.Velocity d) (hij : i ≠ j)
    (hcontact : ContactAtNormal ε (Boltzmann.position (z i))
      (Boltzmann.position (z j)) ω)
    (hnonzero : contactNormalVelocityScalar z i j ≠ 0) :
    ordinaryIncomingContactPair ε (configurationCollisionUpdate z i j ω) i j =
      ordinaryIncomingContactPair ε z i j := by
  classical
  have hcontact' : ContactAtNormal ε
      (Boltzmann.position (configurationCollisionUpdate z i j ω i))
      (Boltzmann.position (configurationCollisionUpdate z i j ω j)) ω := by
    simpa only [position_configurationCollisionUpdate z i j i ω hij,
      position_configurationCollisionUpdate z i j j ω hij] using hcontact
  have hnormal := incomingNormal_eq_of_contact hε z i j ω hcontact
  have hnormal' := incomingNormal_eq_of_contact hε
    (configurationCollisionUpdate z i j ω) i j ω hcontact'
  have hflip := contactNormalVelocityScalar_configurationCollisionUpdate_same
    z i j ω hij hcontact
  by_cases hin : contactNormalVelocityScalar z i j < 0
  · have hout : ¬ contactNormalVelocityScalar
        (configurationCollisionUpdate z i j ω) i j < 0 := by
      rw [hflip]
      exact not_lt.mpr (neg_nonneg.mpr hin.le)
    simp only [ordinaryIncomingContactPair, ite_eq_left hin, ite_eq_right hout, hnormal',
      configurationCollisionUpdate_apply_first z i j ω hij,
      configurationCollisionUpdate_apply_second z i j ω]
    exact phaseCollisionMap_twice (z i) (z j) ω hcontact.2
  · have hpos : 0 < contactNormalVelocityScalar z i j :=
      lt_of_le_of_ne (le_of_not_gt hin) hnonzero.symm
    have hin' : contactNormalVelocityScalar
        (configurationCollisionUpdate z i j ω) i j < 0 := by
      rw [hflip]
      exact neg_neg_of_pos hpos
    simp only [ordinaryIncomingContactPair, ite_eq_left hin', ite_eq_right hin, hnormal,
      configurationCollisionUpdate_apply_first z i j ω hij,
      configurationCollisionUpdate_apply_second z i j ω]

private theorem ordinaryIncomingContactPair_update_disjoint {d N : ℕ} (ε : ℝ)
    (z : Boltzmann.Configuration d N) (i j k l : Fin N)
    (ω : Boltzmann.Velocity d)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    ordinaryIncomingContactPair ε (configurationCollisionUpdate z i j ω) k l =
      ordinaryIncomingContactPair ε z k l := by
  simp only [ordinaryIncomingContactPair, contactNormalVelocityScalar, incomingNormal,
    configurationCollisionUpdate_apply_other z i j k ω hki hkj,
    configurationCollisionUpdate_apply_other z i j l ω hli hlj]
  congr

private theorem activeContact_iff_of_positions_eq {d N : ℕ} {ε : ℝ}
    {z z' : Boltzmann.Configuration d N}
    (hpositions : ∀ i, Boltzmann.position (z i) = Boltzmann.position (z' i))
    (i j : Fin N) : ActiveContact ε z i j ↔ ActiveContact ε z' i j := by
  simp only [ActiveContact, hpositions i, hpositions j]

private theorem ordinaryGluingStep_invariants
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    {z z' : AlexanderOrdinaryConfiguration d N ε}
    (hstep : AlexanderCollisionBoundaryGluingStep ε hε z z') :
    (∀ i, Boltzmann.position (z.1.1 i) = Boltzmann.position (z'.1.1 i)) ∧
    (∀ i j, ActiveContact ε z.1.1 i j →
      ordinaryIncomingContactPair ε z.1.1 i j =
        ordinaryIncomingContactPair ε z'.1.1 i j) ∧
    (∀ i, (∀ j, ¬ ActiveContact ε z.1.1 i j) → z.1.1 i = z'.1.1 i) := by
  rcases hstep with ⟨k, l, ω, hkl, hcontact, rfl⟩
  have hselected : ActiveContact ε z.1.1 k l :=
    ⟨hkl, contactAtNormal_dist hε.le hcontact⟩
  obtain ⟨hmatching, hnoGrazing⟩ := alexanderOrdinaryCollisionState_iff.1 z.2
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (position_configurationCollisionUpdate z.1.1 k l i ω hkl).symm
  · intro i j hactive
    change ordinaryIncomingContactPair ε z.1.1 i j =
      ordinaryIncomingContactPair ε (configurationCollisionUpdate z.1.1 k l ω) i j
    rcases hmatching.eq_or_swap_or_disjoint hselected hactive with
      hsame | hswap | hdisjoint
    · obtain ⟨hi, hj⟩ := hsame
      subst i
      subst j
      exact (ordinaryIncomingContactPair_update_same hε z.1.1 k l ω hkl
        hcontact (hnoGrazing hselected)).symm
    · obtain ⟨hi, hj⟩ := hswap
      subst i
      subst j
      rw [ordinaryIncomingContactPair_swap ε z.1.1 k l,
        ordinaryIncomingContactPair_swap ε
          (configurationCollisionUpdate z.1.1 k l ω) k l,
        ordinaryIncomingContactPair_update_same hε z.1.1 k l ω hkl
          hcontact (hnoGrazing hselected)]
    · rcases hdisjoint with ⟨hik, hil, hjk, hjl⟩
      exact (ordinaryIncomingContactPair_update_disjoint ε z.1.1 k l i j ω
        hik hil hjk hjl).symm
  · intro i hnone
    have hik : i ≠ k := by
      rintro rfl
      exact hnone l hselected
    have hil : i ≠ l := by
      rintro rfl
      exact hnone k (activeContact_symm hselected)
    exact (configurationCollisionUpdate_apply_other z.1.1 k l i ω hik hil).symm

private theorem ordinaryEqvGen_invariants
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    {z z' : AlexanderOrdinaryConfiguration d N ε}
    (hrelated : Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z z') :
    (∀ i, Boltzmann.position (z.1.1 i) = Boltzmann.position (z'.1.1 i)) ∧
    (∀ i j, ActiveContact ε z.1.1 i j →
      ordinaryIncomingContactPair ε z.1.1 i j =
        ordinaryIncomingContactPair ε z'.1.1 i j) ∧
    (∀ i, (∀ j, ¬ ActiveContact ε z.1.1 i j) → z.1.1 i = z'.1.1 i) := by
  induction hrelated with
  | rel z z' hstep => exact ordinaryGluingStep_invariants hstep
  | refl z => exact ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  | symm z z' _ ih =>
    refine ⟨fun i => (ih.1 i).symm, ?_, ?_⟩
    · intro i j hactive
      exact (ih.2.1 i j ((activeContact_iff_of_positions_eq ih.1 i j).2 hactive)).symm
    · intro i hnone
      exact (ih.2.2 i (fun j hactive =>
        hnone j ((activeContact_iff_of_positions_eq ih.1 i j).1 hactive))).symm
  | trans z z' z'' _ _ ih₁ ih₂ =>
    refine ⟨fun i => (ih₁.1 i).trans (ih₂.1 i), ?_, ?_⟩
    · intro i j hactive
      exact (ih₁.2.1 i j hactive).trans
        (ih₂.2.1 i j ((activeContact_iff_of_positions_eq ih₁.1 i j).1 hactive))
    · intro i hnone
      exact (ih₁.2.2 i hnone).trans (ih₂.2.2 i (fun j hactive =>
        hnone j ((activeContact_iff_of_positions_eq ih₁.1 i j).2 hactive)))

/-- A genuine ordinary gluing chain preserves the incoming ordered phase
pair at every active edge.  Pair orientations and disjoint simultaneous
contacts are retained by the invariant. -/
theorem ordinaryIncomingContactPair_eq_of_eqvGen
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    {z z' : AlexanderOrdinaryConfiguration d N ε}
    (hrelated : Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z z')
    (i j : Fin N) (hactive : ActiveContact ε z.1.1 i j) :
    ordinaryIncomingContactPair ε z.1.1 i j =
      ordinaryIncomingContactPair ε z'.1.1 i j :=
  (ordinaryEqvGen_invariants hrelated).2.1 i j hactive

/-- Genuine ordinary gluing preserves the position of every labeled
particle, and therefore preserves the full active contact graph. -/
theorem alexanderOrdinary_position_eq_of_eqvGen
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    {z z' : AlexanderOrdinaryConfiguration d N ε}
    (hrelated : Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z z')
    (i : Fin N) :
    Boltzmann.position (z.1.1 i) = Boltzmann.position (z'.1.1 i) :=
  (ordinaryEqvGen_invariants hrelated).1 i

/-- If a label has no actual active contact partner, a genuine ordinary
gluing chain leaves its entire phase point unchanged. -/
theorem alexanderOrdinary_apply_eq_of_eqvGen_of_noActiveContact
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    {z z' : AlexanderOrdinaryConfiguration d N ε}
    (hrelated : Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z z')
    (i : Fin N) (hnone : ∀ j, ¬ ActiveContact ε z.1.1 i j) :
    z.1.1 i = z'.1.1 i :=
  (ordinaryEqvGen_invariants hrelated).2.2 i hnone

/-- Two strictly incoming ordinary configurations in the same genuine gluing
class are equal as labeled configurations.  Matching and non-grazing are
already part of the ordinary carrier; disjoint simultaneous contacts are
not removed. -/
theorem alexanderOrdinary_eq_of_eqvGen_of_strictIncoming
    {d N : ℕ} {ε : ℝ} {hε : 0 < ε}
    {z z' : AlexanderOrdinaryConfiguration d N ε}
    (hrelated : Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z z')
    (hin : AllActiveContactsStrictIncoming ε z.1.1)
    (hin' : AllActiveContactsStrictIncoming ε z'.1.1) : z = z' := by
  classical
  obtain ⟨hpositions, hpairs, hinactive⟩ := ordinaryEqvGen_invariants hrelated
  apply Subtype.ext
  apply Subtype.ext
  funext i
  by_cases hpartner : ∃ j, ActiveContact ε z.1.1 i j
  · obtain ⟨j, hactive⟩ := hpartner
    have hactive' := (activeContact_iff_of_positions_eq hpositions i j).1 hactive
    have hpair := hpairs i j hactive
    simpa only [ordinaryIncomingContactPair, ite_eq_left (hin hactive),
      ite_eq_left (hin' hactive')] using congrArg Prod.fst hpair
  · exact hinactive i (not_exists.mp hpartner)

/-- The actual quotient projection is injective on the all-strict-incoming
ordinary representatives.  This is an equality theorem for the existing
`EqvGen` quotient, not a cardinality statement. -/
theorem alexanderCollisionQuotientMk_injOn_strictIncoming
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Set.InjOn (alexanderCollisionQuotientMk (d := d) (N := N) hε)
      {z | AllActiveContactsStrictIncoming ε z.1.1} := by
  intro z hin z' hin' heq
  exact alexanderOrdinary_eq_of_eqvGen_of_strictIncoming
    ((alexanderCollisionQuotientMk_eq_iff z z').1 heq) hin hin'

private theorem exists_strictIncoming_on_finset
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (s : Finset (Fin N))
    (z : AlexanderOrdinaryConfiguration d N ε) :
    ∃ z' : AlexanderOrdinaryConfiguration d N ε,
      Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z z' ∧
      ∀ i ∈ s, ∀ j, ActiveContact ε z'.1.1 i j →
        contactNormalVelocityScalar z'.1.1 i j < 0 := by
  classical
  induction s using Finset.induction_on generalizing z with
  | empty =>
    exact ⟨z, Relation.EqvGen.refl z, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨w, hrelated, hready⟩ := ih z
    by_cases hin : ∀ j, ActiveContact ε w.1.1 i j →
        contactNormalVelocityScalar w.1.1 i j < 0
    · refine ⟨w, hrelated, ?_⟩
      intro k hk l hactive
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hin l hactive
      · exact hready k hks l hactive
    · push Not at hin
      obtain ⟨j, hselected, hnonneg⟩ := hin
      obtain ⟨hmatching, hnoGrazing⟩ := alexanderOrdinaryCollisionState_iff.1 w.2
      have hpos : 0 < contactNormalVelocityScalar w.1.1 i j :=
        lt_of_le_of_ne hnonneg (hnoGrazing hselected).symm
      obtain ⟨_, ω, hcontact⟩ :=
        (activeContact_iff_exists_contactAtNormal hε w.1.1 i j).1 hselected
      let w' := alexanderOrdinaryCollisionUpdate hε w i j ω hselected.1 hcontact
      have hstep : AlexanderCollisionBoundaryGluingStep ε hε w w' :=
        ⟨i, j, ω, hselected.1, hcontact, rfl⟩
      refine ⟨w', Relation.EqvGen.trans _ _ _ hrelated
        (Relation.EqvGen.rel _ _ hstep), ?_⟩
      intro k hk l hactive'
      have hactive : ActiveContact ε w.1.1 k l :=
        (activeContact_configurationCollisionUpdate_iff
          w.1.1 i j k l ω hselected.1).1 hactive'
      change contactNormalVelocityScalar (configurationCollisionUpdate w.1.1 i j ω) k l < 0
      rcases Finset.mem_insert.mp hk with hki | hks
      · subst k
        have hlj : l = j := hmatching hactive hselected
        subst l
        rw [contactNormalVelocityScalar_configurationCollisionUpdate_same
          w.1.1 i j ω hselected.1 hcontact]
        exact neg_neg_of_pos hpos
      · have hnegative := hready k hks l hactive
        rcases hmatching.eq_or_swap_or_disjoint hselected hactive with
          hsame | hswap | hdisjoint
        · rcases hsame with ⟨rfl, rfl⟩
          exact False.elim ((not_lt_of_ge hpos.le) hnegative)
        · rcases hswap with ⟨rfl, rfl⟩
          rw [contactNormalVelocityScalar_swap] at hnegative
          exact False.elim ((not_lt_of_ge hpos.le) hnegative)
        · rcases hdisjoint with ⟨hki, hkj, hli, hlj⟩
          rw [contactNormalVelocityScalar_configurationCollisionUpdate_other
            w.1.1 i j k l ω hki hkj hli hlj]
          exact hnegative

/-- Every ordinary collision-gluing class has a genuine representative with
strictly incoming scalar at all active contacts.  Finite label induction
constructs a chain of actual reflections and preserves already normalized
disjoint edges. -/
theorem exists_strictIncoming_eqvGen
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : AlexanderOrdinaryConfiguration d N ε) :
    ∃ z' : AlexanderOrdinaryConfiguration d N ε,
      Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z z' ∧
      AllActiveContactsStrictIncoming ε z'.1.1 := by
  obtain ⟨z', hrelated, hin⟩ := exists_strictIncoming_on_finset hε Finset.univ z
  exact ⟨z', hrelated, fun i j hactive => hin i (Finset.mem_univ i) j hactive⟩

/-- Each class of the existing ordinary collision quotient has exactly one
all-strict-incoming labeled representative.  Existence is by genuine gluing
steps; uniqueness is pulled back through their equivalence closure. -/
theorem existsUnique_strictIncoming_eqvGen
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : AlexanderOrdinaryConfiguration d N ε) :
    ∃! z' : AlexanderOrdinaryConfiguration d N ε,
      Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z z' ∧
      AllActiveContactsStrictIncoming ε z'.1.1 := by
  obtain ⟨z', hrelated, hin⟩ := exists_strictIncoming_eqvGen hε z
  refine ⟨z', ⟨hrelated, hin⟩, ?_⟩
  intro w hw
  exact alexanderOrdinary_eq_of_eqvGen_of_strictIncoming
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hw.1) hrelated) hw.2 hin

end

end Boltzmann.HardSphere
