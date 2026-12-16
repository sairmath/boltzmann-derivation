module

public import Boltzmann.HardSphere.AlexanderMatchingChronologyDomain
public import Boltzmann.HardSphere.AlexanderOrdinaryIncomingNormalForm

/-!
# Ordinary incoming states of the actual matching candidate

Every contact on the closed physical horizon is an actual selected edge
at its genuine smaller root. Endpoint injectivity gives matching, while
the exact incoming root value and strictly negative geometric coefficient
give nongrazing and strict incoming orientation. Distinct edges may have
the same real collision time. Neither a local original certificate nor
any global existence or no-simultaneity premise is used.

The resulting lift uses the existing ordinary nonoverlap carrier and its
actual quotient projection. Continuity of that quotient-valued evaluation
as initial data vary remains a separate gluing theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic

/-- Two unordered selected edges sharing a label have the same partner,
by actual endpoint injectivity. No event order or counting is involved. -/
theorem CollisionLabelMatching.selected_partner_unique {N m : ℕ}
    (M : CollisionLabelMatching N m) {i j k : Fin N}
    (first : M.Selected i j) (second : M.Selected i k) : j = k := by
  obtain ⟨distinctIJ, e, ie, je⟩ := first
  obtain ⟨distinctIK, f, if', kf⟩ := second
  have equal := M.contains_unique ie if'
  subst f
  rcases ie with hi | hi <;> rcases je with hj | hj <;> rcases kf with hk | hk
  all_goals first
    | exact hj.trans hk.symm
    | exact False.elim (distinctIJ (hi.trans hj.symm))
    | exact False.elim (distinctIK (hi.trans hk.symm))

/-- Every active geometric contact of the displayed candidate belongs
to the same literal label matching on the entire closed horizon. -/
theorem matchingChronologyDomain_activeContactsFormMatching
    {d N m : ℕ} {ε T t : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ActiveContactsFormMatching ε (matchingRealCandidate ε M Z t) := by
  intro i j k first second
  obtain ⟨e, pairE, _rootE⟩ :=
    (matchingChronologyDomain_contact_iff member ht i j first.1).mp first.2
  obtain ⟨f, pairF, _rootF⟩ :=
    (matchingChronologyDomain_contact_iff member ht i k second.1).mp second.2
  exact M.selected_partner_unique
    ((M.selected_iff_exists_edge i j).mpr ⟨e, pairE⟩)
    ((M.selected_iff_exists_edge i k).mpr ⟨f, pairF⟩)

/-- At every actual contact the real-time candidate retains the strictly
incoming phase. The exact scalar is independent of swapping the labels;
no tie exclusion is needed for the other disjoint edges. -/
theorem matchingChronologyDomain_allActiveContactsStrictIncoming
    {d N m : ℕ} {ε T t : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M)
    (ht : t ∈ Icc (0 : ℝ) T) :
    AllActiveContactsStrictIncoming ε (matchingRealCandidate ε M Z t) := by
  have edgeNegative (e : Fin m) :
      contactNormalVelocityScalar
        (matchingRealCandidate ε M Z (oneCollisionTime ε (M.left e) (M.right e) Z))
        (M.left e) (M.right e) < 0 := by
    have collision := matchingRealCandidate_selectedCollision member.1 M Z e (member.2.2.1 e)
    rw [contactNormalVelocityScalar_eq_mul_collisionCoefficient
      _ _ _ _ collision.contact]
    apply mul_neg_of_pos_of_neg member.1
    simpa only [Boltzmann.velocity, matchingRealCandidate_apply_left,
      matchingRealCandidate_apply_right, oneCollisionRealCandidate_at_root,
      configurationFreeTransport, freeTransport] using
      (oneCollisionDomain_precollisional member.1 (M.left e) (M.right e) Z
        (member.2.2.1 e)).2
  intro i j active
  obtain ⟨e, pair, atRoot⟩ :=
    (matchingChronologyDomain_contact_iff member ht i j active.1).mp active.2
  rw [atRoot]
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact edgeNegative e
  · rw [contactNormalVelocityScalar_swap]
    exact edgeNegative e

/-- Ordinary collision-state membership follows from the proved actual
matching and incoming inequalities. It is not a supplied realization
certificate or a restriction excluding simultaneous matching contacts. -/
theorem matchingChronologyDomain_alexanderOrdinaryCollisionState
    {d N m : ℕ} {ε T t : ℝ} {M : CollisionLabelMatching N m}
    {Z : Boltzmann.Configuration d N}
    (member : Z ∈ matchingChronologyDomain ε T M)
    (ht : t ∈ Icc (0 : ℝ) T) :
    AlexanderOrdinaryCollisionState ε (matchingRealCandidate ε M Z t) := by
  apply alexanderOrdinaryCollisionState_iff.mpr
  refine ⟨matchingChronologyDomain_activeContactsFormMatching member ht, ?_⟩
  intro i j active
  exact (matchingChronologyDomain_allActiveContactsStrictIncoming member ht active).ne

/-- The actual candidate lifted into the existing double-subtype ordinary
nonoverlap carrier on its exact geometric domain and closed real window. -/
def matchingOrdinaryConfigurationAt {d N m : ℕ} {ε T : ℝ}
    (M : CollisionLabelMatching N m) (Z : matchingChronologyDomain (d := d) ε T M)
    (t : Icc (0 : ℝ) T) : AlexanderOrdinaryConfiguration d N ε :=
  ⟨⟨matchingRealCandidate ε M Z t,
      matchingChronologyDomain_nonoverlap Z.property t.property⟩,
    matchingChronologyDomain_alexanderOrdinaryCollisionState Z.property t.property⟩

/-- The ordinary lift preserves every actual labeled phase coordinate. -/
theorem coe_matchingOrdinaryConfigurationAt {d N m : ℕ} {ε T : ℝ}
    (M : CollisionLabelMatching N m) (Z : matchingChronologyDomain (d := d) ε T M)
    (t : Icc (0 : ℝ) T) :
    (matchingOrdinaryConfigurationAt M Z t).1.1 = matchingRealCandidate ε M Z t := rfl

/-- Actual matching evaluation in the same ordinary collision quotient;
no alternative quotient relation or incoming-section topology is used. -/
def matchingCollisionQuotientAt {d N m : ℕ} {ε T : ℝ} (hε : 0 < ε)
    (M : CollisionLabelMatching N m) (Z : matchingChronologyDomain (d := d) ε T M)
    (t : Icc (0 : ℝ) T) : AlexanderCollisionQuotient d N ε hε :=
  alexanderCollisionQuotientMk hε (matchingOrdinaryConfigurationAt M Z t)

end Boltzmann.HardSphere
