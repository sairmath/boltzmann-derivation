module

public import Boltzmann.HardSphere.AlexanderMatchingBackwardAnchor
public import Boltzmann.HardSphere.AlexanderOneCollisionBoundaryAlgebra
public import Boltzmann.HardSphere.AlexanderOneCollisionPairCongruence

/-!
# The actual backward-anchor tests and values respect collision gluing

An actual ordinary reflection inside the backward-anchor test carrier must
use a selected matching edge: every unselected pair is strictly separated.
At that edge the two strict scalar signs exchange.  The actual incoming or
reversed incoming root is zero, and the raw inverse recovers exactly the
other reflected representative before backward free transport.

All other matching edges have unchanged input phases by endpoint
injectivity.  Their tests and selected inverse coordinates are consequently
unchanged.  Both pair orientations, simultaneous disjoint contacts and
unused labels are retained.  The resulting equivalence-generation argument
proves saturation and anchor invariance; neither is an input premise.

This module does not assert that any anchor belongs to a forward chronology
domain, nor does it assert a quotient homeomorphism or a physical trajectory
reconstruction.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Boltzmann.Kinetic

private theorem backwardAnchorEdgeDomain_congr
    {d N : ℕ} (ε δ : ℝ) (i j : Fin N)
    (W Z : Boltzmann.Configuration d N) (first : W i = Z i) (second : W j = Z j) :
    W ∈ matchingBackwardAnchorEdgeDomain ε δ i j ↔
      Z ∈ matchingBackwardAnchorEdgeDomain ε δ i j := by
  simp only [matchingBackwardAnchorEdgeDomain, Set.mem_ofPred_eq,
    contactNormalVelocityScalar, oneCollisionTime,
    oneCollisionRelativePosition, oneCollisionRelativeVelocity,
    reverseConfigurationVelocities, first, second]

private theorem backwardAnchorEdge_apply_congr
    {d N : ℕ} (ε δ : ℝ) (i j k : Fin N)
    (W Z : Boltzmann.Configuration d N) (first : W i = Z i) (second : W j = Z j)
    (selected : k = i ∨ k = j) :
    (if contactNormalVelocityScalar W i j < 0 then configurationFreeTransport (-δ) W
      else oneCollisionInverse ε δ i j W) k =
    (if contactNormalVelocityScalar Z i j < 0 then configurationFreeTransport (-δ) Z
      else oneCollisionInverse ε δ i j Z) k := by
  have scalar : contactNormalVelocityScalar W i j = contactNormalVelocityScalar Z i j := by
    simp only [contactNormalVelocityScalar, first, second]
  rw [scalar]
  by_cases incoming : contactNormalVelocityScalar Z i j < 0
  · simp only [ite_eq_left incoming]
    rcases selected with atFirst | atSecond
    · subst k
      change freeTransport (-δ) (W i) = freeTransport (-δ) (Z i)
      rw [first]
    · subst k
      change freeTransport (-δ) (W j) = freeTransport (-δ) (Z j)
      rw [second]
  · simp only [ite_eq_right incoming]
    exact oneCollisionInverse_apply_eq_of_pair_eq ε δ i j k W Z first second selected

private theorem backwardAnchorEdge_update
    {d N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (Z : Boltzmann.Configuration d N) (i j : Fin N) (hij : i ≠ j)
    (ω : Boltzmann.Velocity d)
    (contact : ContactAtNormal ε (Z i).1 (Z j).1 ω)
    (member : Z ∈ matchingBackwardAnchorEdgeDomain ε δ i j) :
    configurationCollisionUpdate Z i j ω ∈ matchingBackwardAnchorEdgeDomain ε δ i j ∧
    (if contactNormalVelocityScalar (configurationCollisionUpdate Z i j ω) i j < 0 then
        configurationFreeTransport (-δ) (configurationCollisionUpdate Z i j ω)
      else oneCollisionInverse ε δ i j (configurationCollisionUpdate Z i j ω)) =
      (if contactNormalVelocityScalar Z i j < 0 then configurationFreeTransport (-δ) Z
        else oneCollisionInverse ε δ i j Z) := by
  let W := configurationCollisionUpdate Z i j ω
  have contactW : ContactAtNormal ε (W i).1 (W j).1 ω := by
    change ContactAtNormal ε (configurationCollisionUpdate Z i j ω i).1
      (configurationCollisionUpdate Z i j ω j).1 ω
    rw [configurationCollisionUpdate_apply_first _ _ _ _ hij,
      configurationCollisionUpdate_apply_second]
    exact contact
  have scalar : contactNormalVelocityScalar Z i j =
      ε * collisionCoefficient (Z i).2 (Z j).2 ω :=
    contactNormalVelocityScalar_eq_mul_collisionCoefficient Z i j ω contact
  have scalarW : contactNormalVelocityScalar W i j = -contactNormalVelocityScalar Z i j :=
    contactNormalVelocityScalar_configurationCollisionUpdate_same Z i j ω hij contact
  have coefficientW : collisionCoefficient (W i).2 (W j).2 ω =
      -collisionCoefficient (Z i).2 (Z j).2 ω := by
    change collisionCoefficient (configurationCollisionUpdate Z i j ω i).2
      (configurationCollisionUpdate Z i j ω j).2 ω = _
    rw [configurationCollisionUpdate_apply_first _ _ _ _ hij,
      configurationCollisionUpdate_apply_second]
    exact collisionCoefficient_post (Z i).2 (Z j).2 ω contact.2
  rcases member.2.2 with incoming | outgoing
  · have coefficient : collisionCoefficient (Z i).2 (Z j).2 ω < 0 := by
      nlinarith only [hε, scalar, incoming.1]
    have positive : 0 < contactNormalVelocityScalar W i j := by
      rw [scalarW]
      exact neg_pos.mpr incoming.1
    have outgoingW : 0 < collisionCoefficient (W i).2 (W j).2 ω := by
      rw [coefficientW]
      exact neg_pos.mpr coefficient
    have data := oneCollision_reversed_rawData_of_strictOutgoingContact hε W i j ω
      contactW outgoingW
    constructor
    · change W ∈ matchingBackwardAnchorEdgeDomain ε δ i j
      refine ⟨?_, ?_, Or.inr ⟨positive, ?_⟩⟩
      · simpa only [oneCollisionRelativeSpeed_sq_reverse W i j] using data.2.2.1
      · simpa only [oneCollisionDiscriminant_reverse ε W i j] using data.2.2.2
      · rw [data.1]
        exact hδ
    · change (if contactNormalVelocityScalar W i j < 0 then configurationFreeTransport (-δ) W
        else oneCollisionInverse ε δ i j W) = _
      rw [ite_eq_right (not_lt_of_ge positive.le), ite_eq_left incoming.1]
      exact oneCollisionInverse_collisionUpdate_of_strictIncomingContact hε Z i j hij ω
        contact coefficient
  · have coefficient : 0 < collisionCoefficient (Z i).2 (Z j).2 ω := by
      nlinarith only [hε, scalar, outgoing.1]
    have negative : contactNormalVelocityScalar W i j < 0 := by
      rw [scalarW]
      exact neg_neg_of_pos outgoing.1
    have incomingW : collisionCoefficient (W i).2 (W j).2 ω < 0 := by
      rw [coefficientW]
      exact neg_neg_of_pos coefficient
    have data := oneCollision_rawData_of_strictContact_zero hε W i j ω contactW incomingW
    constructor
    · change W ∈ matchingBackwardAnchorEdgeDomain ε δ i j
      refine ⟨data.2.2.1, data.2.2.2, Or.inl ⟨negative, ?_⟩⟩
      rw [data.1]
      exact hδ
    · change (if contactNormalVelocityScalar W i j < 0 then configurationFreeTransport (-δ) W
        else oneCollisionInverse ε δ i j W) = _
      rw [ite_eq_left negative, ite_eq_right (not_lt_of_ge outgoing.1.le)]
      exact (oneCollisionInverse_eq_of_strictOutgoingContact hε Z i j hij ω contact coefficient).symm

/-- A genuine reflection on a selected matching edge preserves the exact
ordinary test carrier and every coordinate of its actual backward anchor.
Both incoming and outgoing contacts are admitted, with the actual zero-root
boundary algebra supplying the reflected coordinate comparison. -/
theorem matchingBackwardAnchor_invariants_of_selected_update
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m) (z : AlexanderOrdinaryConfiguration d N ε)
    (member : z ∈ matchingBackwardAnchorTestDomain ε δ M)
    (e : Fin m) (ω : Boltzmann.Velocity d)
    (contact : ContactAtNormal ε (z.1.1 (M.left e)).1 (z.1.1 (M.right e)).1 ω) :
    let w := alexanderOrdinaryCollisionUpdate hε z (M.left e) (M.right e) ω
      (M.left_ne_right e) contact
    w ∈ matchingBackwardAnchorTestDomain ε δ M ∧
      matchingBackwardAnchor ε δ M w = matchingBackwardAnchor ε δ M z := by
  classical
  let w := alexanderOrdinaryCollisionUpdate hε z (M.left e) (M.right e) ω
    (M.left_ne_right e) contact
  have own := backwardAnchorEdge_update hε hδ z.1.1 (M.left e) (M.right e)
    (M.left_ne_right e) ω contact (member.2 e)
  have position (k : Fin N) : (w.1.1 k).1 = (z.1.1 k).1 :=
    position_configurationCollisionUpdate z.1.1 (M.left e) (M.right e) k ω (M.left_ne_right e)
  have unchangedOutside (k : Fin N) (outside : ¬ M.Contains e k) :
      w.1.1 k = z.1.1 k := by
    change configurationCollisionUpdate z.1.1 (M.left e) (M.right e) ω k = z.1.1 k
    exact configurationCollisionUpdate_apply_other _ _ _ _ _
      (fun equal => outside (Or.inl equal)) (fun equal => outside (Or.inr equal))
  have unchanged (f : Fin m) (different : f ≠ e) (k : Fin N) (contains : M.Contains f k) :
      w.1.1 k = z.1.1 k := by
    apply unchangedOutside k
    intro other
    exact different (M.contains_unique contains other)
  change w ∈ matchingBackwardAnchorTestDomain ε δ M ∧
    matchingBackwardAnchor ε δ M w = matchingBackwardAnchor ε δ M z
  constructor
  · constructor
    · intro i j distinct other
      simpa only [position i, position j] using member.1 i j distinct other
    · intro f
      by_cases same : f = e
      · subst f
        exact own.1
      · exact (backwardAnchorEdgeDomain_congr ε δ (M.left f) (M.right f) w.1.1 z.1.1
          (unchanged f same (M.left f) (Or.inl rfl))
          (unchanged f same (M.right f) (Or.inr rfl))).mpr (member.2 f)
  · funext k
    by_cases selected : ∃ f, M.Contains f k
    · obtain ⟨f, contains⟩ := selected
      rw [matchingBackwardAnchor_apply_of_contains ε δ M w f k contains,
        matchingBackwardAnchor_apply_of_contains ε δ M z f k contains]
      by_cases same : f = e
      · subst f
        exact congrFun own.2 k
      · exact backwardAnchorEdge_apply_congr ε δ (M.left f) (M.right f) k w.1.1 z.1.1
          (unchanged f same (M.left f) (Or.inl rfl))
          (unchanged f same (M.right f) (Or.inr rfl)) contains
    · have unused := not_exists.mp selected
      rw [matchingBackwardAnchor_apply_unused ε δ M w k unused,
        matchingBackwardAnchor_apply_unused ε δ M z k unused]
      change freeTransport (-δ) (w.1.1 k) = freeTransport (-δ) (z.1.1 k)
      rw [unchangedOutside k (unused e)]

private theorem backwardAnchor_step_of_mem
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    {z w : AlexanderOrdinaryConfiguration d N ε}
    (step : AlexanderCollisionBoundaryGluingStep ε hε z w)
    (member : z ∈ matchingBackwardAnchorTestDomain ε δ M) :
    w ∈ matchingBackwardAnchorTestDomain ε δ M ∧
      matchingBackwardAnchor ε δ M w = matchingBackwardAnchor ε δ M z := by
  rcases step with ⟨i, j, ω, distinct, contact, rfl⟩
  have selected : M.Selected i j := by
    by_contra other
    have strict := member.1 i j distinct other
    have distance : dist (z.1.1 i).1 (z.1.1 j).1 = ε :=
      contactAtNormal_dist hε.le contact
    rw [distance] at strict
    exact (lt_irrefl ε) strict
  obtain ⟨e, oriented | swapped⟩ := (M.selected_iff_exists_edge i j).mp selected
  · obtain ⟨rfl, rfl⟩ := oriented
    exact matchingBackwardAnchor_invariants_of_selected_update hε hδ M z member e ω contact
  · obtain ⟨rfl, rfl⟩ := swapped
    have contact' : ContactAtNormal ε (z.1.1 (M.left e)).1
        (z.1.1 (M.right e)).1 (-ω) := contactAtNormal_swap_neg contact
    have same : alexanderOrdinaryCollisionUpdate hε z (M.right e) (M.left e) ω distinct contact =
        alexanderOrdinaryCollisionUpdate hε z (M.left e) (M.right e) (-ω)
          (M.left_ne_right e) contact' := by
      apply Subtype.ext
      apply Subtype.ext
      change configurationCollisionUpdate z.1.1 (M.right e) (M.left e) ω =
        configurationCollisionUpdate z.1.1 (M.left e) (M.right e) (-ω)
      simpa only [neg_neg] using
        configurationCollisionUpdate_swap_neg z.1.1 (M.left e) (M.right e) (-ω)
          (M.left_ne_right e)
    rw [same]
    exact matchingBackwardAnchor_invariants_of_selected_update hε hδ M z member e (-ω) contact'

/-- The exact test carrier is invariant in both directions under one
actual ordinary gluing step, and its backward anchor has the same literal
configuration value on the two representatives. The reflected pair is
derived to be selected from the strict unselected-distance tests. -/
theorem matchingBackwardAnchor_invariants_of_step
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    {z w : AlexanderOrdinaryConfiguration d N ε}
    (step : AlexanderCollisionBoundaryGluingStep ε hε z w) :
    (z ∈ matchingBackwardAnchorTestDomain ε δ M ↔
      w ∈ matchingBackwardAnchorTestDomain ε δ M) ∧
    (z ∈ matchingBackwardAnchorTestDomain ε δ M →
      matchingBackwardAnchor ε δ M w = matchingBackwardAnchor ε δ M z) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro member
    exact (backwardAnchor_step_of_mem hε hδ M step member).1
  · intro member
    exact (backwardAnchor_step_of_mem hε hδ M
      (alexanderCollisionBoundaryGluingStep_symm step) member).1
  · intro member
    exact (backwardAnchor_step_of_mem hε hδ M step member).2

/-- Actual equivalence generation preserves membership in `U0` and the
literal backward-anchor value. Symmetry uses genuine step involution and
transitivity uses the proved intermediate membership, not an assumed
saturated carrier or quotient-level equality premise. -/
theorem matchingBackwardAnchor_invariants_of_eqvGen
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    {z w : AlexanderOrdinaryConfiguration d N ε}
    (related : Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z w) :
    (z ∈ matchingBackwardAnchorTestDomain ε δ M ↔
      w ∈ matchingBackwardAnchorTestDomain ε δ M) ∧
    (z ∈ matchingBackwardAnchorTestDomain ε δ M →
      matchingBackwardAnchor ε δ M w = matchingBackwardAnchor ε δ M z) := by
  induction related with
  | rel z w step => exact matchingBackwardAnchor_invariants_of_step hε hδ M step
  | refl z => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm z w _related ih =>
    exact ⟨ih.1.symm, fun member => (ih.2 (ih.1.mpr member)).symm⟩
  | trans z w q _first _second firstIH secondIH =>
    exact ⟨firstIH.1.trans secondIH.1,
      fun member => (secondIH.2 (firstIH.1.mp member)).trans (firstIH.2 member)⟩

end Boltzmann.HardSphere
