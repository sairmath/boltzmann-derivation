module

public import Boltzmann.HardSphere.AlexanderMatchingBackwardAnchor
public import Boltzmann.HardSphere.AlexanderMatchingOrdinaryState
public import Boltzmann.HardSphere.AlexanderOneCollisionBoundaryAlgebra
public import Boltzmann.HardSphere.AlexanderOneCollisionPairCongruence

/-!
# The actual backward anchor recovers a matching window's center source

The source is the genuine matching chronology domain of horizon `2 * δ`.
At the literal observation time `δ`, each selected pair is either before
its own root, exactly at it with the incoming phase, or strictly after it.
The first two cases use horizon-free actual contact-root algebra, including
zero remaining time. Only the strict-after case uses the old positive-root
one-collision inverse theorem.

A private one-pair calculation concerns its own independent candidate.
Its conclusions are transferred to the true matching center only through
the actual selected coordinate equalities. In particular the complete
matching center is never identified with a single-pair branch: unrelated
particles keep their own matching edges and common clock.

The resulting center membership in the literal ordinary `U0` and actual
identity `Hδ(Y) = W` are derived, not supplied as premises. Empty matching,
coincident disjoint roots, pair orientations and the center incoming value
are retained. No quotient image, open mapping or global flow claim occurs.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped InnerProductSpace

private theorem scalar_negative_of_nonnegative_rawRoot
    {d N : ℕ} (ε : ℝ) (Z : Boltzmann.Configuration d N) (i j : Fin N)
    (speed : 0 < ‖oneCollisionRelativeVelocity i j Z‖ ^ 2)
    (discriminant : 0 < affineCollisionDiscriminant ε (oneCollisionRelativePosition i j Z)
      (oneCollisionRelativeVelocity i j Z))
    (root : 0 ≤ oneCollisionTime ε i j Z) : contactNormalVelocityScalar Z i j < 0 := by
  have radial := affineFirstCollisionTime_radial ε (oneCollisionRelativePosition i j Z)
    (oneCollisionRelativeVelocity i j Z) speed
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at radial
  change contactNormalVelocityScalar Z i j +
      oneCollisionTime ε i j Z * ‖oneCollisionRelativeVelocity i j Z‖ ^ 2 =
    -Real.sqrt (affineCollisionDiscriminant ε (oneCollisionRelativePosition i j Z)
      (oneCollisionRelativeVelocity i j Z)) at radial
  have termNonnegative := mul_nonneg root speed.le
  have squareRootPositive := Real.sqrt_pos.mpr discriminant
  linarith

private theorem singlePair_center_before_or_at
    {d N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (i j : Fin N)
    (W : Boltzmann.Configuration d N)
    (domain : W ∈ oneCollisionDomain ε (2 * δ) i j)
    (before : δ ≤ oneCollisionTime ε i j W) :
    let X := oneCollisionRealCandidate ε i j W δ
    X ∈ matchingBackwardAnchorEdgeDomain ε δ i j ∧
      (if contactNormalVelocityScalar X i j < 0 then configurationFreeTransport (-δ) X
      else oneCollisionInverse ε δ i j X) = W := by
  let X := oneCollisionRealCandidate ε i j W δ
  change X ∈ matchingBackwardAnchorEdgeDomain ε δ i j ∧
    (if contactNormalVelocityScalar X i j < 0 then configurationFreeTransport (-δ) X
    else oneCollisionInverse ε δ i j X) = W
  have actual : X = configurationFreeTransport δ W :=
    oneCollisionRealCandidate_eq_incoming ε i j W before
  have selected := oneCollisionDomain_precollisional hε i j W domain
  have transported (k : Fin N) :
      freeTransport (oneCollisionTime ε i j W - δ) (X k) =
        freeTransport (oneCollisionTime ε i j W) (W k) := by
    rw [actual]
    change freeTransport (oneCollisionTime ε i j W - δ) (freeTransport δ (W k)) = _
    rw [← freeTransport_add, sub_add_cancel]
  have contact : ContactAtNormal ε
      (freeTransport (oneCollisionTime ε i j W - δ) (X i)).1
      (freeTransport (oneCollisionTime ε i j W - δ) (X j)).1
      (oneCollisionNormal ε i j W) := by
    simpa only [transported i, transported j, Boltzmann.position] using selected.1.1
  have incoming : collisionCoefficient (X i).2 (X j).2 (oneCollisionNormal ε i j W) < 0 := by
    simpa only [actual, configurationFreeTransport, freeTransport] using selected.2
  have raw := oneCollision_rawData_of_strictContact hε X i j
    (oneCollisionNormal ε i j W) contact incoming
  have rootNonnegative : 0 ≤ oneCollisionTime ε i j X := by
    rw [raw.1]
    exact sub_nonneg.mpr before
  have negative := scalar_negative_of_nonnegative_rawRoot ε X i j
    raw.2.2.1 raw.2.2.2 rootNonnegative
  have rootBeforeOffset : oneCollisionTime ε i j X < δ := by
    rw [raw.1]
    linarith only [domain.2.2.2]
  refine ⟨⟨raw.2.2.1, raw.2.2.2, Or.inl ⟨negative, rootBeforeOffset⟩⟩, ?_⟩
  rw [ite_eq_left negative, actual]
  funext k
  change freeTransport (-δ) (freeTransport δ (W k)) = W k
  rw [← freeTransport_add, neg_add_cancel, freeTransport_zero]

private theorem singlePair_center_backward
    {d N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (i j : Fin N) (hij : i ≠ j)
    (W : Boltzmann.Configuration d N)
    (domain : W ∈ oneCollisionDomain ε (2 * δ) i j) :
    let X := oneCollisionRealCandidate ε i j W δ
    X ∈ matchingBackwardAnchorEdgeDomain ε δ i j ∧
      (if contactNormalVelocityScalar X i j < 0 then configurationFreeTransport (-δ) X
      else oneCollisionInverse ε δ i j X) = W := by
  rcases lt_trichotomy δ (oneCollisionTime ε i j W) with before | atRoot | after
  · exact singlePair_center_before_or_at hε i j W domain before.le
  · exact singlePair_center_before_or_at hε i j W domain atRoot.le
  · have shortDomain : W ∈ oneCollisionDomain ε δ i j :=
      ⟨domain.1, domain.2.1, domain.2.2.1, after⟩
    have selected := oneCollisionDomain_precollisional hε i j W shortDomain
    have actual : oneCollisionRealCandidate ε i j W δ = oneCollisionBranch ε δ i j W := by
      rw [oneCollisionRealCandidate_eq_outgoing ε i j W after]
      exact (oneCollisionBranch_raw_eq_of_strictContact hε W i j hij
        (oneCollisionNormal ε i j W) selected.1.1 selected.2).symm
    let B := oneCollisionBranch ε δ i j W
    have reverseDomain : reverseConfigurationVelocities B ∈ oneCollisionDomain ε δ i j :=
      (oneCollisionBranch_reverse_data hε i j hij W shortDomain).2.2
    have reversedNegative := scalar_negative_of_nonnegative_rawRoot ε
      (reverseConfigurationVelocities B) i j reverseDomain.1 reverseDomain.2.1
      reverseDomain.2.2.1.le
    have positive : 0 < contactNormalVelocityScalar B i j := by
      rw [contactNormalVelocityScalar_reverse B i j] at reversedNegative
      linarith
    have speed : 0 < ‖oneCollisionRelativeVelocity i j B‖ ^ 2 := by
      rw [← oneCollisionRelativeSpeed_sq_reverse B i j]
      exact reverseDomain.1
    have discriminant : 0 < affineCollisionDiscriminant ε (oneCollisionRelativePosition i j B)
        (oneCollisionRelativeVelocity i j B) := by
      rw [← oneCollisionDiscriminant_reverse ε B i j]
      exact reverseDomain.2.1
    change oneCollisionRealCandidate ε i j W δ ∈ matchingBackwardAnchorEdgeDomain ε δ i j ∧
      (if contactNormalVelocityScalar (oneCollisionRealCandidate ε i j W δ) i j < 0 then
        configurationFreeTransport (-δ) (oneCollisionRealCandidate ε i j W δ)
      else oneCollisionInverse ε δ i j (oneCollisionRealCandidate ε i j W δ)) = W
    rw [actual]
    refine ⟨⟨speed, discriminant, Or.inr ⟨positive, reverseDomain.2.2.2⟩⟩, ?_⟩
    rw [ite_eq_right (not_lt_of_ge positive.le)]
    exact oneCollisionInverse_leftInverse hε i j hij W shortDomain

private theorem edgeDomain_of_selected_pair_eq
    {d N : ℕ} {ε δ : ℝ} (i j : Fin N) (Y X : Boltzmann.Configuration d N)
    (first : Y i = X i) (second : Y j = X j)
    (member : X ∈ matchingBackwardAnchorEdgeDomain ε δ i j) :
    Y ∈ matchingBackwardAnchorEdgeDomain ε δ i j := by
  simpa only [matchingBackwardAnchorEdgeDomain, mem_ofPred_eq, oneCollisionTime,
    oneCollisionRelativePosition, oneCollisionRelativeVelocity,
    reverseConfigurationVelocities, contactNormalVelocityScalar,
    Boltzmann.position, Boltzmann.velocity, first, second] using member

private theorem signBranch_apply_eq_of_selected_pair_eq
    {d N : ℕ} (ε δ : ℝ) (i j k : Fin N) (Y X : Boltzmann.Configuration d N)
    (first : Y i = X i) (second : Y j = X j) (selected : k = i ∨ k = j) :
    (if contactNormalVelocityScalar Y i j < 0 then configurationFreeTransport (-δ) Y
      else oneCollisionInverse ε δ i j Y) k =
    (if contactNormalVelocityScalar X i j < 0 then configurationFreeTransport (-δ) X
      else oneCollisionInverse ε δ i j X) k := by
  have scalar : contactNormalVelocityScalar Y i j = contactNormalVelocityScalar X i j := by
    unfold contactNormalVelocityScalar Boltzmann.position Boltzmann.velocity
    rw [first, second]
  rw [scalar]
  by_cases incoming : contactNormalVelocityScalar X i j < 0
  · simp only [ite_eq_left incoming]
    have phase : Y k = X k := by
      rcases selected with rfl | rfl
      · exact first
      · exact second
    change freeTransport (-δ) (Y k) = freeTransport (-δ) (X k)
    rw [phase]
  · simp only [ite_eq_right incoming]
    exact oneCollisionInverse_apply_eq_of_pair_eq ε δ i j k Y X first second selected

/-- The literal ordinary midpoint of every genuine `2 * δ` matching
window lies in the exact backward-anchor test domain. At a selected root
equal to `δ`, the value remains incoming and its raw future root is zero;
only strictly earlier selected collisions use the reversed-root branch. -/
theorem matchingOrdinaryConfigurationAt_center_mem_backwardAnchorTestDomain
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M) :
    matchingOrdinaryConfigurationAt M W ⟨δ, hδ.le, by linarith⟩ ∈
      matchingBackwardAnchorTestDomain ε δ M := by
  let t : Icc (0 : ℝ) (2 * δ) := ⟨δ, hδ.le, by linarith⟩
  let Y := matchingOrdinaryConfigurationAt M W t
  change Y ∈ matchingBackwardAnchorTestDomain ε δ M
  refine ⟨?_, ?_⟩
  · intro i j distinct other
    change ε < dist (matchingRealCandidate ε M W.1 δ i).1
      (matchingRealCandidate ε M W.1 δ j).1
    exact matchingChronologyDomain_other_strictSeparation W.property t.property i j distinct other
  · intro e
    let X := oneCollisionRealCandidate ε (M.left e) (M.right e) W.1 δ
    have first : Y.1.1 (M.left e) = X (M.left e) :=
      matchingRealCandidate_apply_left ε M W.1 δ e
    have second : Y.1.1 (M.right e) = X (M.right e) :=
      matchingRealCandidate_apply_right ε M W.1 δ e
    have single := singlePair_center_backward hε (M.left e) (M.right e)
      (M.left_ne_right e) W.1 (W.property.2.2.1 e)
    exact edgeDomain_of_selected_pair_eq (M.left e) (M.right e) Y.1.1 X
      first second single.1

/-- The actual backward anchor of the literal matching midpoint is
exactly its supplied initial configuration. Every transfer from a
one-pair calculation uses only that pair's actual coordinates; unrelated
matching edges are never collapsed to a whole single-pair branch. -/
theorem matchingBackwardAnchor_matchingOrdinaryConfigurationAt_center
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m)
    (W : matchingChronologyDomain (d := d) ε (2 * δ) M) :
    matchingBackwardAnchor ε δ M
      (matchingOrdinaryConfigurationAt M W ⟨δ, hδ.le, by linarith⟩) =
      (W : Boltzmann.Configuration d N) := by
  let t : Icc (0 : ℝ) (2 * δ) := ⟨δ, hδ.le, by linarith⟩
  let Y := matchingOrdinaryConfigurationAt M W t
  change matchingBackwardAnchor ε δ M Y = (W : Boltzmann.Configuration d N)
  funext k
  by_cases hasEdge : ∃ e, M.Contains e k
  · obtain ⟨e, contains⟩ := hasEdge
    let X := oneCollisionRealCandidate ε (M.left e) (M.right e) W.1 δ
    have first : Y.1.1 (M.left e) = X (M.left e) :=
      matchingRealCandidate_apply_left ε M W.1 δ e
    have second : Y.1.1 (M.right e) = X (M.right e) :=
      matchingRealCandidate_apply_right ε M W.1 δ e
    have single := singlePair_center_backward hε (M.left e) (M.right e)
      (M.left_ne_right e) W.1 (W.property.2.2.1 e)
    rw [matchingBackwardAnchor_apply_of_contains ε δ M Y e k contains]
    calc
      (if contactNormalVelocityScalar Y.1.1 (M.left e) (M.right e) < 0 then
        configurationFreeTransport (-δ) Y.1.1
      else oneCollisionInverse ε δ (M.left e) (M.right e) Y.1.1) k =
          (if contactNormalVelocityScalar X (M.left e) (M.right e) < 0 then
            configurationFreeTransport (-δ) X
          else oneCollisionInverse ε δ (M.left e) (M.right e) X) k :=
        signBranch_apply_eq_of_selected_pair_eq ε δ (M.left e) (M.right e) k
          Y.1.1 X first second contains
      _ = W.1 k := congrArg (fun Z : Boltzmann.Configuration d N => Z k) single.2
  · have unused := not_exists.mp hasEdge
    rw [matchingBackwardAnchor_apply_unused ε δ M Y k unused]
    have actual : Y.1.1 k = freeTransport δ (W.1 k) :=
      matchingRealCandidate_apply_unused ε M W.1 δ k unused
    change freeTransport (-δ) (Y.1.1 k) = W.1 k
    rw [actual, ← freeTransport_add, neg_add_cancel, freeTransport_zero]

end Boltzmann.HardSphere
