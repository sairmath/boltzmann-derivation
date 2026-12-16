module

public import Boltzmann.HardSphere.AlexanderMatchingBackwardAnchor
public import Boltzmann.HardSphere.AlexanderMatchingOrdinaryState
public import Boltzmann.HardSphere.AlexanderMatchingBoundaryUpdates
public import Boltzmann.HardSphere.AlexanderOneCollisionBoundaryAlgebra
public import Boltzmann.HardSphere.AlexanderOneCollisionPairCongruence
public import Boltzmann.HardSphere.AlexanderOneCollisionRootNonnegative

/-!
# Actual quotient reconstruction from the literal backward anchor

On the ordinary backward test carrier, nonoverlap and the strict radial
sign make the relevant actual smaller root nonnegative. An incoming edge
is recovered by backward free transport and the shifted root `δ + τ`.
An outgoing edge whose reversed root is strictly positive uses the genuine
positive-domain inverse. When that reversed root is zero, the candidate
at the center is instead the reflected incoming state, not the supplied
outgoing representative.

The finite mask of these outgoing zero-root edges has genuine contacts
at their actual oriented normals. Existing finite boundary updates give
an ordinary representative in the same actual quotient class. Coordinate
locality identifies it with the actual matching candidate of the anchor.
No full matching configuration is identified with an unrelated one-pair
branch, and unused labels are transported exactly once.

Membership of the actual anchor in the genuine matching chronology domain
is the explicit open-domain test needed to form its ordinary candidate.
It is not an assumed inverse identity, realization certificate or global
existence premise. No quotient image openness is asserted here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped InnerProductSpace

private theorem rawContact
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (i j : Fin N)
    (Z : Boltzmann.Configuration d N)
    (speed : 0 < ‖oneCollisionRelativeVelocity i j Z‖ ^ 2)
    (discriminant : 0 < affineCollisionDiscriminant ε (oneCollisionRelativePosition i j Z)
      (oneCollisionRelativeVelocity i j Z)) :
    ContactAtNormal ε (freeTransport (oneCollisionTime ε i j Z) (Z i)).1
      (freeTransport (oneCollisionTime ε i j Z) (Z j)).1 (oneCollisionNormal ε i j Z) ∧
    collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal ε i j Z) < 0 := by
  have contact := affineFirstCollisionNormal_contact hε
    (oneCollisionRelativePosition i j Z) (oneCollisionRelativeVelocity i j Z)
    speed discriminant.le
  have incoming := affineFirstCollisionNormal_strictIncoming hε
    (oneCollisionRelativePosition i j Z) (oneCollisionRelativeVelocity i j Z)
    speed discriminant
  refine ⟨⟨?_, contact.2⟩, incoming.2⟩
  calc
    _ = oneCollisionRelativePosition i j Z + oneCollisionTime ε i j Z •
        oneCollisionRelativeVelocity i j Z := by
      simp only [freeTransport, oneCollisionRelativePosition, oneCollisionRelativeVelocity]
      module
    _ = _ := contact.1

private theorem candidate_freeBack
    {d N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (i j : Fin N)
    (Z : Boltzmann.Configuration d N)
    (speed : 0 < ‖oneCollisionRelativeVelocity i j Z‖ ^ 2)
    (discriminant : 0 < affineCollisionDiscriminant ε (oneCollisionRelativePosition i j Z)
      (oneCollisionRelativeVelocity i j Z))
    (rootNonnegative : 0 ≤ oneCollisionTime ε i j Z) :
    oneCollisionRealCandidate ε i j (configurationFreeTransport (-δ) Z) δ = Z := by
  let B := configurationFreeTransport (-δ) Z
  have source := rawContact hε i j Z speed discriminant
  have transported (k : Fin N) :
      freeTransport (δ + oneCollisionTime ε i j Z) (B k) =
        freeTransport (oneCollisionTime ε i j Z) (Z k) := by
    change freeTransport (δ + oneCollisionTime ε i j Z) (freeTransport (-δ) (Z k)) = _
    rw [← freeTransport_add]
    congr 1
    ring
  have contact : ContactAtNormal ε
      (freeTransport (δ + oneCollisionTime ε i j Z) (B i)).1
      (freeTransport (δ + oneCollisionTime ε i j Z) (B j)).1
      (oneCollisionNormal ε i j Z) := by
    simpa only [transported i, transported j] using source.1
  have incoming : collisionCoefficient (B i).2 (B j).2
      (oneCollisionNormal ε i j Z) < 0 := source.2
  have shifted := oneCollision_rawData_of_strictContact hε B i j
    (oneCollisionNormal ε i j Z) contact incoming
  have before : δ ≤ oneCollisionTime ε i j B := by
    rw [shifted.1]
    linarith only [rootNonnegative]
  rw [oneCollisionRealCandidate_eq_incoming ε i j B before]
  funext k
  change freeTransport δ (freeTransport (-δ) (Z k)) = Z k
  rw [← freeTransport_add, add_neg_cancel, freeTransport_zero]

private theorem candidate_apply_eq_of_pair_eq
    {d N : ℕ} (ε t : ℝ) (i j k : Fin N) (hij : i ≠ j)
    (Z W : Boltzmann.Configuration d N)
    (first : Z i = W i) (second : Z j = W j) (selected : k = i ∨ k = j) :
    oneCollisionRealCandidate ε i j Z t k = oneCollisionRealCandidate ε i j W t k := by
  have time := oneCollisionTime_eq_of_pair_eq ε i j Z W first second
  have normal := oneCollisionNormal_eq_of_pair_eq ε i j Z W first second
  unfold oneCollisionRealCandidate
  rw [time]
  by_cases before : t ≤ oneCollisionTime ε i j W
  · simp only [ite_eq_left before]
    rcases selected with atFirst | atSecond
    · subst k
      change freeTransport t (Z i) = freeTransport t (W i)
      rw [first]
    · subst k
      change freeTransport t (Z j) = freeTransport t (W j)
      rw [second]
  · simp only [ite_eq_right before]
    unfold oneCollisionRealCandidatePostState
    rw [time, normal]
    rcases selected with atFirst | atSecond
    · subst k
      simp only [configurationFreeTransport,
        configurationCollisionUpdate_apply_first _ _ _ _ hij, first, second]
    · subst k
      simp only [configurationFreeTransport,
        configurationCollisionUpdate_apply_second, first, second]

private theorem pair_reconstruction
    {d N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (i j : Fin N) (hij : i ≠ j)
    (Z : Boltzmann.Configuration d N)
    (separated : ε ≤ dist (Z i).1 (Z j).1)
    (member : Z ∈ matchingBackwardAnchorEdgeDomain ε δ i j) :
    let boundary := 0 < contactNormalVelocityScalar Z i j ∧
      oneCollisionTime ε i j (reverseConfigurationVelocities Z) = 0
    let ω := oneCollisionNormal ε i j (reverseConfigurationVelocities Z)
    let B := if contactNormalVelocityScalar Z i j < 0 then configurationFreeTransport (-δ) Z
      else oneCollisionInverse ε δ i j Z
    (boundary → ContactAtNormal ε (Z i).1 (Z j).1 ω) ∧
      oneCollisionRealCandidate ε i j B δ =
        if boundary then configurationCollisionUpdate Z i j ω else Z := by
  dsimp only
  rcases member.2.2 with incoming | outgoing
  · have notBoundary : ¬ (0 < contactNormalVelocityScalar Z i j ∧
        oneCollisionTime ε i j (reverseConfigurationVelocities Z) = 0) := by
      rintro ⟨positive, _⟩
      linarith only [incoming.1, positive]
    have inward : ⟪oneCollisionRelativePosition i j Z,
        oneCollisionRelativeVelocity i j Z⟫_ℝ < 0 := by
      simpa only [contactNormalVelocityScalar, Boltzmann.position, Boltzmann.velocity,
        oneCollisionRelativePosition, oneCollisionRelativeVelocity, real_inner_comm] using incoming.1
    have nonnegative := (oneCollisionTime_nonneg_and_eq_zero_iff ε i j Z hε.le
      separated member.1 member.2.1.le inward).1
    refine ⟨fun h => False.elim (notBoundary h), ?_⟩
    rw [ite_eq_left incoming.1, ite_eq_right notBoundary]
    exact candidate_freeBack hε i j Z member.1 member.2.1 nonnegative
  · let R := reverseConfigurationVelocities Z
    let ω := oneCollisionNormal ε i j R
    have speed : 0 < ‖oneCollisionRelativeVelocity i j R‖ ^ 2 := by
      simpa only [R, oneCollisionRelativeSpeed_sq_reverse Z i j] using member.1
    have discriminant : 0 < affineCollisionDiscriminant ε (oneCollisionRelativePosition i j R)
        (oneCollisionRelativeVelocity i j R) := by
      simpa only [R, oneCollisionDiscriminant_reverse ε Z i j] using member.2.1
    have inward : ⟪oneCollisionRelativePosition i j R,
        oneCollisionRelativeVelocity i j R⟫_ℝ < 0 := by
      have negative : contactNormalVelocityScalar R i j < 0 := by
        rw [show R = reverseConfigurationVelocities Z from rfl,
          contactNormalVelocityScalar_reverse Z i j]
        exact neg_neg_of_pos outgoing.1
      simpa only [contactNormalVelocityScalar, Boltzmann.position, Boltzmann.velocity,
        oneCollisionRelativePosition, oneCollisionRelativeVelocity, real_inner_comm] using negative
    have rootNonnegative := (oneCollisionTime_nonneg_and_eq_zero_iff ε i j R hε.le
      separated speed discriminant.le inward).1
    have notIncoming : ¬ contactNormalVelocityScalar Z i j < 0 := not_lt_of_ge outgoing.1.le
    rw [ite_eq_right notIncoming]
    by_cases zero : oneCollisionTime ε i j R = 0
    · have boundary : 0 < contactNormalVelocityScalar Z i j ∧
          oneCollisionTime ε i j (reverseConfigurationVelocities Z) = 0 := ⟨outgoing.1, zero⟩
      have source := rawContact hε i j R speed discriminant
      have contact : ContactAtNormal ε (Z i).1 (Z j).1 ω := by
        simpa only [zero, freeTransport_zero, ω, R, reverseConfigurationVelocities] using source.1
      have scalar := contactNormalVelocityScalar_eq_mul_collisionCoefficient Z i j ω contact
      have coefficient : 0 < collisionCoefficient (Z i).2 (Z j).2 ω := by
        change contactNormalVelocityScalar Z i j =
          ε * collisionCoefficient (Z i).2 (Z j).2 ω at scalar
        nlinarith only [hε, scalar, outgoing.1]
      let U := configurationCollisionUpdate Z i j ω
      have contactU : ContactAtNormal ε (U i).1 (U j).1 ω := by
        change ContactAtNormal ε (configurationCollisionUpdate Z i j ω i).1
          (configurationCollisionUpdate Z i j ω j).1 ω
        rw [configurationCollisionUpdate_apply_first _ _ _ _ hij,
          configurationCollisionUpdate_apply_second]
        exact contact
      have incomingU : collisionCoefficient (U i).2 (U j).2 ω < 0 := by
        change collisionCoefficient (configurationCollisionUpdate Z i j ω i).2
          (configurationCollisionUpdate Z i j ω j).2 ω < 0
        rw [configurationCollisionUpdate_apply_first _ _ _ _ hij,
          configurationCollisionUpdate_apply_second]
        change collisionCoefficient (postVelocity (Z i).2 (Z j).2 ω)
          (postPartnerVelocity (Z i).2 (Z j).2 ω) ω < 0
        rw [collisionCoefficient_post _ _ _ contact.2]
        exact neg_neg_of_pos coefficient
      have dataU := oneCollision_rawData_of_strictContact_zero hε U i j ω contactU incomingU
      refine ⟨fun _ => contact, ?_⟩
      rw [ite_eq_left boundary,
        oneCollisionInverse_eq_of_strictOutgoingContact hε Z i j hij ω contact coefficient]
      exact candidate_freeBack hε i j U dataU.2.2.1 dataU.2.2.2
        (by rw [dataU.1])
    · have positive : 0 < oneCollisionTime ε i j R :=
        lt_of_le_of_ne rootNonnegative (Ne.symm zero)
      have reverseDomain : Z ∈ oneCollisionInverseDomain ε δ i j :=
        ⟨speed, discriminant, positive, outgoing.2⟩
      have notBoundary : ¬ (0 < contactNormalVelocityScalar Z i j ∧
          oneCollisionTime ε i j (reverseConfigurationVelocities Z) = 0) :=
        fun h => zero h.2
      have domain := oneCollisionInverse_mapsTo_domain hε i j hij reverseDomain
      have selected := oneCollisionDomain_precollisional hε i j
        (oneCollisionInverse ε δ i j Z) domain
      refine ⟨fun h => False.elim (notBoundary h), ?_⟩
      rw [ite_eq_right notBoundary,
        oneCollisionRealCandidate_eq_outgoing ε i j _ domain.2.2.2]
      exact (oneCollisionBranch_raw_eq_of_strictContact (t := δ) hε _ i j hij
        (oneCollisionNormal ε i j (oneCollisionInverse ε δ i j Z))
        selected.1.1 selected.2).symm.trans
          (oneCollisionInverse_rightInverse hε i j hij Z reverseDomain)

/-- The actual matching candidate of the literal backward anchor recovers
the original ordinary quotient class at the center. The only additional
test beyond `U0` is membership of that actual anchor in the genuine
matching chronology domain. Outgoing zero-root edges are handled by a
constructed finite chain of actual boundary reflections; they are not
mistaken for equality of incoming and outgoing phase representatives. -/
theorem matchingCollisionQuotientAt_backwardAnchor_center
    {d N m : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (M : CollisionLabelMatching N m) (z : AlexanderOrdinaryConfiguration d N ε)
    (member : z ∈ matchingBackwardAnchorTestDomain ε δ M)
    (anchorMember : matchingBackwardAnchor ε δ M z ∈ matchingChronologyDomain ε (2 * δ) M) :
    matchingCollisionQuotientAt hε M ⟨matchingBackwardAnchor ε δ M z, anchorMember⟩
      ⟨δ, hδ.le, by linarith⟩ = alexanderCollisionQuotientMk hε z := by
  classical
  let W := matchingBackwardAnchor ε δ M z
  let Y := matchingOrdinaryConfigurationAt M ⟨W, anchorMember⟩ ⟨δ, hδ.le, by linarith⟩
  let boundary : Fin m → Prop := fun e =>
    0 < contactNormalVelocityScalar z.1.1 (M.left e) (M.right e) ∧
      oneCollisionTime ε (M.left e) (M.right e) (reverseConfigurationVelocities z.1.1) = 0
  let A := Finset.univ.filter boundary
  let ω := fun e =>
    oneCollisionNormal ε (M.left e) (M.right e) (reverseConfigurationVelocities z.1.1)
  let B := fun e => if contactNormalVelocityScalar z.1.1 (M.left e) (M.right e) < 0 then
    configurationFreeTransport (-δ) z.1.1 else oneCollisionInverse ε δ (M.left e) (M.right e) z.1.1
  have own (e : Fin m) := pair_reconstruction hε (M.left e) (M.right e)
    (M.left_ne_right e) z.1.1 (z.1.2 _ _ (M.left_ne_right e)) (member.2 e)
  have contacts (e : Fin m) (he : e ∈ A) :
      ContactAtNormal ε (Boltzmann.position (z.1.1 (M.left e)))
        (Boltzmann.position (z.1.1 (M.right e))) (ω e) :=
    (own e).1 (Finset.mem_filter.mp he).2
  obtain ⟨w, quotient, formula⟩ := exists_matchingBoundaryUpdates_quotient hε M A ω z contacts
  have actual (e : Fin m) (k : Fin N) (contains : M.Contains e k) :
      Y.1.1 k = if boundary e then configurationCollisionUpdate z.1.1
        (M.left e) (M.right e) (ω e) k else z.1.1 k := by
    have first : W (M.left e) = B e (M.left e) :=
      matchingBackwardAnchor_apply_of_contains ε δ M z e (M.left e) (Or.inl rfl)
    have second : W (M.right e) = B e (M.right e) :=
      matchingBackwardAnchor_apply_of_contains ε δ M z e (M.right e) (Or.inr rfl)
    change matchingRealCandidate ε M W δ k = _
    rw [matchingRealCandidate_apply_of_contains ε M W δ e k contains]
    rw [candidate_apply_eq_of_pair_eq ε δ (M.left e) (M.right e) k
      (M.left_ne_right e) W (B e) first second contains]
    have equality := congrArg (fun Z : Boltzmann.Configuration d N => Z k) (own e).2
    simpa only [ite_apply] using equality
  have same : Y = w := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    by_cases selected : ∃ e, M.Contains e k
    · obtain ⟨e, contains⟩ := selected
      rw [actual e k contains]
      by_cases he : boundary e
      · rw [ite_eq_left he]
        exact (formula.1 e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩) k contains).symm
      · rw [ite_eq_right he]
        apply (formula.2 k ?_).symm
        intro f hf other
        have equal : f = e := M.contains_unique other contains
        subst f
        exact he (Finset.mem_filter.mp hf).2
    · have unused := not_exists.mp selected
      have value : Y.1.1 k = z.1.1 k := by
        change matchingRealCandidate ε M W δ k = z.1.1 k
        rw [matchingRealCandidate_apply_unused ε M W δ k unused]
        change freeTransport δ (W k) = z.1.1 k
        rw [show W k = configurationFreeTransport (-δ) z.1.1 k from
          matchingBackwardAnchor_apply_unused ε δ M z k unused]
        change freeTransport δ (freeTransport (-δ) (z.1.1 k)) = z.1.1 k
        rw [← freeTransport_add, add_neg_cancel, freeTransport_zero]
      rw [value]
      exact (formula.2 k (fun e _he => unused e)).symm
  change alexanderCollisionQuotientMk hε Y = alexanderCollisionQuotientMk hε z
  rw [same]
  exact quotient

end Boltzmann.HardSphere
