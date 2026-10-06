module

public import Boltzmann.HardSphere.AlexanderOneCollisionInverse
public import Boltzmann.HardSphere.CollisionQuotient

/-!
# Raw one-collision formulas under reversal and unordered-pair symmetry

Velocity reversal leaves the actual relative-speed square and discriminant
unchanged and negates the actual radial scalar.  Swapping the two labels
preserves the raw smaller root, reverses its spatial normal, and leaves the
whole labeled branch and inverse unchanged when the labels are distinct.

All statements concern the existing explicit formulas.  They impose no
contact, sign, nonoverlap, root-time, horizon, or branch-domain premise, and
remain algebraically valid at zero roots and degenerate raw data.  They do
not assert that the raw branch realizes a physical trajectory there.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open scoped InnerProductSpace

/-- Actual velocity reversal leaves the ordered relative position fixed. -/
theorem oneCollisionRelativePosition_reverse
    {d N : ℕ} (Z : Boltzmann.Configuration d N) (i j : Fin N) :
    oneCollisionRelativePosition i j (reverseConfigurationVelocities Z) =
      oneCollisionRelativePosition i j Z := rfl

/-- Actual velocity reversal negates the ordered relative velocity. -/
theorem oneCollisionRelativeVelocity_reverse
    {d N : ℕ} (Z : Boltzmann.Configuration d N) (i j : Fin N) :
    oneCollisionRelativeVelocity i j (reverseConfigurationVelocities Z) =
      -oneCollisionRelativeVelocity i j Z := by
  change -(Z i).2 - (-(Z j).2) = -((Z i).2 - (Z j).2)
  module

/-- The actual relative-speed square is invariant under velocity reversal. -/
theorem oneCollisionRelativeSpeed_sq_reverse
    {d N : ℕ} (Z : Boltzmann.Configuration d N) (i j : Fin N) :
    ‖oneCollisionRelativeVelocity i j (reverseConfigurationVelocities Z)‖ ^ 2 =
      ‖oneCollisionRelativeVelocity i j Z‖ ^ 2 := by
  rw [oneCollisionRelativeVelocity_reverse Z i j, norm_neg]

/-- The actual reduced discriminant is invariant under velocity reversal. -/
theorem oneCollisionDiscriminant_reverse
    {d N : ℕ} (epsilon : ℝ) (Z : Boltzmann.Configuration d N) (i j : Fin N) :
    affineCollisionDiscriminant epsilon
        (oneCollisionRelativePosition i j (reverseConfigurationVelocities Z))
        (oneCollisionRelativeVelocity i j (reverseConfigurationVelocities Z)) =
      affineCollisionDiscriminant epsilon (oneCollisionRelativePosition i j Z)
        (oneCollisionRelativeVelocity i j Z) := by
  simp only [oneCollisionRelativePosition_reverse Z i j,
    oneCollisionRelativeVelocity_reverse Z i j, affineCollisionDiscriminant,
    inner_neg_right, neg_sq, norm_neg]

/-- Reversing velocities negates the genuine position-based radial scalar;
no spatial normal or current contact is required. -/
theorem contactNormalVelocityScalar_reverse
    {d N : ℕ} (Z : Boltzmann.Configuration d N) (i j : Fin N) :
    contactNormalVelocityScalar (reverseConfigurationVelocities Z) i j =
      -contactNormalVelocityScalar Z i j := by
  change inner ℝ (oneCollisionRelativeVelocity i j (reverseConfigurationVelocities Z))
      (oneCollisionRelativePosition i j (reverseConfigurationVelocities Z)) =
    -inner ℝ (oneCollisionRelativeVelocity i j Z) (oneCollisionRelativePosition i j Z)
  rw [oneCollisionRelativeVelocity_reverse Z i j,
    oneCollisionRelativePosition_reverse Z i j, inner_neg_left]

/-- Swapping labels negates the ordered relative position. -/
theorem oneCollisionRelativePosition_swap
    {d N : ℕ} (Z : Boltzmann.Configuration d N) (i j : Fin N) :
    oneCollisionRelativePosition j i Z = -oneCollisionRelativePosition i j Z := by
  unfold oneCollisionRelativePosition
  module

/-- Swapping labels negates the ordered relative velocity. -/
theorem oneCollisionRelativeVelocity_swap
    {d N : ℕ} (Z : Boltzmann.Configuration d N) (i j : Fin N) :
    oneCollisionRelativeVelocity j i Z = -oneCollisionRelativeVelocity i j Z := by
  unfold oneCollisionRelativeVelocity
  module

/-- The actual relative-speed square depends only on the unordered pair. -/
theorem oneCollisionRelativeSpeed_sq_swap
    {d N : ℕ} (Z : Boltzmann.Configuration d N) (i j : Fin N) :
    ‖oneCollisionRelativeVelocity j i Z‖ ^ 2 =
      ‖oneCollisionRelativeVelocity i j Z‖ ^ 2 := by
  rw [oneCollisionRelativeVelocity_swap Z i j, norm_neg]

/-- The reduced discriminant depends only on the unordered pair, without
assuming that the raw speed or discriminant is nonzero. -/
theorem oneCollisionDiscriminant_swap
    {d N : ℕ} (epsilon : ℝ) (Z : Boltzmann.Configuration d N) (i j : Fin N) :
    affineCollisionDiscriminant epsilon (oneCollisionRelativePosition j i Z)
        (oneCollisionRelativeVelocity j i Z) =
      affineCollisionDiscriminant epsilon (oneCollisionRelativePosition i j Z)
        (oneCollisionRelativeVelocity i j Z) := by
  rw [oneCollisionRelativePosition_swap Z i j, oneCollisionRelativeVelocity_swap Z i j]
  simp only [affineCollisionDiscriminant, inner_neg_left, inner_neg_right, neg_neg, norm_neg]

/-- The literal smaller-root formula is invariant under swapping labels,
including zero roots and raw degenerate data. -/
theorem oneCollisionTime_swap
    {d N : ℕ} (epsilon : ℝ) (Z : Boltzmann.Configuration d N) (i j : Fin N) :
    oneCollisionTime epsilon j i Z = oneCollisionTime epsilon i j Z := by
  unfold oneCollisionTime affineFirstCollisionTime
  rw [oneCollisionDiscriminant_swap epsilon Z i j,
    oneCollisionRelativePosition_swap Z i j, oneCollisionRelativeVelocity_swap Z i j]
  simp only [inner_neg_left, inner_neg_right, neg_neg, norm_neg]

/-- The literal oriented normal changes sign under swapping labels.  Its
time is the same actual raw root, not a separately selected event time. -/
theorem oneCollisionNormal_swap
    {d N : ℕ} (epsilon : ℝ) (Z : Boltzmann.Configuration d N) (i j : Fin N) :
    oneCollisionNormal epsilon j i Z = -oneCollisionNormal epsilon i j Z := by
  change epsilon⁻¹ • (oneCollisionRelativePosition j i Z +
      oneCollisionTime epsilon j i Z • oneCollisionRelativeVelocity j i Z) =
    -(epsilon⁻¹ • (oneCollisionRelativePosition i j Z +
      oneCollisionTime epsilon i j Z • oneCollisionRelativeVelocity i j Z))
  rw [oneCollisionTime_swap epsilon Z i j,
    oneCollisionRelativePosition_swap Z i j, oneCollisionRelativeVelocity_swap Z i j]
  module

/-- For distinct labels, the complete labeled branch is unchanged by pair
swap: the actual normal reverses and the two reflected outputs swap back. -/
theorem oneCollisionBranch_swap
    {d N : ℕ} (epsilon t : ℝ) (Z : Boltzmann.Configuration d N)
    (i j : Fin N) (hij : i ≠ j) :
    oneCollisionBranch epsilon t j i Z = oneCollisionBranch epsilon t i j Z := by
  funext k
  by_cases hki : k = i
  · subst k
    rw [oneCollisionBranch_second epsilon t j i hij.symm Z,
      oneCollisionBranch_first epsilon t i j Z,
      oneCollisionTime_swap epsilon Z i j, oneCollisionNormal_swap epsilon Z i j,
      phaseCollisionMap_swap_neg]
  · by_cases hkj : k = j
    · subst k
      rw [oneCollisionBranch_first epsilon t j i Z,
        oneCollisionBranch_second epsilon t i j hij Z,
        oneCollisionTime_swap epsilon Z i j, oneCollisionNormal_swap epsilon Z i j,
        phaseCollisionMap_swap_neg]
    · rw [oneCollisionBranch_other epsilon t j i k hkj hki Z,
        oneCollisionBranch_other epsilon t i j k hki hkj Z]

/-- The already defined raw inverse formula is likewise independent of
the order of two distinct labels, with no positive-root-domain premise. -/
theorem oneCollisionInverse_swap
    {d N : ℕ} (epsilon t : ℝ) (Z : Boltzmann.Configuration d N)
    (i j : Fin N) (hij : i ≠ j) :
    oneCollisionInverse epsilon t j i Z = oneCollisionInverse epsilon t i j Z := by
  unfold oneCollisionInverse
  rw [oneCollisionBranch_swap epsilon t (reverseConfigurationVelocities Z) i j hij]

end Boltzmann.HardSphere
