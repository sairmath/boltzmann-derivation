module

public import Boltzmann.HardSphere.AlexanderOneCollision

/-!
# Time reversal of the actual one-collision branch

The inverse reverses all velocities, applies the same positive-time branch,
and reverses all velocities again. The contact time of the reversed output
is proved to be `t - tau` from its actual contact and strict incoming laws.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped InnerProductSpace
open Boltzmann.Kinetic

noncomputable section

/-- Time reversal fixes all particle positions and negates every velocity. -/
def reverseConfigurationVelocities {d N : ℕ} (Z : Boltzmann.Configuration d N) :
    Boltzmann.Configuration d N := fun k => ((Z k).1, -(Z k).2)

/-- Configuration velocity reversal is an involution. -/
theorem reverseConfigurationVelocities_involutive (d N : ℕ) :
    Function.Involutive (reverseConfigurationVelocities (d := d) (N := N)) := by
  intro Z
  funext k
  simp [reverseConfigurationVelocities]

/-- Velocity reversal is smooth on the entire true configuration space. -/
theorem contDiff_reverseConfigurationVelocities (d N : ℕ) :
    ContDiff ℝ ⊤ (reverseConfigurationVelocities (d := d) (N := N)) := by
  unfold reverseConfigurationVelocities
  fun_prop

private theorem postVelocity_neg_both {d : ℕ} (v w omega : Boltzmann.Velocity d) :
    postVelocity (-v) (-w) omega = -postVelocity v w omega := by
  unfold postVelocity collisionCoefficient
  have he : -v - -w = -(v - w) := by module
  rw [he, inner_neg_left]
  module

private theorem postPartnerVelocity_neg_both {d : ℕ} (v w omega : Boltzmann.Velocity d) :
    postPartnerVelocity (-v) (-w) omega = -postPartnerVelocity v w omega := by
  unfold postPartnerVelocity collisionCoefficient
  have he : -v - -w = -(v - w) := by module
  rw [he, inner_neg_left]
  module

private theorem reversed_branch_first {d N : ℕ} (epsilon t : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) :
    reverseConfigurationVelocities (oneCollisionBranch epsilon t i j Z) i =
      ((Z i).1 + oneCollisionTime epsilon i j Z • (Z i).2 +
          (t - oneCollisionTime epsilon i j Z) •
            postVelocity (Z i).2 (Z j).2 (oneCollisionNormal epsilon i j Z),
        -postVelocity (Z i).2 (Z j).2 (oneCollisionNormal epsilon i j Z)) := by
  unfold reverseConfigurationVelocities
  rw [oneCollisionBranch_first]
  rfl

private theorem reversed_branch_second {d N : ℕ} (epsilon t : ℝ) (i j : Fin N)
    (distinct : i ≠ j) (Z : Boltzmann.Configuration d N) :
    reverseConfigurationVelocities (oneCollisionBranch epsilon t i j Z) j =
      ((Z j).1 + oneCollisionTime epsilon i j Z • (Z j).2 +
          (t - oneCollisionTime epsilon i j Z) •
            postPartnerVelocity (Z i).2 (Z j).2 (oneCollisionNormal epsilon i j Z),
        -postPartnerVelocity (Z i).2 (Z j).2 (oneCollisionNormal epsilon i j Z)) := by
  unfold reverseConfigurationVelocities
  rw [oneCollisionBranch_second epsilon t i j distinct]
  rfl

/-- The reversed actual output has contact time `t - tau`, the same oriented
normal, and belongs to the same nongrazing positive-time branch domain. -/
theorem oneCollisionBranch_reverse_data {d N : ℕ} {epsilon t : ℝ}
    (epsilon_pos : 0 < epsilon) (i j : Fin N) (distinct : i ≠ j)
    (Z : Boltzmann.Configuration d N) (in_domain : Z ∈ oneCollisionDomain epsilon t i j) :
    let R := reverseConfigurationVelocities (oneCollisionBranch epsilon t i j Z)
    oneCollisionTime epsilon i j R = t - oneCollisionTime epsilon i j Z ∧
      oneCollisionNormal epsilon i j R = oneCollisionNormal epsilon i j Z ∧
      R ∈ oneCollisionDomain epsilon t i j := by
  let R := reverseConfigurationVelocities (oneCollisionBranch epsilon t i j Z)
  let tau := oneCollisionTime epsilon i j Z
  let omega := oneCollisionNormal epsilon i j Z
  let r := oneCollisionRelativePosition i j R
  let u := oneCollisionRelativeVelocity i j R
  have hri := reversed_branch_first epsilon t i j Z
  have hrj := reversed_branch_second epsilon t i j distinct Z
  change R i = ((Z i).1 + tau • (Z i).2 + (t - tau) •
    postVelocity (Z i).2 (Z j).2 omega, -postVelocity (Z i).2 (Z j).2 omega) at hri
  change R j = ((Z j).1 + tau • (Z j).2 + (t - tau) •
    postPartnerVelocity (Z i).2 (Z j).2 omega, -postPartnerVelocity (Z i).2 (Z j).2 omega) at hrj
  have hcontact := affineFirstCollisionNormal_contact epsilon_pos
    (oneCollisionRelativePosition i j Z) (oneCollisionRelativeVelocity i j Z)
    in_domain.1 in_domain.2.1.le
  have hnorm : ‖omega‖ = 1 := hcontact.2
  have hi := (oneCollisionDomain_precollisional epsilon_pos i j Z in_domain).2
  have hreturn : r + (t - tau) • u = epsilon • omega := by
    calc
      r + (t - tau) • u = oneCollisionRelativePosition i j Z +
          tau • oneCollisionRelativeVelocity i j Z := by
        dsimp [r, u, oneCollisionRelativePosition, oneCollisionRelativeVelocity]
        rw [hri, hrj]
        dsimp [tau]
        module
      _ = epsilon • omega := hcontact.1
  have hcoef : ⟪u, omega⟫_ℝ = collisionCoefficient (Z i).2 (Z j).2 omega := by
    have hp := collisionCoefficient_post (Z i).2 (Z j).2 omega hnorm
    dsimp [u, oneCollisionRelativeVelocity]
    change ⟪(R i).2 - (R j).2, omega⟫_ℝ = _
    rw [hri, hrj]
    dsimp only
    have he : -postVelocity (Z i).2 (Z j).2 omega -
        -postPartnerVelocity (Z i).2 (Z j).2 omega =
          -(postVelocity (Z i).2 (Z j).2 omega - postPartnerVelocity (Z i).2 (Z j).2 omega) := by
      module
    rw [he, inner_neg_left]
    exact neg_eq_iff_eq_neg.mpr hp
  have hradial : ⟪u, r + (t - tau) • u⟫_ℝ < 0 := by
    rw [hreturn, real_inner_smul_right, hcoef]
    exact mul_neg_of_pos_of_neg epsilon_pos hi
  have hspeed : 0 < ‖u‖ ^ 2 := by
    have hu : u ≠ 0 := by
      intro hz
      simp [hz] at hradial
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hdist : ‖r + (t - tau) • u‖ = epsilon := by
    rw [hreturn, norm_smul, hnorm, mul_one, Real.norm_eq_abs, abs_of_pos epsilon_pos]
  obtain ⟨htime, hdisc⟩ := affineFirstCollisionTime_eq_of_strictContact epsilon
    (t - tau) r u hspeed hdist hradial
  have ht : oneCollisionTime epsilon i j R = t - tau := htime
  have hn : oneCollisionNormal epsilon i j R = omega := by
    change epsilon⁻¹ • (r + oneCollisionTime epsilon i j R • u) = omega
    rw [ht, hreturn, smul_smul, inv_mul_cancel₀ epsilon_pos.ne', one_smul]
  refine ⟨ht, hn, hspeed, hdisc, ?_, ?_⟩
  · rw [ht]
    exact sub_pos.mpr in_domain.2.2.2
  · rw [ht]
    exact sub_lt_self t in_domain.2.2.1

/-- The explicit time-reversal formula proposed for the branch inverse. -/
def oneCollisionInverse {d N : ℕ} (epsilon t : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) : Boltzmann.Configuration d N :=
  reverseConfigurationVelocities
    (oneCollisionBranch epsilon t i j (reverseConfigurationVelocities Z))

/-- The time-reversal formula is an actual left inverse on the complete
nongrazing branch domain. -/
theorem oneCollisionInverse_leftInverse {d N : ℕ} {epsilon t : ℝ}
    (epsilon_pos : 0 < epsilon) (i j : Fin N) (distinct : i ≠ j)
    (Z : Boltzmann.Configuration d N) (in_domain : Z ∈ oneCollisionDomain epsilon t i j) :
    oneCollisionInverse epsilon t i j (oneCollisionBranch epsilon t i j Z) = Z := by
  let R := reverseConfigurationVelocities (oneCollisionBranch epsilon t i j Z)
  have hdata := oneCollisionBranch_reverse_data epsilon_pos i j distinct Z in_domain
  have ht : oneCollisionTime epsilon i j R = t - oneCollisionTime epsilon i j Z := hdata.1
  have hn : oneCollisionNormal epsilon i j R = oneCollisionNormal epsilon i j Z := hdata.2.1
  have hnorm : ‖oneCollisionNormal epsilon i j Z‖ = 1 :=
    (oneCollisionDomain_precollisional epsilon_pos i j Z in_domain).1.1.2
  have hri := reversed_branch_first epsilon t i j Z
  have hrj := reversed_branch_second epsilon t i j distinct Z
  change R i = _ at hri
  change R j = _ at hrj
  funext k
  change reverseConfigurationVelocities (oneCollisionBranch epsilon t i j R) k = Z k
  by_cases hki : k = i
  · subst k
    rw [reversed_branch_first, ht, hn, hri, hrj]
    dsimp only
    rw [postVelocity_neg_both, postVelocity_twice _ _ _ hnorm]
    simp only [neg_neg]
    apply Prod.ext
    · dsimp only
      module
    · rfl
  · by_cases hkj : k = j
    · subst k
      rw [reversed_branch_second epsilon t i j distinct, ht, hn, hri, hrj]
      dsimp only
      rw [postPartnerVelocity_neg_both, postPartnerVelocity_twice _ _ _ hnorm]
      simp only [neg_neg]
      apply Prod.ext
      · dsimp only
        module
      · rfl
    · unfold reverseConfigurationVelocities
      rw [oneCollisionBranch_other epsilon t i j k hki hkj]
      dsimp [R, reverseConfigurationVelocities]
      rw [oneCollisionBranch_other epsilon t i j k hki hkj]
      simp [freeTransport]

/-- The actual configuration-dependent branch is injective on its domain. -/
theorem oneCollisionBranch_injOn {d N : ℕ} {epsilon t : ℝ}
    (epsilon_pos : 0 < epsilon) (i j : Fin N) (distinct : i ≠ j) :
    Set.InjOn (oneCollisionBranch (d := d) epsilon t i j) (oneCollisionDomain epsilon t i j) := by
  intro Z hZ W hW he
  have hi := congrArg (oneCollisionInverse epsilon t i j) he
  rwa [oneCollisionInverse_leftInverse epsilon_pos i j distinct Z hZ,
    oneCollisionInverse_leftInverse epsilon_pos i j distinct W hW] at hi

/-- The inverse domain is the velocity reversal of the incoming domain. -/
def oneCollisionInverseDomain {d N : ℕ} (epsilon t : ℝ) (i j : Fin N) :
    Set (Boltzmann.Configuration d N) :=
  reverseConfigurationVelocities ⁻¹' oneCollisionDomain epsilon t i j

/-- The actual branch maps its domain to the stated inverse domain. -/
theorem oneCollisionBranch_mapsTo_inverseDomain {d N : ℕ} {epsilon t : ℝ}
    (epsilon_pos : 0 < epsilon) (i j : Fin N) (distinct : i ≠ j) :
    Set.MapsTo (oneCollisionBranch (d := d) epsilon t i j)
      (oneCollisionDomain epsilon t i j) (oneCollisionInverseDomain epsilon t i j) := by
  intro Z hZ
  exact (oneCollisionBranch_reverse_data epsilon_pos i j distinct Z hZ).2.2

/-- The explicit inverse maps its domain back to the original domain. -/
theorem oneCollisionInverse_mapsTo_domain {d N : ℕ} {epsilon t : ℝ}
    (epsilon_pos : 0 < epsilon) (i j : Fin N) (distinct : i ≠ j) :
    Set.MapsTo (oneCollisionInverse (d := d) epsilon t i j)
      (oneCollisionInverseDomain epsilon t i j) (oneCollisionDomain epsilon t i j) := by
  intro Y hY
  exact (oneCollisionBranch_reverse_data epsilon_pos i j distinct
    (reverseConfigurationVelocities Y) hY).2.2

/-- Time reversal also supplies the right inverse on the exact output domain. -/
theorem oneCollisionInverse_rightInverse {d N : ℕ} {epsilon t : ℝ}
    (epsilon_pos : 0 < epsilon) (i j : Fin N) (distinct : i ≠ j)
    (Y : Boltzmann.Configuration d N) (in_domain : Y ∈ oneCollisionInverseDomain epsilon t i j) :
    oneCollisionBranch epsilon t i j (oneCollisionInverse epsilon t i j Y) = Y := by
  have hl := oneCollisionInverse_leftInverse epsilon_pos i j distinct
    (reverseConfigurationVelocities Y) in_domain
  have hh := congrArg (reverseConfigurationVelocities (d := d) (N := N)) hl
  have hrev (W : Boltzmann.Configuration d N) :
      reverseConfigurationVelocities (reverseConfigurationVelocities W) = W :=
    reverseConfigurationVelocities_involutive d N W
  simpa only [oneCollisionInverse, hrev] using hh

/-- Exact identification of the branch image with its inverse domain. -/
theorem oneCollisionBranch_image_domain {d N : ℕ} {epsilon t : ℝ}
    (epsilon_pos : 0 < epsilon) (i j : Fin N) (distinct : i ≠ j) :
    oneCollisionBranch (d := d) epsilon t i j '' oneCollisionDomain epsilon t i j =
      oneCollisionInverseDomain epsilon t i j := by
  apply Set.Subset.antisymm
  · rintro Y ⟨Z, hZ, rfl⟩
    exact oneCollisionBranch_mapsTo_inverseDomain epsilon_pos i j distinct hZ
  · intro Y hY
    exact ⟨oneCollisionInverse epsilon t i j Y,
      oneCollisionInverse_mapsTo_domain epsilon_pos i j distinct hY,
      oneCollisionInverse_rightInverse epsilon_pos i j distinct Y hY⟩

/-- The branch domain is open: all defining inequalities are strict, and
the root time is continuous wherever the speed and discriminant are nonzero. -/
theorem isOpen_oneCollisionDomain {d N : ℕ} (epsilon t : ℝ) (i j : Fin N) :
    IsOpen (oneCollisionDomain (d := d) epsilon t i j) := by
  apply isOpen_iff_mem_nhds.mpr
  intro Z hZ
  have ha : Continuous (fun W : Boltzmann.Configuration d N =>
      ‖oneCollisionRelativeVelocity i j W‖ ^ 2) := by
    unfold oneCollisionRelativeVelocity
    fun_prop
  have hd : Continuous (fun W : Boltzmann.Configuration d N =>
      affineCollisionDiscriminant epsilon (oneCollisionRelativePosition i j W)
        (oneCollisionRelativeVelocity i j W)) := by
    unfold affineCollisionDiscriminant oneCollisionRelativePosition oneCollisionRelativeVelocity
    fun_prop
  have ht := (contDiffAt_oneCollisionTime epsilon i j Z
    (ne_of_gt hZ.1) (ne_of_gt hZ.2.1)).continuousAt
  filter_upwards [ha.continuousAt.eventually_const_lt hZ.1,
    hd.continuousAt.eventually_const_lt hZ.2.1,
    ht.eventually_const_lt hZ.2.2.1, ht.eventually_lt_const hZ.2.2.2]
    with W hA hD hpos hlt
  exact ⟨hA, hD, hpos, hlt⟩

/-- The inverse domain, and hence the actual branch image, is open. -/
theorem isOpen_oneCollisionInverseDomain {d N : ℕ} (epsilon t : ℝ) (i j : Fin N) :
    IsOpen (oneCollisionInverseDomain (d := d) epsilon t i j) :=
  (isOpen_oneCollisionDomain epsilon t i j).preimage
    (contDiff_reverseConfigurationVelocities d N).continuous

/-- The actual time-reversal inverse is smooth on the exact branch image
domain. This result does not presume a Jacobian or volume theorem. -/
theorem contDiffOn_oneCollisionInverse {d N : ℕ} (epsilon t : ℝ) (i j : Fin N) :
    ContDiffOn ℝ ⊤ (oneCollisionInverse (d := d) epsilon t i j)
      (oneCollisionInverseDomain epsilon t i j) := by
  have hr := contDiff_reverseConfigurationVelocities d N
  exact hr.comp_contDiffOn ((contDiffOn_oneCollisionBranch epsilon t i j).comp
    hr.contDiffOn (fun _ h => h))

/-- In particular, the explicit inverse is continuous on its open domain. -/
theorem continuousOn_oneCollisionInverse {d N : ℕ} (epsilon t : ℝ) (i j : Fin N) :
    ContinuousOn (oneCollisionInverse (d := d) epsilon t i j)
      (oneCollisionInverseDomain epsilon t i j) :=
  (contDiffOn_oneCollisionInverse epsilon t i j).continuousOn

end

end Boltzmann.HardSphere
