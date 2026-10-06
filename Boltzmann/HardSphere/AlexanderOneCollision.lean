module

public import Boltzmann.HardSphere.Contact
public import Boltzmann.Kinetic.FreeTransport
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# An explicit nongrazing one-collision branch

This module writes the branch map used in `latex/Alexander.tex` on the actual
phase configuration space. The collision time and normal depend on the
initial configuration through the smaller root of the relative contact
quadratic. The branch applies the existing phase collision map between two
free flights. Its domain specifies a strictly nongrazing selected-pair contact
between zero and the prescribed endpoint time. Exclusion of contacts with
other pairs is a separate branch-selection condition.

The results here do not assume or assert volume preservation of this
configuration-dependent collision map.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped InnerProductSpace
open Boltzmann.Kinetic

noncomputable section

/-- Reduced discriminant for an affine relative contact trajectory. -/
def affineCollisionDiscriminant {d : ℕ} (epsilon : ℝ)
    (r u : Boltzmann.Position d) : ℝ :=
  ⟪r, u⟫_ℝ ^ 2 - ‖u‖ ^ 2 * (‖r‖ ^ 2 - epsilon ^ 2)

/-- The smaller contact root, with the actual relative-speed denominator. -/
def affineFirstCollisionTime {d : ℕ} (epsilon : ℝ)
    (r u : Boltzmann.Position d) : ℝ :=
  (-⟪r, u⟫_ℝ - Real.sqrt (affineCollisionDiscriminant epsilon r u)) / ‖u‖ ^ 2

/-- The oriented collision normal at the explicit smaller contact root. -/
def affineFirstCollisionNormal {d : ℕ} (epsilon : ℝ)
    (r u : Boltzmann.Position d) : Boltzmann.Velocity d :=
  epsilon⁻¹ • (r + affineFirstCollisionTime epsilon r u • u)

/-- The root formula satisfies the exact contact quadratic. -/
theorem affineFirstCollisionTime_quadratic {d : ℕ} (epsilon : ℝ)
    (r u : Boltzmann.Position d) (speed_pos : 0 < ‖u‖ ^ 2)
    (disc_nonneg : 0 ≤ affineCollisionDiscriminant epsilon r u) :
    ‖u‖ ^ 2 * (affineFirstCollisionTime epsilon r u) ^ 2 +
      2 * ⟪r, u⟫_ℝ * affineFirstCollisionTime epsilon r u +
        (‖r‖ ^ 2 - epsilon ^ 2) = 0 := by
  have hs := Real.sq_sqrt disc_nonneg
  unfold affineCollisionDiscriminant at hs
  have hu_ne : ‖u‖ ≠ 0 := by
    intro h
    simp [h] at speed_pos
  unfold affineFirstCollisionTime affineCollisionDiscriminant
  field_simp [hu_ne]
  nlinarith

/-- The explicit smaller root is an actual contact time. -/
theorem affineFirstCollisionTime_contact {d : ℕ} {epsilon : ℝ}
    (epsilon_pos : 0 < epsilon) (r u : Boltzmann.Position d)
    (speed_pos : 0 < ‖u‖ ^ 2)
    (disc_nonneg : 0 ≤ affineCollisionDiscriminant epsilon r u) :
    ‖r + affineFirstCollisionTime epsilon r u • u‖ = epsilon := by
  have hq := affineFirstCollisionTime_quadratic epsilon r u speed_pos disc_nonneg
  apply (sq_eq_sq₀ (norm_nonneg _) epsilon_pos.le).mp
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  nlinarith

/-- The radial coefficient at the smaller root is exactly minus the square
root of the discriminant, before normalizing by the diameter. -/
theorem affineFirstCollisionTime_radial {d : ℕ} (epsilon : ℝ)
    (r u : Boltzmann.Position d) (speed_pos : 0 < ‖u‖ ^ 2) :
    ⟪u, r + affineFirstCollisionTime epsilon r u • u⟫_ℝ =
      -Real.sqrt (affineCollisionDiscriminant epsilon r u) := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm r u]
  unfold affineFirstCollisionTime
  rw [div_mul_cancel₀ _ (ne_of_gt speed_pos)]
  ring

/-- Positive diameter and nonnegative discriminant produce the canonical
unit normal with the exact oriented contact relation. -/
theorem affineFirstCollisionNormal_contact {d : ℕ} {epsilon : ℝ}
    (epsilon_pos : 0 < epsilon) (r u : Boltzmann.Position d)
    (speed_pos : 0 < ‖u‖ ^ 2)
    (disc_nonneg : 0 ≤ affineCollisionDiscriminant epsilon r u) :
    r + affineFirstCollisionTime epsilon r u • u =
      epsilon • affineFirstCollisionNormal epsilon r u ∧
      ‖affineFirstCollisionNormal epsilon r u‖ = 1 := by
  constructor
  · simp [affineFirstCollisionNormal, smul_smul, epsilon_pos.ne']
  · rw [affineFirstCollisionNormal, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr epsilon_pos),
      affineFirstCollisionTime_contact epsilon_pos r u speed_pos disc_nonneg,
      inv_mul_cancel₀ epsilon_pos.ne']

/-- Strictly positive discriminant selects the incoming nongrazing contact,
with its quantitative normal coefficient. -/
theorem affineFirstCollisionNormal_strictIncoming {d : ℕ} {epsilon : ℝ}
    (epsilon_pos : 0 < epsilon) (r u : Boltzmann.Position d)
    (speed_pos : 0 < ‖u‖ ^ 2)
    (disc_pos : 0 < affineCollisionDiscriminant epsilon r u) :
    ⟪u, affineFirstCollisionNormal epsilon r u⟫_ℝ =
      -Real.sqrt (affineCollisionDiscriminant epsilon r u) / epsilon ∧
      ⟪u, affineFirstCollisionNormal epsilon r u⟫_ℝ < 0 := by
  rw [affineFirstCollisionNormal, real_inner_smul_right,
    affineFirstCollisionTime_radial epsilon r u speed_pos]
  constructor
  · ring
  · exact mul_neg_of_pos_of_neg (inv_pos.mpr epsilon_pos)
      (neg_neg_of_pos (Real.sqrt_pos.mpr disc_pos))

/-- Every actual strictly incoming contact is the explicit smaller root.
This identifies a geometrically selected first event with the smooth branch
formula, and proves positive discriminant from the contact laws. -/
theorem affineFirstCollisionTime_eq_of_strictContact {d : ℕ} (epsilon s : ℝ)
    (r u : Boltzmann.Position d) (speed_pos : 0 < ‖u‖ ^ 2)
    (contact : ‖r + s • u‖ = epsilon)
    (incoming : ⟪u, r + s • u⟫_ℝ < 0) :
    affineFirstCollisionTime epsilon r u = s ∧
      0 < affineCollisionDiscriminant epsilon r u := by
  have hq : ‖u‖ ^ 2 * s ^ 2 + 2 * ⟪r, u⟫_ℝ * s +
      (‖r‖ ^ 2 - epsilon ^ 2) = 0 := by
    have he := congrArg (fun x : ℝ => x ^ 2) contact
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at he
    nlinarith
  have hin : ⟪r, u⟫_ℝ + s * ‖u‖ ^ 2 < 0 := by
    simpa only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm r u] using incoming
  have hd : affineCollisionDiscriminant epsilon r u =
      (⟪r, u⟫_ℝ + s * ‖u‖ ^ 2) ^ 2 := by
    have hm := congrArg (fun x : ℝ => ‖u‖ ^ 2 * x) hq
    unfold affineCollisionDiscriminant
    nlinarith
  constructor
  · unfold affineFirstCollisionTime
    rw [hd, Real.sqrt_sq_eq_abs, abs_of_neg hin]
    apply (div_eq_iff (ne_of_gt speed_pos)).mpr
    ring
  · rw [hd]
    exact sq_pos_of_ne_zero (ne_of_lt hin)

/-- The selected pair's actual relative initial position. -/
def oneCollisionRelativePosition {d N : ℕ} (i j : Fin N)
    (Z : Boltzmann.Configuration d N) : Boltzmann.Position d :=
  (Z i).1 - (Z j).1

/-- The selected pair's actual relative initial velocity. -/
def oneCollisionRelativeVelocity {d N : ℕ} (i j : Fin N)
    (Z : Boltzmann.Configuration d N) : Boltzmann.Velocity d :=
  (Z i).2 - (Z j).2

/-- Configuration-dependent smaller contact time for a fixed ordered pair. -/
def oneCollisionTime {d N : ℕ} (epsilon : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) : ℝ :=
  affineFirstCollisionTime epsilon (oneCollisionRelativePosition i j Z)
    (oneCollisionRelativeVelocity i j Z)

/-- Configuration-dependent oriented collision normal for the fixed pair. -/
def oneCollisionNormal {d N : ℕ} (epsilon : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) : Boltzmann.Velocity d :=
  affineFirstCollisionNormal epsilon (oneCollisionRelativePosition i j Z)
    (oneCollisionRelativeVelocity i j Z)

/-- The selected-pair nongrazing branch domain. Other-pair event exclusions
are supplied separately when selecting a branch of the full dynamics. -/
def oneCollisionDomain {d N : ℕ} (epsilon t : ℝ) (i j : Fin N) :
    Set (Boltzmann.Configuration d N) :=
  {Z | 0 < ‖oneCollisionRelativeVelocity i j Z‖ ^ 2 ∧
    0 < affineCollisionDiscriminant epsilon (oneCollisionRelativePosition i j Z)
      (oneCollisionRelativeVelocity i j Z) ∧
    0 < oneCollisionTime epsilon i j Z ∧ oneCollisionTime epsilon i j Z < t}

/-- The actual one-collision branch: free transport to the computed contact,
the project's phase collision map at the computed normal, and free transport
for the remaining time. Other particles follow their unchanged free flights. -/
def oneCollisionBranch {d N : ℕ} (epsilon t : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) : Boltzmann.Configuration d N :=
  let tau := oneCollisionTime epsilon i j Z
  let omega := oneCollisionNormal epsilon i j Z
  let pair := phaseCollisionMap (freeTransport tau (Z i)) (freeTransport tau (Z j)) omega
  fun k => if k = i then freeTransport (t - tau) pair.1
    else if k = j then freeTransport (t - tau) pair.2 else freeTransport t (Z k)

/-- Exact first-particle output of the configuration branch. -/
theorem oneCollisionBranch_first {d N : ℕ} (epsilon t : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N) :
    oneCollisionBranch epsilon t i j Z i =
      freeTransport (t - oneCollisionTime epsilon i j Z)
        (phaseCollisionMap (freeTransport (oneCollisionTime epsilon i j Z) (Z i))
          (freeTransport (oneCollisionTime epsilon i j Z) (Z j))
          (oneCollisionNormal epsilon i j Z)).1 := by
  simp [oneCollisionBranch]

/-- Exact second-particle output, retaining distinct particle labels. -/
theorem oneCollisionBranch_second {d N : ℕ} (epsilon t : ℝ) (i j : Fin N)
    (distinct : i ≠ j) (Z : Boltzmann.Configuration d N) :
    oneCollisionBranch epsilon t i j Z j =
      freeTransport (t - oneCollisionTime epsilon i j Z)
        (phaseCollisionMap (freeTransport (oneCollisionTime epsilon i j Z) (Z i))
          (freeTransport (oneCollisionTime epsilon i j Z) (Z j))
          (oneCollisionNormal epsilon i j Z)).2 := by
  simp [oneCollisionBranch, distinct.symm]

/-- Every unselected particle has the exact unchanged free-flight output. -/
theorem oneCollisionBranch_other {d N : ℕ} (epsilon t : ℝ) (i j k : Fin N)
    (not_first : k ≠ i) (not_second : k ≠ j) (Z : Boltzmann.Configuration d N) :
    oneCollisionBranch epsilon t i j Z k = freeTransport t (Z k) := by
  simp [oneCollisionBranch, not_first, not_second]

/-- The branch contact is an actual pre-collisional contact of the transported
phase points, with a strictly negative collision coefficient. -/
theorem oneCollisionDomain_precollisional {d N : ℕ} {epsilon t : ℝ}
    (epsilon_pos : 0 < epsilon) (i j : Fin N) (Z : Boltzmann.Configuration d N)
    (in_domain : Z ∈ oneCollisionDomain epsilon t i j) :
    PrecollisionalAtNormal epsilon
      (freeTransport (oneCollisionTime epsilon i j Z) (Z i))
      (freeTransport (oneCollisionTime epsilon i j Z) (Z j))
      (oneCollisionNormal epsilon i j Z) ∧
    collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal epsilon i j Z) < 0 := by
  obtain ⟨hspeed, hdisc, _, _⟩ := in_domain
  have hc := affineFirstCollisionNormal_contact epsilon_pos
    (oneCollisionRelativePosition i j Z) (oneCollisionRelativeVelocity i j Z) hspeed hdisc.le
  have hi := affineFirstCollisionNormal_strictIncoming epsilon_pos
    (oneCollisionRelativePosition i j Z) (oneCollisionRelativeVelocity i j Z) hspeed hdisc
  have hp : (freeTransport (oneCollisionTime epsilon i j Z) (Z i)).1 -
      (freeTransport (oneCollisionTime epsilon i j Z) (Z j)).1 =
      oneCollisionRelativePosition i j Z + oneCollisionTime epsilon i j Z •
        oneCollisionRelativeVelocity i j Z := by
    simp only [freeTransport, oneCollisionRelativePosition, oneCollisionRelativeVelocity]
    module
  refine ⟨⟨⟨?_, hc.2⟩, hi.2.le⟩, hi.2⟩
  change (freeTransport (oneCollisionTime epsilon i j Z) (Z i)).1 -
    (freeTransport (oneCollisionTime epsilon i j Z) (Z j)).1 = _
  rw [hp]
  exact hc.1

private theorem contDiff_oneCollisionRelativePosition {d N : ℕ} (i j : Fin N) :
    ContDiff ℝ ⊤ (oneCollisionRelativePosition (d := d) i j) := by
  unfold oneCollisionRelativePosition
  fun_prop

private theorem contDiff_oneCollisionRelativeVelocity {d N : ℕ} (i j : Fin N) :
    ContDiff ℝ ⊤ (oneCollisionRelativeVelocity (d := d) i j) := by
  unfold oneCollisionRelativeVelocity
  fun_prop

/-- The explicit contact time is smooth wherever its discriminant and
relative-speed denominator are nonzero. -/
theorem contDiffAt_oneCollisionTime {d N : ℕ} (epsilon : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N)
    (speed_ne : ‖oneCollisionRelativeVelocity i j Z‖ ^ 2 ≠ 0)
    (disc_ne : affineCollisionDiscriminant epsilon (oneCollisionRelativePosition i j Z)
      (oneCollisionRelativeVelocity i j Z) ≠ 0) :
    ContDiffAt ℝ ⊤ (oneCollisionTime epsilon i j) Z := by
  have hr := contDiff_oneCollisionRelativePosition (d := d) i j
  have hu := contDiff_oneCollisionRelativeVelocity (d := d) i j
  have hb := hr.inner ℝ hu
  have ha := hu.norm_sq ℝ
  have hd := (hb.pow 2).sub (ha.mul ((hr.norm_sq ℝ).sub (contDiff_const (c := epsilon ^ 2))))
  exact (hb.contDiffAt.neg.sub (hd.contDiffAt.sqrt disc_ne)).div ha.contDiffAt speed_ne

/-- The configuration-dependent collision normal is smooth on the same
nondegenerate root region; the diameter is a fixed parameter. -/
theorem contDiffAt_oneCollisionNormal {d N : ℕ} (epsilon : ℝ) (i j : Fin N)
    (Z : Boltzmann.Configuration d N)
    (speed_ne : ‖oneCollisionRelativeVelocity i j Z‖ ^ 2 ≠ 0)
    (disc_ne : affineCollisionDiscriminant epsilon (oneCollisionRelativePosition i j Z)
      (oneCollisionRelativeVelocity i j Z) ≠ 0) :
    ContDiffAt ℝ ⊤ (oneCollisionNormal epsilon i j) Z := by
  have hr := (contDiff_oneCollisionRelativePosition (d := d) i j).contDiffAt (x := Z)
  have hu := (contDiff_oneCollisionRelativeVelocity (d := d) i j).contDiffAt (x := Z)
  have ht := contDiffAt_oneCollisionTime epsilon i j Z speed_ne disc_ne
  exact (contDiffAt_const (c := epsilon⁻¹)).smul (hr.add (ht.smul hu))

/-- Smoothness of the actual configuration branch with its variable contact
time and variable oriented normal, on the stated nongrazing domain. -/
theorem contDiffOn_oneCollisionBranch {d N : ℕ} (epsilon t : ℝ) (i j : Fin N) :
    ContDiffOn ℝ ⊤ (oneCollisionBranch (d := d) epsilon t i j)
      (oneCollisionDomain epsilon t i j) := by
  intro Z hZ
  have ht := contDiffAt_oneCollisionTime epsilon i j Z (ne_of_gt hZ.1)
    (ne_of_gt hZ.2.1)
  have hn := contDiffAt_oneCollisionNormal epsilon i j Z (ne_of_gt hZ.1)
    (ne_of_gt hZ.2.1)
  have hc : ContDiffAt ℝ ⊤ (fun W : Boltzmann.Configuration d N =>
      ⟪(W i).2 - (W j).2, oneCollisionNormal epsilon i j W⟫_ℝ) Z :=
    (contDiff_oneCollisionRelativeVelocity i j).contDiffAt.inner ℝ hn
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro k
  by_cases hki : k = i
  · simp only [oneCollisionBranch, ite_eq_left hki]
    unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
      collisionCoefficient Boltzmann.position Boltzmann.velocity
    dsimp only
    fun_prop
  · by_cases hkj : k = j
    · simp only [oneCollisionBranch, ite_eq_right hki, ite_eq_left hkj]
      unfold freeTransport phaseCollisionMap postVelocity postPartnerVelocity
        collisionCoefficient Boltzmann.position Boltzmann.velocity
      dsimp only
      fun_prop
    · simp only [oneCollisionBranch, ite_eq_right hki, ite_eq_right hkj]
      unfold freeTransport
      fun_prop

/-- In particular, the variable-time one-collision branch is continuous on
its actual nondegenerate branch domain. -/
theorem continuousOn_oneCollisionBranch {d N : ℕ} (epsilon t : ℝ) (i j : Fin N) :
    ContinuousOn (oneCollisionBranch (d := d) epsilon t i j)
      (oneCollisionDomain epsilon t i j) :=
  (contDiffOn_oneCollisionBranch epsilon t i j).continuousOn

end

end Boltzmann.HardSphere
