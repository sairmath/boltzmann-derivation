module

public import Boltzmann.HardSphere.AlexanderOneCollision

/-!
# The derivative of the actual contact time

The derivative of the explicit smaller quadratic root is obtained from its
proved contact equation. In particular the denominator is the genuine
strictly incoming relative normal velocity. This is the time correction
needed when computing the Jacobian of a fixed-time collision branch.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Filter
open scoped InnerProductSpace Topology

private def relativePositionCLM {d N : ℕ} (i j : Fin N) :
    Boltzmann.Configuration d N →L[ℝ] Boltzmann.Position d :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj i) -
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.proj j)

private def relativeVelocityCLM {d N : ℕ} (i j : Fin N) :
    Boltzmann.Configuration d N →L[ℝ] Boltzmann.Velocity d :=
  (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj i) -
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.proj j)

/-- The actual contact-time differential, with its nonzero incoming
coefficient and the complete free-flight position variation retained. -/
theorem fderiv_oneCollisionTime_apply {d N : ℕ} {epsilon t : ℝ}
    (hepsilon : 0 < epsilon) (i j : Fin N) (Z delta : Boltzmann.Configuration d N)
    (hZ : Z ∈ oneCollisionDomain epsilon t i j) :
    fderiv ℝ (oneCollisionTime epsilon i j) Z delta =
      -inner ℝ (oneCollisionNormal epsilon i j Z)
        (oneCollisionRelativePosition i j delta +
          oneCollisionTime epsilon i j Z • oneCollisionRelativeVelocity i j delta) /
        collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal epsilon i j Z) := by
  let r := relativePositionCLM (d := d) i j
  let u := relativeVelocityCLM (d := d) i j
  let tau := oneCollisionTime (d := d) epsilon i j
  have hr : HasFDerivAt (oneCollisionRelativePosition (d := d) i j) r Z := r.hasFDerivAt
  have hu : HasFDerivAt (oneCollisionRelativeVelocity (d := d) i j) u Z := u.hasFDerivAt
  have ht := ((contDiffAt_oneCollisionTime epsilon i j Z (ne_of_gt hZ.1)
    (ne_of_gt hZ.2.1)).differentiableAt (by simp)).hasFDerivAt
  have hnorm := (hr.add (ht.smul hu)).norm_sq
  have hspeed : ∀ᶠ W : Boltzmann.Configuration d N in 𝓝 Z,
      0 < ‖oneCollisionRelativeVelocity i j W‖ ^ 2 := by
    apply (isOpen_lt continuous_const (u.continuous.norm.pow 2)).mem_nhds
    exact hZ.1
  have hdisc : ∀ᶠ W : Boltzmann.Configuration d N in 𝓝 Z,
      0 < affineCollisionDiscriminant epsilon (oneCollisionRelativePosition i j W)
        (oneCollisionRelativeVelocity i j W) := by
    have hc : Continuous (fun W : Boltzmann.Configuration d N =>
        affineCollisionDiscriminant epsilon (oneCollisionRelativePosition i j W)
          (oneCollisionRelativeVelocity i j W)) := by
      unfold affineCollisionDiscriminant oneCollisionRelativePosition oneCollisionRelativeVelocity
      fun_prop
    exact (isOpen_lt continuous_const hc).mem_nhds hZ.2.1
  have hevent : (fun W : Boltzmann.Configuration d N =>
      ‖oneCollisionRelativePosition i j W + tau W • oneCollisionRelativeVelocity i j W‖ ^ 2)
      =ᶠ[𝓝 Z] (fun _ => epsilon ^ 2) := by
    filter_upwards [hspeed, hdisc] with W hs hd
    rw [show ‖oneCollisionRelativePosition i j W +
      tau W • oneCollisionRelativeVelocity i j W‖ = epsilon from
        affineFirstCollisionTime_contact hepsilon _ _ hs hd.le]
  have hzero := (hnorm.congr_of_eventuallyEq hevent.symm).unique
    (hasFDerivAt_const (epsilon ^ 2) Z)
  have happly := congrArg (fun L : Boltzmann.Configuration d N →L[ℝ] ℝ => L delta) hzero
  have hcontact := (affineFirstCollisionNormal_contact hepsilon
    (oneCollisionRelativePosition i j Z) (oneCollisionRelativeVelocity i j Z) hZ.1 hZ.2.1.le).1
  have hstrict := (oneCollisionDomain_precollisional hepsilon i j Z hZ).2
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.smulRight_apply,
    zero_apply, Pi.add_apply, Pi.smul_apply', innerSL_apply_apply,
    two_smul, ← two_mul] at happly
  change 2 * inner ℝ
      (oneCollisionRelativePosition i j Z + tau Z • oneCollisionRelativeVelocity i j Z)
      (r delta + (tau Z • u delta +
        fderiv ℝ tau Z delta • oneCollisionRelativeVelocity i j Z)) = 0 at happly
  change oneCollisionRelativePosition i j Z + tau Z • oneCollisionRelativeVelocity i j Z =
    epsilon • oneCollisionNormal epsilon i j Z at hcontact
  rw [hcontact] at happly
  have hrdelta : r delta = oneCollisionRelativePosition i j delta := rfl
  have hudelta : u delta = oneCollisionRelativeVelocity i j delta := rfl
  have hfactor : (2 * epsilon) *
      (inner ℝ (oneCollisionNormal epsilon i j Z)
        (oneCollisionRelativePosition i j delta + tau Z • oneCollisionRelativeVelocity i j delta) +
        fderiv ℝ tau Z delta *
          collisionCoefficient (Z i).2 (Z j).2 (oneCollisionNormal epsilon i j Z)) = 0 := by
    convert happly using 1
    simp only [hrdelta, hudelta, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      oneCollisionRelativePosition, oneCollisionRelativeVelocity, collisionCoefficient,
      real_inner_comm]
    ring
  have hcancel := (mul_eq_zero.mp hfactor).resolve_left (by positivity)
  apply (eq_div_iff (ne_of_lt hstrict)).mpr
  change fderiv ℝ tau Z delta * _ = _
  linarith

/-- Differentiating the actual normalized contact vector gives its complete
normal variation, including the variable contact time. -/
theorem fderiv_oneCollisionNormal_apply {d N : ℕ} {epsilon t : ℝ}
    (i j : Fin N) (Z delta : Boltzmann.Configuration d N)
    (hZ : Z ∈ oneCollisionDomain epsilon t i j) :
    fderiv ℝ (oneCollisionNormal epsilon i j) Z delta =
      epsilon⁻¹ • (oneCollisionRelativePosition i j delta +
        (oneCollisionTime epsilon i j Z • oneCollisionRelativeVelocity i j delta +
          fderiv ℝ (oneCollisionTime epsilon i j) Z delta •
            oneCollisionRelativeVelocity i j Z)) := by
  have hr := (relativePositionCLM (d := d) i j).hasFDerivAt (x := Z)
  have hu := (relativeVelocityCLM (d := d) i j).hasFDerivAt (x := Z)
  have ht := ((contDiffAt_oneCollisionTime epsilon i j Z (ne_of_gt hZ.1)
    (ne_of_gt hZ.2.1)).differentiableAt (by simp)).hasFDerivAt
  have hn := (hr.add (ht.smul hu)).const_smul epsilon⁻¹
  exact congrArg (fun L : Boltzmann.Configuration d N →L[ℝ] Boltzmann.Velocity d => L delta)
    hn.fderiv

end Boltzmann.HardSphere
