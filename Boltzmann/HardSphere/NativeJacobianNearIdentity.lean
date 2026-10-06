module

public import Boltzmann.Basic.PhaseSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A dimension-only determinant threshold near the native identity


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 3,
printed page 82, the dimension-dependent constant convention in the
Jacobian step following (9.45). Continuity of the actual determinant
at the identity supplies a positive operator-norm threshold, fixed
before any geometric, frame, clock, radius or test parameters.

The threshold is shrunk to convert the open continuity neighborhood
into a closed norm bound. It is also at most one half. No claim that
the universal operator bound one half itself gives determinant bound
one half is made: the determinant threshold can depend on dimension.
This statement concerns only actual native Euclidean endomorphisms;
it does not assert injectivity of a nonlinear map, a source identity,
or a conditional change-of-variables law. Dimension zero is included.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeJacobianNearIdentity

noncomputable section

/-- A positive dimension-only closed operator-norm neighborhood of the
identity has absolute determinant at least one half. -/
theorem exists_positive_threshold_abs_det_ge_half (d : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 2 ∧
      ∀ L : Velocity d →L[ℝ] Velocity d,
        ‖L - ContinuousLinearMap.id ℝ (Velocity d)‖ ≤ delta →
          (1 / 2 : ℝ) ≤ |L.det| := by
  have continuousDet : Continuous (fun L : Velocity d →L[ℝ] Velocity d => L.det) :=
    ContinuousLinearMap.continuous_det
  have atIdentity : ContinuousAt (fun L : Velocity d →L[ℝ] Velocity d => L.det)
      (ContinuousLinearMap.id ℝ (Velocity d)) := continuousDet.continuousAt
  have identityDet : (ContinuousLinearMap.id ℝ (Velocity d)).det = 1 := by
    change LinearMap.det (LinearMap.id : Velocity d →ₗ[ℝ] Velocity d) = 1
    exact LinearMap.det_id
  obtain ⟨r, hr, hclose⟩ :=
    Metric.continuousAt_iff.mp atIdentity (1 / 2) (by norm_num)
  refine ⟨min (r / 2) (1 / 2),
    lt_min (half_pos hr) (by norm_num), min_le_right _ _, ?_⟩
  intro L hL
  have near : dist L (ContinuousLinearMap.id ℝ (Velocity d)) < r := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hL.trans (min_le_left _ _)) (half_lt_self hr)
  have determinantNear : |L.det - 1| < (1 / 2 : ℝ) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, identityDet] using hclose near
  have lower : -(1 / 2 : ℝ) < L.det - 1 := (abs_lt.mp determinantNear).1
  have determinantPositive : (1 / 2 : ℝ) < L.det := by linarith
  exact determinantPositive.le.trans (le_abs_self _)

end

end Boltzmann.HardSphere.NativeJacobianNearIdentity
