module

public import Boltzmann.HardSphere.NativeRadialSlabHeight
public import Boltzmann.HardSphere.PerpendicularOutputReadback

/-!
# Pointwise geometry of the native clock-gap incidence fiber


Locked arXiv:2408.07818v3, Proposition 9.3(2), Case 2, printed page 81,
(9.38)--(9.40). At an actual ambient residual with norm larger than the
positive radius, the proved native height chart has scalar product
`epsilon` with that residual. Consequently the literal inverse
`(timeF - timeG)^(-1) • (epsilon • eta - z)` belongs to the native
orthogonal complement of eta and reconstructs the original residual.

The existing radial height-chart readback and actual output-normal
displacement identity supply the geometry. Neither orthogonality nor a
source/measure/AE identity is assumed. The signed original clock gap is
unchanged. An actual intrinsic sphere point is retained, so no additional
dimension assumption is needed for this pointwise theorem.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.NativeIncidenceFiberReadback

open Set NativeSphereExactHeightLaw ActualOutputNormal

noncomputable section

/-- The actual height-chart normal, recovered native perpendicular
coordinate, and clock-gap residual satisfy all three literal readbacks.
The middle conclusion supplies the proof for a native subtype constructor. -/
theorem height_fiber_readbacks {d : ℕ} (n0 : CollisionNormal d)
    {epsilon : ℝ} (he : 0 < epsilon) (timeF timeG : ℝ)
    (different : timeF ≠ timeG) (z : Velocity d) (hz : epsilon < ‖z‖)
    (theta : Metric.sphere
      (0 : (Submodule.span ℝ {(outputNormal n0 0 z : Velocity d)})ᗮ) 1) :
    let n := outputNormal n0 0 z
    let eta := heightChart n (epsilon / ‖z‖) theta
    let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - z)
    inner ℝ (eta : Velocity d) z = epsilon ∧
      sigma ∈ (Submodule.span ℝ {(eta : Velocity d)})ᗮ ∧
      epsilon • (eta : Velocity d) - (timeF - timeG) • sigma = z := by
  let n := outputNormal n0 0 z
  let eta := heightChart n (epsilon / ‖z‖) theta
  let sigma := (timeF - timeG)⁻¹ • (epsilon • (eta : Velocity d) - z)
  have normPositive : 0 < ‖z‖ := he.trans hz
  have heightInterval : epsilon / ‖z‖ ∈ Ioo (-1) 1 :=
    ⟨lt_trans (by norm_num : (-1 : ℝ) < 0) (div_pos he normPositive),
      (div_lt_one normPositive).mpr hz⟩
  have radial : ‖z‖ • (n : Velocity d) = z := by
    simpa only [sub_zero] using
      PerpendicularOutputReadback.norm_sub_smul_outputNormal n0 (0 : Velocity d) z
  have height : inner ℝ (eta : Velocity d) z = epsilon := by
    calc
      _ = inner ℝ z (eta : Velocity d) := real_inner_comm z (eta : Velocity d)
      _ = inner ℝ (‖z‖ • (n : Velocity d)) (eta : Velocity d) :=
        congrArg (fun residual : Velocity d => inner ℝ residual (eta : Velocity d))
          radial.symm
      _ = ‖z‖ * (epsilon / ‖z‖) :=
        NativeRadialSlabHeight.inner_radial_heightChart n ‖z‖ heightInterval theta
      _ = epsilon := mul_div_cancel₀ epsilon normPositive.ne'
  have perpendicular : sigma ∈ (Submodule.span ℝ {(eta : Velocity d)})ᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    dsimp only [sigma]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, CollisionNormal.norm_coe, one_pow,
      mul_one, height, sub_self, mul_zero]
  have residual : epsilon • (eta : Velocity d) - (timeF - timeG) • sigma = z := by
    dsimp only [sigma]
    rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr different), one_smul,
      sub_sub_cancel]
  exact ⟨height, perpendicular, residual⟩

end

end Boltzmann.HardSphere.NativeIncidenceFiberReadback
