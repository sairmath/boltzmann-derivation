module

public import Boltzmann.HardSphere.SphereMeasure
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The actual positive-flux output direction



Locked arXiv:2408.07818v3, (9.31)--(9.32), printed page 80. A positive
normal displacement recovers its original unit normal exactly. The
direction is extended by one fixed normal at zero displacement only to
obtain a total measurable map. No continuity at zero, singular fiber law,
or positive transverse mass is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.ActualOutputNormal

open MeasureTheory

noncomputable section

/-- Literal output direction, with an explicit harmless totalization at
the fixed incoming velocity. -/
def outputNormal {d : ℕ} (omega0 : CollisionNormal d) (v y : Velocity d) :
    CollisionNormal d := by
  classical
  exact ⟨if y = v then (omega0 : Velocity d) else NormedSpace.normalize (y - v), by
    rw [Metric.mem_sphere, dist_zero_right]
    split_ifs with equal
    · exact CollisionNormal.norm_coe omega0
    · exact NormedSpace.norm_normalize (sub_ne_zero.mpr equal)⟩

/-- Away from zero displacement this is the original normalized difference. -/
theorem outputNormal_coe_of_ne {d : ℕ} (omega0 : CollisionNormal d)
    (v y : Velocity d) (different : y ≠ v) :
    (outputNormal omega0 v y : Velocity d) = ‖y - v‖⁻¹ • (y - v) := by
  simp only [outputNormal, different, ↓reduceIte, NormedSpace.normalize]

/-- The total direction is Borel measurable, without a continuous-frame
or nonzero-displacement assumption on the input function. -/
theorem measurable_outputNormal {d : ℕ} (omega0 : CollisionNormal d)
    (v : Velocity d) : Measurable (outputNormal omega0 v) := by
  classical
  have normalized : Measurable (fun y : Velocity d => NormedSpace.normalize (y - v)) := by
    unfold NormedSpace.normalize
    fun_prop
  have ambient : Measurable (fun y : Velocity d =>
      if y = v then (omega0 : Velocity d) else NormedSpace.normalize (y - v)) :=
    Measurable.ite (isClosed_eq continuous_id continuous_const).measurableSet
      measurable_const normalized
  exact ambient.subtype_mk

/-- Positive flux recovers the SAME original collision normal pointwise. -/
theorem outputNormal_add_pos_smul {d : ℕ} (omega0 omega : CollisionNormal d)
    (v : Velocity d) {r : ℝ} (positiveRadius : 0 < r) :
    outputNormal omega0 v (v + r • (omega : Velocity d)) = omega := by
  have normalNonzero : (omega : Velocity d) ≠ 0 := by
    intro zero
    have normOne := CollisionNormal.norm_coe omega
    simp only [zero, norm_zero] at normOne
    exact zero_ne_one normOne
  have displacementNonzero : r • (omega : Velocity d) ≠ 0 :=
    smul_ne_zero positiveRadius.ne' normalNonzero
  have different : v + r • (omega : Velocity d) ≠ v := by
    intro equal
    apply displacementNonzero
    exact add_left_cancel (equal.trans (add_zero v).symm)
  apply Subtype.ext
  simp only [outputNormal, different, ↓reduceIte, add_sub_cancel_left,
    NormedSpace.normalize_smul_of_pos positiveRadius,
    NormedSpace.normalize_eq_self_of_norm_eq_one (CollisionNormal.norm_coe omega)]

end

end Boltzmann.HardSphere.ActualOutputNormal
