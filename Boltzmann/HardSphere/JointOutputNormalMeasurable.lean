module

public import Boltzmann.HardSphere.ActualOutputNormal

/-!
# Joint measurability of the actual output normal



Locked arXiv:2408.07818v3, Proposition 9.3(2), printed page 80,
(9.31)--(9.33). Both velocity arguments of the actual totalized output
direction may vary. The equality diagonal uses the given fixed unit
normal; its complement uses the normalized difference. No nonzero
displacement, finite measure or continuous-frame premise is required.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.JointOutputNormalMeasurable

open ActualOutputNormal

/-- The actual output direction is jointly Borel measurable in its two
velocity arguments, including their equality diagonal. -/
theorem measurable_outputNormal_joint {d : ℕ} (omega0 : CollisionNormal d) :
    Measurable (fun p : Velocity d × Velocity d => outputNormal omega0 p.1 p.2) := by
  classical
  have normalized : Measurable (fun p : Velocity d × Velocity d =>
      NormedSpace.normalize (p.2 - p.1)) := by
    unfold NormedSpace.normalize
    fun_prop
  have ambient : Measurable (fun p : Velocity d × Velocity d =>
      if p.2 = p.1 then (omega0 : Velocity d) else NormedSpace.normalize (p.2 - p.1)) :=
    Measurable.ite (isClosed_eq continuous_snd continuous_fst).measurableSet
      measurable_const normalized
  exact ambient.subtype_mk

end Boltzmann.HardSphere.JointOutputNormalMeasurable
