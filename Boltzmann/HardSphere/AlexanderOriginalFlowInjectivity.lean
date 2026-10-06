module

public import Boltzmann.HardSphere.AlexanderOriginalBackwardUniqueness
public import Boltzmann.HardSphere.AlexanderOriginalSemigroup

/-!
# Injectivity of the actual original forward flow

The domain is the exact set on which a literal original trajectory exists.
Backward comparison of two actual chosen trajectories gives injectivity;
no inverse trajectory, backward existence, or invariant two-sided regular
domain is presumed. In particular this result asserts no surjectivity on
the forward-existence domain and no measure-preservation conclusion.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open scoped NNReal

/-- For positive diameter, the actual original forward map is injective
on its exact existence domain, including incoming collision states and
time zero. Both comparison paths are certified by their actual existence,
not by an assumption that arbitrary candidates have modified-dynamics
certificates or no simultaneous collisions. -/
theorem alexanderOriginalFlow_injOn_existsDomain
    {d N : ℕ} {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) :
    Set.InjOn (alexanderOriginalFlow (d := d) (N := N) ε T)
      {Z | OriginalDynamicsExistsAt ε Z} := by
  intro Z hZ Z' hZ' state
  exact (alexanderOriginalTrajectory_spec hZ).initial_eq_of_eq_at
    (alexanderOriginalTrajectory_spec hZ') hε T state

end Boltzmann.HardSphere
