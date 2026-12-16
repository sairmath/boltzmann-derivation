module

public import Boltzmann.HardSphere.AlexanderScatteringTailDomain
public import Boltzmann.HardSphere.AlexanderOriginalLocalInterval

/-!
# Constructed original dynamics on an open scattering-tail cell

The geometric whole-future condition constructs the ORIGINAL Definition
1.1 trajectory, including its pointwise one-sided differential law at zero.
An arbitrary original trajectory is then equal to this actual free shear.
No existence, collision-finiteness or local-realization certificate is an
input. Forward invariance here concerns this free-tail cell only; it is
not full two-sided flow invariance or conull coverage by scattering charts.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

open Set
open Boltzmann.Kinetic
open scoped NNReal Topology

/-- Advancing a nondegenerate free tail preserves precisely the same
whole-future separation condition and original particle velocities. -/
theorem alexanderNondegenerateFreeTailDomain_mapsTo
    {d N : ℕ} {ε s : ℝ} (nonnegative : 0 ≤ s) :
    MapsTo (configurationFreeTransport s)
      (alexanderNondegenerateFreeTailDomain d N ε)
      (alexanderNondegenerateFreeTailDomain d N ε) := by
  intro Z tail i j different
  refine ⟨(tail i j different).1, ?_⟩
  intro t ht
  have separated := (tail i j different).2 (t + s) (add_nonneg ht nonnegative)
  simpa only [configurationFreeTransport, freeTransport_add] using separated

/-- Geometric separation for the entire half-line constructs ALL fields
of the literal original path, without assuming a trajectory certificate. -/
theorem original_configurationFreeTransport_of_nondegenerateFreeTail
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (positive : 0 < ε) (tail : Z ∈ alexanderNondegenerateFreeTailDomain d N ε) :
    OriginalHardSphereTrajectory ε Z
      (fun t : ℝ≥0 => configurationFreeTransport (t : ℝ) Z) where
  initial := by
    funext i
    exact freeTransport_zero (Z i)
  remainsNonoverlapping := by
    intro t i j different
    exact ((tail i j different).2 t t.property).le
  positionContinuous := by
    intro i
    unfold trajectoryPosition configurationFreeTransport freeTransport Boltzmann.position
    fun_prop
  velocityLeftContinuous := by
    intro i t
    change ContinuousWithinAt (fun _s : ℝ≥0 => (Z i).2) (Iic t) t
    exact continuousWithinAt_const
  contact_is_collision := by
    intro t i j ω different contact
    have separated := (tail i j different).2 t t.property
    exact ((ne_of_gt separated) (contactAtNormal_dist positive.le contact)).elim
  particleCollision_iff_velocityDiscontinuous := by
    intro i t
    constructor
    · rintro ⟨j, ω, collision⟩
      exact collision.firstDiscontinuous
    · intro discontinuous
      apply False.elim
      apply discontinuous
      change ContinuousAt (fun _s : ℝ≥0 => (Z i).2) t
      exact continuousAt_const
  freeFlight := by
    intro i t _noCollision
    have derivative := hasDerivAt_configurationFreeTransport_time_apply Z i (t : ℝ)
    apply derivative.hasDerivWithinAt.congr_of_mem _ t.property
    intro s hs
    change configurationFreeTransport (s.toNNReal : ℝ) Z i =
      configurationFreeTransport s Z i
    rw [Real.coe_toNNReal s hs]

/-- Unique existence on the actual open geometric tail cell. The witness
is the explicit physical free trajectory; arbitrary original paths are
compared by the original equations, not a supplied uniqueness field. -/
theorem existsUnique_original_of_nondegenerateFreeTail
    {d N : ℕ} {ε : ℝ} {Z : Boltzmann.Configuration d N}
    (positive : 0 < ε) (tail : Z ∈ alexanderNondegenerateFreeTailDomain d N ε) :
    ∃! γ : RawTrajectory d N, OriginalHardSphereTrajectory ε Z γ := by
  refine ⟨fun t => configurationFreeTransport (t : ℝ) Z,
    original_configurationFreeTransport_of_nondegenerateFreeTail positive tail, ?_⟩
  intro γ original
  funext t
  exact original.eq_freeTransport_of_nondegenerateFreeTail positive tail t

end Boltzmann.HardSphere
