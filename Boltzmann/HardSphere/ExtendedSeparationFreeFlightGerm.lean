import Boltzmann.HardSphere.OriginalFlow
import Boltzmann.Kinetic.FreeTransport
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Pointwise free flight from an actual affine germ

Equation (1.3) follows from a free-transport formula on a relative
neighborhood of the query in the original nonnegative time axis. The
neighborhood includes the query, so the derivative uses its actual velocity
value. In particular, this result does not replace an incoming collision-time
value by its outgoing right limit.
-/

namespace Boltzmann.HardSphere

open Filter Set
open scoped NNReal Topology

noncomputable section

/-- A relative free-transport neighborhood implies the literal pointwise
equation (1.3), including its within-derivative interpretation at time zero.
The actual velocity at the query follows from the same neighborhood formula. -/
theorem originalFreeFlightAt_of_eventuallyEq_freeTransport
    {d N : ℕ} {gamma : RawTrajectory d N} {i : Fin N} {t : ℝ≥0}
    {z : Boltzmann.PhasePoint d}
    (germ : ∀ᶠ r : ℝ in 𝓝[Ici 0] (t : ℝ),
      gamma r.toNNReal i = Boltzmann.Kinetic.freeTransport r z) :
    OriginalFreeFlightAt gamma i t := by
  have actual : gamma t i = Boltzmann.Kinetic.freeTransport (t : ℝ) z := by
    have equal : (fun r : ℝ => gamma r.toNNReal i) =ᶠ[𝓝[Ici 0] (t : ℝ)]
        (fun r : ℝ => Boltzmann.Kinetic.freeTransport r z) := germ
    simpa only [Real.toNNReal_coe] using equal.eq_of_nhdsWithin t.property
  have velocityEq : Boltzmann.velocity (gamma t i) = z.2 := by
    rw [actual]
    rfl
  have derivative : HasDerivAt
      (fun r : ℝ => Boltzmann.Kinetic.freeTransport r z) (z.2, 0) (t : ℝ) := by
    simpa only [Boltzmann.Kinetic.freeTransport, one_smul, id_eq] using
      (((hasDerivAt_id (t : ℝ)).smul_const z.2).const_add z.1).prodMk
        (hasDerivAt_const (t : ℝ) z.2)
  unfold OriginalFreeFlightAt
  rw [velocityEq]
  apply derivative.hasDerivWithinAt.congr_of_eventuallyEq
  · exact germ
  · simpa only [originalParticleRealTimePath, Real.toNNReal_coe] using actual

end

end Boltzmann.HardSphere
