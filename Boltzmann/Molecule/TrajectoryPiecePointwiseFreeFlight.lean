module

public import Boltzmann.Molecule.TrajectoryPieceVirtualPhaseContact
public import Boltzmann.HardSphere.OriginalFlow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Pointwise free flight inside an actual piece neighborhood

Locked source: arXiv:2408.07818v3, equation (1.3), Definitions 3.7--3.8
and Definition 3.15, printed pages 4, 27--28 and 30--31. If the complete
carrier of an actual linear piece is a neighborhood of a nonnegative query,
its actual particle satisfies the literal pointwise equation (1.3) there.
The derivative is within the original real half-line Ici 0, so the query
may be zero. No ambient two-sided derivative is asserted at time zero.

The existing virtual phase supplies the actual free-flight formula on the
entire carrier. Continuity of Real.toNNReal transfers the relative piece
neighborhood to the real within-neighborhood; on nonnegative arguments its
coercion is exactly the original argument. Differentiating free transport
and the actual velocity reader therefore gives the required derivative.
Negative extension values are irrelevant and no original time is clamped.

Neighborhood membership is an explicit local premise here, not inferred
from mere membership in a half-open piece or from global admissibility.
There is no collision exclusion, molecular alignment, governing-rule,
prescribed-flow or physical-indicator assertion in this generic lemma.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.TrajectoryLinearPiece

open Filter Set Boltzmann.HardSphere
open scoped NNReal Topology

noncomputable section

/-- A genuine neighborhood inside an actual piece gives the source's
pointwise within-derivative free-flight law, including the right-hand law at zero. -/
theorem originalFreeFlightAt_of_times_mem_nhds
    {d N : ℕ} {gamma : RawTrajectory d N} {horizon : ℝ≥0}
    (piece : TrajectoryLinearPiece gamma horizon) (query : ℝ≥0)
    (neighborhood : piece.times ∈ 𝓝 query) :
    OriginalFreeFlightAt gamma piece.particle query := by
  have member : query ∈ piece.times := mem_of_mem_nhds neighborhood
  have actual := piece.eq_freeTransport_virtualPhase member
  have velocityEq : Boltzmann.velocity (gamma query piece.particle) = piece.virtualPhase.2 := by
    rw [actual]
    rfl
  have derivative : HasDerivAt
      (fun time : ℝ ↦ Kinetic.freeTransport time piece.virtualPhase)
      (piece.virtualPhase.2, 0) (query : ℝ) := by
    simpa only [Kinetic.freeTransport, one_smul, id_eq] using
      (((hasDerivAt_id (query : ℝ)).smul_const piece.virtualPhase.2).const_add
        piece.virtualPhase.1).prodMk (hasDerivAt_const (query : ℝ) piece.virtualPhase.2)
  have transfer : Tendsto Real.toNNReal (𝓝 (query : ℝ)) (𝓝 query) := by
    simpa only [Real.toNNReal_coe] using
      (continuous_real_toNNReal.continuousAt : ContinuousAt Real.toNNReal (query : ℝ)).tendsto
  have nearby : ∀ᶠ time : ℝ in 𝓝[Ici 0] (query : ℝ), time.toNNReal ∈ piece.times :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (transfer neighborhood)
  unfold OriginalFreeFlightAt
  rw [velocityEq]
  apply derivative.hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [nearby, self_mem_nhdsWithin] with time cell nonnegative
    change gamma time.toNNReal piece.particle = Kinetic.freeTransport time piece.virtualPhase
    simpa only [Real.coe_toNNReal time nonnegative] using
      piece.eq_freeTransport_virtualPhase cell
  · simpa only [originalParticleRealTimePath, Real.toNNReal_coe] using actual

end

end Boltzmann.Molecule.TrajectoryLinearPiece
