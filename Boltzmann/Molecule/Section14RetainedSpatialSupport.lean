module

public import Boltzmann.Molecule.Section14LineDisplacement
public import Boltzmann.Molecule.Definition73FixedTopContactSupport

/-!
# Section 14: actual retained-source spatial support at every fixed top

Every supplied fixed-top tuple has literal readback and regular contact
support under the EXISTING retained kernel. The proved original-line
position bound therefore transfers the actual input spatial and velocity
cutoffs to the transported fixed top. The whole retained integral vanishes
outside that ball. No fixed-slice AE restriction, assumed readback, or
pointwise state replacement is used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory RetainedFixedTopDisintegration FixedTopContactSupport
open scoped ENNReal

noncomputable section

/-- Actual input cutoffs force the whole retained integral to vanish
outside the derived output ball, for EVERY literal fixed-top tuple. -/
theorem section14_retained_integral_zero_outside_spatial_ball
    {M : RawIncidence} {d : ℕ}
    (schedule : M.Definition73AtomLinearization) (path : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (he : 0 < epsilon)
    (fixed : FixedTopPhase d M) (edge : FixedTopEdge M)
    {T R : ℝ} (timeNonnegative : 0 ≤ T) (velocityNonnegative : 0 ≤ R)
    (query spatialRadius : ℝ) (center : Position d)
    (Q : Definition73AllEdgeRealAssociatedVariables d M → ℝ≥0∞)
    (supported : ∀ state, Q state ≠ 0 →
      (∀ atom, |state.2 atom| ≤ T) ∧ (∀ originalEdge, ‖(state.1 originalEdge).2‖ ≤ R) ∧
        ‖(state.1 (path.lineEnds.bottomEndOf (M.lineOfEdge edge.1.1)).1).1 - center‖ ≤ spatialRadius)
    (outside : (2 * T * M.atomCount + |query|) * R + spatialRadius <
      ‖(Kinetic.freeTransport query (fixed edge)).1 - center‖) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule path presentations epsilon fixed) = 0 := by
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [retainedFixedTopKernel_ae_readback schedule path presentations epsilon fixed,
    retainedFixedTopKernel_ae_contact schedule path presentations he fixed] with state readback regular
  by_contra nonzero
  obtain ⟨times, velocities, bottom⟩ := supported state nonzero
  let line := M.lineOfEdge edge.1.1
  have read : state.1 edge.1.1 = fixed edge := congrFun readback edge
  have topRead : state.1 (path.lineEnds.topEndOf line).1 = fixed edge :=
    (congrArg (fun original : M.TopEnd => state.1 original.1)
      (path.lineEnds.topEndOf_lineOfEdge edge.1)).trans read
  have displacement := section14_transported_line_displacement path presentations epsilon state
    timeNonnegative velocityNonnegative regular times velocities line query
  have actual : ‖(Kinetic.freeTransport query (fixed edge)).1 -
      (state.1 (path.lineEnds.bottomEndOf line).1).1‖ ≤ (2 * T * M.atomCount + |query|) * R := by
    rw [topRead] at displacement
    exact displacement
  have triangle := norm_sub_le_norm_sub_add_norm_sub (Kinetic.freeTransport query (fixed edge)).1
    (state.1 (path.lineEnds.bottomEndOf line).1).1 center
  exact (not_le_of_gt outside) (triangle.trans (add_le_add actual bottom))

end

end Boltzmann.Molecule
