module

public import Boltzmann.Estimates.Section14TreeCoordinateIndependence

/-! # Equation (14.20): the physical recurrence on the original tree quotient -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal InnerProductSpace
noncomputable section

/-- Each original tree-class integral has the physical C/O root recursion
with its two actual original child classes. The coordinate independence,
proper child boundary and quotient representative invariance are proved
dependencies. Consumer: the actual class-summed P14.4 recurrence and
positive-layer P6.1, then Theorem1. -/
theorem section14TreeClassSignedInput_root_recurrence {n : ℕ} (treeClass : Section14DescendantTreeClass n)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ) (upper : time ≤ (tau.val : ℝ))
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤) (rootPhase : PhasePoint d) :
    section14TreeClassSignedInput treeClass tau time input rootPhase =
      ∫ parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d),
        let split := section14TreeClassRootSplit treeClass
        let pair := section14BoltzmannBranchPair split.1 rootPhase parameters
        (if split.1 = .O then -1 else 1) * max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
          (if parameters.1 ∈ Set.Ioo 0 time then
            section14TreeBranchSignedInput split.2.1 tau parameters.1 input pair.1 *
            section14TreeBranchSignedInput split.2.2 tau parameters.1 input pair.2 else 0)
        ∂Measure.prod (volume : Measure ℝ) (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d))) :=
  Section14DescendantTree.canonicalSignedZeroInput_root_recurrence hd positiveLayers betaPositive largeLayers tau
    timeBudget previous inRange input measurable spatial finite treeClass.out.2 time upper rootPhase

end
end Boltzmann.Molecule
