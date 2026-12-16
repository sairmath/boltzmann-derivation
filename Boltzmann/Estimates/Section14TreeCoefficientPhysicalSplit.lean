module

public import Boltzmann.Estimates.Section14TreeClassPhysicalRecurrence
public import Boltzmann.Estimates.Section14ActualTreeSeries
public import Boltzmann.Molecule.Section14TreeOrderSplitSum

/-! # Proposition 14.4: the actual finite coefficient split into physical root integrals -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal InnerProductSpace
noncomputable section

private def orderSplitData {n : ℕ} (split : Section14TreeTermOrderSplit n) :
    AtomKind × Section14TreeBranchClass × Section14TreeBranchClass :=
  (split.1, (section14TreeTermBranchEquiv split.2.1.val.1 split.2.2.1).val,
    (section14TreeTermBranchEquiv split.2.1.val.2 split.2.2.2).val)

private theorem orderSplitData_read {n : ℕ} (treeClass : Section14DescendantTreeClass (n + 1)) :
    orderSplitData (section14TreeClassOrderEquiv n treeClass) = section14TreeClassRootSplit treeClass := by
  have read : section14TreeTermOrderEquiv n (section14TreeClassOrderEquiv n treeClass) =
      section14TreeDescriptorOrderEquiv n (section14TreeClassRootEquiv (n + 1) treeClass) :=
    (section14TreeTermOrderEquiv n).apply_symm_apply _
  apply Prod.ext
  · exact congrArg (fun split : Section14TreeFiberOrderSplit n => split.1) read
  · apply Prod.ext
    · exact congrArg (fun split : Section14TreeFiberOrderSplit n => split.2.2.1.val) read
    · exact congrArg (fun split : Section14TreeFiberOrderSplit n => split.2.2.2.val) read

/-- Insert the proved physical original-class recursion into the proved
original order-split bijection. The actual order-(n+1) coefficient is the
finite sum over C/O, a+b=n and the two original child terms, each with
coefficient one. Consumer: P14.4's physical coefficient recursion and
its convergent series, then P6.1/Theorem1. No exchange of an infinite sum
with an integral is asserted by this finite identity. -/
theorem section14TreeClassIntegralCoefficient_physical_orderSplit (n : ℕ)
    {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
    (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
    (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
    (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ) (upper : time ≤ (tau.val : ℝ))
    (input : PhasePoint d → ℝ) (measurable : Measurable input)
    (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
    (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤) (rootPhase : PhasePoint d) :
    section14TreeClassIntegralCoefficient (n + 1) tau time input rootPhase =
      section14TreeOrderSplitSum n (fun split =>
        ∫ parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d),
          let pair := section14BoltzmannBranchPair split.1 rootPhase parameters
          (if split.1 = .O then -1 else 1) * max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
            (if parameters.1 ∈ Set.Ioo 0 time then
              section14TreeBranchSignedInput (section14TreeTermBranchEquiv split.2.1.val.1 split.2.2.1).val
                tau parameters.1 input pair.1 *
              section14TreeBranchSignedInput (section14TreeTermBranchEquiv split.2.1.val.2 split.2.2.2).val
                tau parameters.1 input pair.2 else 0)
          ∂Measure.prod (volume : Measure ℝ) (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))) := by
  let value := fun split : AtomKind × Section14TreeBranchClass × Section14TreeBranchClass =>
    ∫ parameters : ℝ × (HardSphere.CollisionNormal d × Velocity d),
      let pair := section14BoltzmannBranchPair split.1 rootPhase parameters
      (if split.1 = .O then -1 else 1) * max ⟪rootPhase.2 - parameters.2.2, (parameters.2.1 : Velocity d)⟫_ℝ 0 *
        (if parameters.1 ∈ Set.Ioo 0 time then
          section14TreeBranchSignedInput split.2.1 tau parameters.1 input pair.1 *
          section14TreeBranchSignedInput split.2.2 tau parameters.1 input pair.2 else 0)
      ∂Measure.prod (volume : Measure ℝ) (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))
  change section14TreeClassSum (n + 1) _ = section14TreeOrderSplitSum n (fun split => value (orderSplitData split))
  apply Eq.trans _ (section14TreeClassSum_orderSplit n (fun split => value (orderSplitData split)))
  apply congrArg (section14TreeClassSum (n + 1))
  funext treeClass
  rw [orderSplitData_read]
  exact section14TreeClassSignedInput_root_recurrence treeClass hd positiveLayers betaPositive largeLayers tau
    timeBudget previous inRange time upper input measurable spatial finite rootPhase

end
end Boltzmann.Molecule
