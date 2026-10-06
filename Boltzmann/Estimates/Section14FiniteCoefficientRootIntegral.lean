module

public import Boltzmann.Estimates.Section14TreeClassRootIntegrable
public import Boltzmann.Estimates.Section14ActualTreeSeries

/-! # Proposition 14.4: finite original-class sums commute with the physical root integral -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

variable {d L : ℕ} (hd : 0 < d) (positiveLayers : 0 < L) {beta : ℝ} (betaPositive : 0 < beta)
  (largeLayers : beta ≤ 40 * (L : ℝ)) (tau : PositiveLayerWidth) {T : ℝ}
  (timeBudget : (L : ℝ) * (tau.val : ℝ) ≤ T)
  (previous : ℕ) (inRange : previous + 1 ≤ L) (time : ℝ) (upper : time ≤ (tau.val : ℝ))
  (input : PhasePoint d → ℝ) (measurable : Measurable input)
  (spatial : ∀ velocity, Continuous (fun position : Position d => input (position, velocity)))
  (finite : bolNormReal (Boltzmann.layerBeta L beta previous) input ≠ ⊤) (rootPhase : PhasePoint d)

local notation "mu" => Measure.prod (volume : Measure ℝ)
  (Measure.prod (HardSphere.collisionSphereMeasure d) (volume : Measure (Velocity d)))

include hd positiveLayers betaPositive largeLayers timeBudget inRange upper measurable spatial finite

/-- The actual finite class-root sum is integrable. Each summand's
integrability is produced from its existing whole-tree source.
Consumer: finite and then convergent P14.4 coefficient recursion. -/
theorem integrable_section14TreeClassRootSum (n : ℕ) :
    Integrable (fun parameters => section14TreeClassSum n (fun treeClass =>
      section14TreeRootClassIntegrand (section14TreeClassRootSplit treeClass) tau time input rootPhase parameters)) mu := by
  letI := section14DescendantTreeClass_finite n
  letI : Fintype (Section14DescendantTreeClass n) := Fintype.ofFinite _
  exact integrable_finsetSum Finset.univ (fun treeClass _ =>
    integrable_section14TreeClassRootIntegrand treeClass hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange time upper input measurable spatial finite rootPhase)

/-- The actual coefficient equals the integral of the whole finite
original-class root sum. No integrability assumption is supplied by the
caller; the proved class sources justify the signed interchange. -/
theorem section14TreeClassIntegralCoefficient_eq_rootIntegral (n : ℕ) :
    section14TreeClassIntegralCoefficient n tau time input rootPhase =
      ∫ parameters, section14TreeClassSum n (fun treeClass =>
        section14TreeRootClassIntegrand (section14TreeClassRootSplit treeClass) tau time input rootPhase parameters) ∂mu := by
  letI := section14DescendantTreeClass_finite n
  letI : Fintype (Section14DescendantTreeClass n) := Fintype.ofFinite _
  have integrable (treeClass : Section14DescendantTreeClass n) :=
    integrable_section14TreeClassRootIntegrand treeClass hd positiveLayers betaPositive largeLayers tau timeBudget
      previous inRange time upper input measurable spatial finite rootPhase
  change (∑ treeClass : Section14DescendantTreeClass n, section14TreeClassSignedInput treeClass tau time input rootPhase) =
    ∫ parameters, ∑ treeClass : Section14DescendantTreeClass n,
      section14TreeRootClassIntegrand (section14TreeClassRootSplit treeClass) tau time input rootPhase parameters ∂mu
  rw [integral_finsetSum _ (fun treeClass _ => integrable treeClass)]
  apply Finset.sum_congr rfl
  intro treeClass _
  exact section14TreeClassSignedInput_root_recurrence treeClass hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time upper input measurable spatial finite rootPhase

/-- After the justified finite interchange, the integrand is the exact
original root/two-child descriptor sum, with multiplicity one. Consumer:
the physical quadratic coefficient recursion in P14.4, then P6.1. -/
theorem section14TreeClassIntegralCoefficient_eq_descriptorIntegral (n : ℕ) :
    section14TreeClassIntegralCoefficient n tau time input rootPhase =
      ∫ parameters, section14TreeRootDescriptorSum n (fun descriptor =>
        section14TreeRootClassIntegrand descriptor.val tau time input rootPhase parameters) ∂mu := by
  apply (section14TreeClassIntegralCoefficient_eq_rootIntegral hd positiveLayers betaPositive largeLayers tau timeBudget
    previous inRange time upper input measurable spatial finite rootPhase n).trans
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro parameters
  exact section14TreeClassSum_rootSplit n (fun descriptor =>
    section14TreeRootClassIntegrand descriptor.val tau time input rootPhase parameters)

end
end Boltzmann.Molecule
