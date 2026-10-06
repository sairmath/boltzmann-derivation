module

public import Boltzmann.HardSphere.Section5InitialGainForestWeight
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Actual corrected initial input: positivity and L1

The original tensor L1 theorem applies after retaining every edge factor and
the one isolated-vertex factor. All those weights are measurable and in [0,1]
in the original small-epsilon regime. No output integrability is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainForestWeight
open Classical MeasureTheory Boltzmann.Molecule
open scoped BigOperators
noncomputable section

/-- Initial positivity, tensor domination and L1 for the actual corrected
forest input used by the first native PAPER step. -/
theorem initialGainForestInput_nonnegative_integrable {d : ℕ} {H0 : Finset ℕ}
    (forest : Equation571InitialGainForest H0) {epsilon : ℝ}
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (fA : ApproximateOneParticleDensity d) (initialL1 : Integrable (fA 0))
    (boundary : forest.Edge → InitialLinkBoundaryConvention) :
    (∀ phases : LabelConfiguration d H0,
      0 ≤ initialGainForestInput forest epsilon fA boundary phases ∧
      initialGainForestInput forest epsilon fA boundary phases ≤
        ∏ label : Equation571InitialVertex H0, |fA 0 (phases label)|) ∧
      Integrable (initialGainForestInput forest epsilon fA boundary) := by
  let tensor : LabelConfiguration d H0 → ℝ :=
    fun phases => ∏ label : Equation571InitialVertex H0, |fA 0 (phases label)|
  let weight : LabelConfiguration d H0 → ℝ := initialGainForestWeight forest epsilon boundary
  have tensorL1 : Integrable tensor := Integrable.fintype_prod_dep (fun _ => initialL1.abs)
  have tensorNonnegative (phases : LabelConfiguration d H0) : 0 ≤ tensor phases :=
    Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have edgeMeasurable (edge : forest.Edge) : Measurable (fun phases : LabelConfiguration d H0 =>
      initialLinkDistanceFactor (boundary edge) d epsilon
        (Section5Equation588.literalInitialForestDistance phases edge.1)) := by
    apply (measurable_initialLinkDistanceFactor (boundary edge) d epsilon).comp
    obtain ⟨⟨left, right⟩, equal⟩ := Sym2.mk_surjective edge.1
    rw [← equal]
    change Measurable (fun phases : LabelConfiguration d H0 => dist (phases left).1 (phases right).1)
    exact (measurable_pi_apply left).fst.dist (measurable_pi_apply right).fst
  have weightMeasurable : Measurable weight :=
    measurable_const.mul (Finset.measurable_prod _ fun edge _ => edgeMeasurable edge)
  have gainNonnegative : 0 ≤ initialLinkFarFactor d epsilon ^ forest.gainSet.card :=
    (pow_pos (initialLinkFarFactor_pos positive) _).le
  have gainBound : initialLinkFarFactor d epsilon ^ forest.gainSet.card ≤ 1 :=
    pow_le_one₀ (initialLinkFarFactor_pos positive).le
      (Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le)
  have bounds (phases : LabelConfiguration d H0) : 0 ≤ weight phases ∧ weight phases ≤ 1 := by
    have edgeNonnegative : ∀ edge : forest.Edge,
        0 ≤ initialLinkDistanceFactor (boundary edge) d epsilon
          (Section5Equation588.literalInitialForestDistance phases edge.1) :=
      fun edge => (initialLinkDistanceFactor_pos (boundary edge) positive).le
    have edgeBound : ∀ edge : forest.Edge,
        initialLinkDistanceFactor (boundary edge) d epsilon
          (Section5Equation588.literalInitialForestDistance phases edge.1) ≤ 1 := by
      intro edge
      rcases initialLinkDistanceFactor_satisfies_printed_relation (boundary edge) d epsilon
        (Section5Equation588.literalInitialForestDistance phases edge.1) with near | far
      · exact near.2.le
      · rw [far.2]
        exact Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le
    exact ⟨mul_nonneg gainNonnegative (Finset.prod_nonneg fun edge _ => edgeNonnegative edge),
      (mul_le_of_le_one_left (Finset.prod_nonneg fun edge _ => edgeNonnegative edge) gainBound).trans
        (Finset.prod_le_one₀ (fun edge _ => edgeNonnegative edge) (fun edge _ => edgeBound edge))⟩
  have inputBounds (phases : LabelConfiguration d H0) :
      0 ≤ tensor phases * weight phases ∧ tensor phases * weight phases ≤ tensor phases :=
    ⟨mul_nonneg (tensorNonnegative phases) (bounds phases).1,
      mul_le_of_le_one_right (tensorNonnegative phases) (bounds phases).2⟩
  refine ⟨inputBounds, ?_⟩
  exact tensorL1.mono_nonneg
    (tensorL1.aestronglyMeasurable.mul weightMeasurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun phases => (inputBounds phases).1)
    (Filter.Eventually.of_forall fun phases => (inputBounds phases).2)

end
end Boltzmann.HardSphere.Section5InitialGainForestWeight
