module

public import Boltzmann.HardSphere.Section5GeometricCSourceWeight
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The actual initial forest input is integrable

The initial prior in the actual source-history recurrence is the original
literal forest product. In the paper regime its fixed edge factors are
measurable and lie in (0,1]. Thus the existing finite tensor L1 theorem
applies to the actual input, retaining every forest edge and its boundary
choice. This supplies the bottom input needed by the actual paper-history
contraction; no output L1 or finite geometric integral is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5GeometricCSourceWeight
open Classical MeasureTheory Boltzmann.Molecule
open scoped BigOperators
noncomputable section

private theorem distance_measurable {d : ℕ} {H0 : Finset ℕ}
    (pair : Sym2 (Equation571InitialVertex H0)) :
    Measurable (fun phases : LabelConfiguration d H0 =>
      Section5Equation588.literalInitialForestDistance phases pair) := by
  obtain ⟨⟨left, right⟩, equal⟩ := Sym2.mk_surjective pair
  rw [← equal]
  change Measurable (fun phases : LabelConfiguration d H0 =>
    dist (phases left).1 (phases right).1)
  exact (measurable_pi_apply left).fst.dist (measurable_pi_apply right).fst

/-- The genuine literal forest input of the source recurrence is L1 from
its one-particle initial input, for every original forest and boundary
choice in the paper's small-epsilon regime. -/
theorem initialForestInput_integrable {d : ℕ} {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0) {epsilon : ℝ}
    (positive : 0 < epsilon) (small : epsilon ≤ 1)
    (fA : ApproximateOneParticleDensity d) (initialL1 : Integrable (fA 0))
    (boundary : forest.Edge → InitialLinkBoundaryConvention) :
    Integrable (initialForestInput forest epsilon fA boundary) := by
  let tensor : LabelConfiguration d H0 → ℝ :=
    fun phases => ∏ label : {label : ℕ // label ∈ H0}, |fA 0 (phases label)|
  let edges : LabelConfiguration d H0 → ℝ := fun phases =>
    ∏ edge : forest.Edge, initialLinkDistanceFactor (boundary edge) d epsilon
      (Section5Equation588.literalInitialForestDistance phases edge.1)
  have tensorL1 : Integrable tensor := Integrable.fintype_prod_dep (fun _ => initialL1.abs)
  have edgesMeasurable : Measurable edges := by
    apply Finset.measurable_prod
    intro edge _
    exact (measurable_initialLinkDistanceFactor (boundary edge) d epsilon).comp
      (distance_measurable edge.1)
  have tensorNonnegative (phases : LabelConfiguration d H0) : 0 ≤ tensor phases :=
    Finset.prod_nonneg (fun _ _ => abs_nonneg _)
  have edgesNonnegative (phases : LabelConfiguration d H0) : 0 ≤ edges phases :=
    Finset.prod_nonneg (fun edge _ => (initialLinkDistanceFactor_pos (boundary edge) positive).le)
  have edgesBound (phases : LabelConfiguration d H0) : edges phases ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro edge _
      exact (initialLinkDistanceFactor_pos (boundary edge) positive).le
    · intro edge _
      rcases initialLinkDistanceFactor_satisfies_printed_relation (boundary edge) d epsilon
          (Section5Equation588.literalInitialForestDistance phases edge.1) with near | far
      · exact near.2.le
      · rw [far.2]
        exact Real.rpow_le_one positive.le small (initialLinkUpsilon_pos d).le
  exact tensorL1.mono_nonneg
    (tensorL1.aestronglyMeasurable.mul edgesMeasurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun phases => mul_nonneg (tensorNonnegative phases) (edgesNonnegative phases))
    (Filter.Eventually.of_forall fun phases => mul_le_of_le_one_right (tensorNonnegative phases) (edgesBound phases))

end
end Boltzmann.HardSphere.Section5GeometricCSourceWeight
