module

public import Boltzmann.HardSphere.Equation571InitialGainForest
public import Boltzmann.HardSphere.Section5GeometricCSourceWeight

/-!
# Corrected initial forest weight

Each actual isolated vertex contributes exactly one `epsilon^upsilon`.
The selected initial links keep their original distance factors and their
individual contact-boundary conventions. The equation-(5.79) readback is
the original `H1` gain times precisely the selected `L2` edge product.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5InitialGainForestWeight

open Boltzmann.Molecule Boltzmann.Estimates
open scoped BigOperators

noncomputable section

/-- The corrected `1_L^epsilon`: one far factor for each isolated vertex,
followed by the unchanged product over actual, non-loop initial links. -/
def initialGainForestWeight {d : ℕ} {H0 : Finset ℕ}
    (forest : Equation571InitialGainForest H0) (epsilon : ℝ)
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (phases : LabelConfiguration d H0) : ℝ :=
  initialLinkFarFactor d epsilon ^ forest.gainSet.card *
    ∏ edge : forest.Edge, initialLinkDistanceFactor (boundary edge) d epsilon
      (Section5Equation588.literalInitialForestDistance phases edge.1)

/-- The actual initial density tensor with the corrected forest weight. -/
def initialGainForestInput {d : ℕ} {H0 : Finset ℕ}
    (forest : Equation571InitialGainForest H0) (epsilon : ℝ)
    (fA : ApproximateOneParticleDensity d)
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (phases : LabelConfiguration d H0) : ℝ :=
  (∏ label : Equation571InitialVertex H0, |fA 0 (phases label)|) *
    initialGainForestWeight forest epsilon boundary phases

/-- The isolated-vertex product is exactly the exponent appearing in the
penultimate line of (5.82), on the actual nonnegative epsilon range. -/
theorem initialGainForestWeight_eq_rpow {d : ℕ} {H0 : Finset ℕ}
    (forest : Equation571InitialGainForest H0) (epsilon : ℝ) (nonnegative : 0 ≤ epsilon)
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (phases : LabelConfiguration d H0) :
    initialGainForestWeight forest epsilon boundary phases =
      Real.rpow epsilon (initialLinkUpsilon d * (forest.gainSet.card : ℝ)) *
        ∏ edge : forest.Edge, initialLinkDistanceFactor (boundary edge) d epsilon
          (Section5Equation588.literalInitialForestDistance phases edge.1) := by
  unfold initialGainForestWeight
  apply congrArg (fun value : ℝ => value *
    ∏ edge : forest.Edge, initialLinkDistanceFactor (boundary edge) d epsilon
      (Section5Equation588.literalInitialForestDistance phases edge.1))
  simpa only [initialLinkFarFactor, Real.rpow_eq_pow] using
    (Real.rpow_mul_natCast nonnegative (initialLinkUpsilon d) forest.gainSet.card).symm

/-- Empty-gain compatibility is equality with the old physical input,
including the same phase coordinates and every original edge convention. -/
theorem initialGainForestInput_ofForest {d : ℕ} {H0 : Finset ℕ}
    (forest : Equation571InitialForestSummand H0) (epsilon : ℝ)
    (fA : ApproximateOneParticleDensity d)
    (boundary : forest.Edge → InitialLinkBoundaryConvention)
    (phases : LabelConfiguration d H0) :
    initialGainForestInput (Equation571InitialGainForest.ofForest forest)
        epsilon fA boundary phases =
      Section5GeometricCSourceWeight.initialForestInput forest epsilon fA boundary phases := by
  simp only [initialGainForestInput, initialGainForestWeight,
    Equation571InitialGainForest.ofForest_gainSet, Finset.card_empty, pow_zero, one_mul]
  rfl

/-- The actual `(H1,L2)` source keeps exactly the `(5.82)` gain and all
selected original `L2` edge factors. No new link is inserted at a gain. -/
theorem initialGainForestWeight_ofPenrose {d s : ℕ} (H1 : PaperLabelSubset s)
    (F : {output : Equation579UnorderedPenroseForest H1 //
      output ∈ (equation579UnorderedPenroseSpecification H1).range
        (equation579UnorderedPenrosePossibleEdges H1)})
    (epsilon : ℝ)
    (boundary : (Equation571InitialGainForest.ofPenrose H1 F).Edge →
      InitialLinkBoundaryConvention)
    (phases : LabelConfiguration d
      ((equation579UnorderedPenroseEdgeRealization H1).h0Candidate
        (equation579UnorderedPenroseSpecification H1) F).1) :
    initialGainForestWeight (Equation571InitialGainForest.ofPenrose H1 F)
        epsilon boundary phases =
      initialLinkFarFactor d epsilon ^ H1.1.card *
        ∏ edge : {edge : Equation579UnorderedPenroseEdge H1 //
            edge ∈ (equation579UnorderedPenroseSpecification H1).selected F.1},
          initialLinkDistanceFactor
            (boundary (Equation571InitialGainForest.ofPenroseEdgeEquiv H1 F edge)) d epsilon
            (Section5Equation588.literalInitialForestDistance phases
              (Equation571InitialGainForest.ofPenroseEdgeEquiv H1 F edge).1) := by
  classical
  rw [initialGainForestWeight, Equation571InitialGainForest.ofPenrose_gainSet]
  apply congrArg (fun value : ℝ => initialLinkFarFactor d epsilon ^ H1.1.card * value)
  exact (Fintype.prod_equiv (Equation571InitialGainForest.ofPenroseEdgeEquiv H1 F)
    _ _ (fun _ => rfl)).symm

end
end Boltzmann.HardSphere.Section5InitialGainForestWeight
