module

public import Boltzmann.Molecule.Section14FirstLayerLeadingEquivalence
public import Boltzmann.Molecule.Section14FirstLayerPhysicalRoot
public import Boltzmann.Estimates.Section14PaperLeadingRegularCutoff

/-!
# The original-layer leading sum after the actual clock change

Sum the existing canonical retained values over the original-layer leading
classes, with the normalized root phase prescribed by the proved signed
and absolute clock identities. The genuine layer-class equivalence proves
this entire original sum equals the first-layer expression, hence the
finite approximation already bounded at the actual real cutoff. The
prescribed physical IN/retained identification remains separate.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory Kinetic
noncomputable section

/-- The normalized canonical regular values summed on the original-layer
leading T quotient, retaining every original class with multiplicity one. -/
def section14OriginalLayerLeadingRegularSum
    (parameters : MoleculeData.Definition320TParameters) (n : ℕ)
    (below : n + 1 < parameters.clusterCap) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (input : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  letI := section14ActualLeadingClass_finite parameters n
  letI := Fintype.ofFinite (Section14ActualLeadingClass parameters n)
  ∑ C : Section14ActualLeadingClass parameters n,
    section14ActualLeadingRegularTerm parameters.section14FirstLayer rfl below
      (section14LeadingClassFirstLayer parameters C) epsilon tau input root

/-- The proved original-class equivalence supplies the complete layer
reindexing, not a representative-by-representative inclusion only. -/
theorem section14OriginalLayerLeadingRegularSum_eq_firstLayer
    (parameters : MoleculeData.Definition320TParameters) (n : ℕ)
    (below : n + 1 < parameters.clusterCap) {d : ℕ}
    (epsilon : ℝ) (tau : PositiveLayerWidth) (input : PhasePoint d → ℝ) (root : PhasePoint d) :
    section14OriginalLayerLeadingRegularSum parameters n below epsilon tau input root =
      section14ActualLeadingRegularSum parameters.section14FirstLayer rfl n below epsilon tau input root :=
  section14LeadingClassFirstLayer_sum parameters n
    (fun C => section14ActualLeadingRegularTerm parameters.section14FirstLayer rfl below C epsilon tau input root)

/-- The free input and all original-layer positive leading classes at the
literal real cutoff, evaluated at the physical observation phase. -/
def section14OriginalLayerLeadingRegularApproximation
    (parameters : MoleculeData.Definition320TParameters)
    (Lambda : ℝ) (cap : parameters.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (input : PhasePoint d → ℝ) (phase : PhasePoint d) : ℝ :=
  input (freeTransport (-(tau.val : ℝ)) phase) + ∑ i : Fin (section14PaperTreeOrderCount Lambda),
    section14OriginalLayerLeadingRegularSum parameters (i.val + 1)
      (section14PaperLeading_order_below parameters cap large i) epsilon tau input
        (freeTransport (-(tau.val : ℝ)) phase)

/-- Original-layer quotient reindexing, actual non-descendant cancellation
and the exact real cutoff identify this full regular expression with the
finite approximation to which the same-q leading estimate already applies. -/
theorem section14OriginalLayerLeadingRegularApproximation_eq_finite
    (parameters : MoleculeData.Definition320TParameters)
    (Lambda : ℝ) (cap : parameters.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (input : PhasePoint d → ℝ) (measurable : Measurable input) (phase : PhasePoint d) :
    section14OriginalLayerLeadingRegularApproximation parameters Lambda cap large epsilon tau input phase =
      section14FinitePositiveTreeApproximation (section14PaperTreeOrderCount Lambda)
        epsilon tau tau.val input (freeTransport (-(tau.val : ℝ)) phase) := by
  unfold section14OriginalLayerLeadingRegularApproximation
  simp_rw [section14OriginalLayerLeadingRegularSum_eq_firstLayer]
  exact section14PaperLeadingRegularApproximation_eq_finite parameters.section14FirstLayer rfl
    Lambda cap large hd positive tau input measurable (freeTransport (-(tau.val : ℝ)) phase)

end
end Boltzmann.Molecule
