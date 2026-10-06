module

public import Boltzmann.Estimates.Section14ActualLeadingRegularSum
public import Boltzmann.Estimates.Section14PaperOrderCutoff

/-! # The literal real cutoff for the whole leading regular class sum -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Classical MeasureTheory
noncomputable section

/-- For the leading strict particle condition the auxiliary ceiling is an
exact encoding of the original real inequality, not a relaxed cutoff. -/
theorem section14PaperLeading_particleCap_iff
    (parameters : MoleculeData.Definition320TParameters) {Lambda : ℝ}
    (cap : parameters.clusterCap = ⌈Lambda⌉₊) (M : LabeledMolecule) :
    M.data.incidence.lineCount < parameters.clusterCap ↔
      (M.data.incidence.lineCount : ℝ) < Lambda := by
  rw [cap]
  exact Nat.lt_ceil

/-- Every retained original real order satisfies precisely the original
leading particle cutoff n+1<Lambda. -/
theorem section14PaperLeading_order_below
    (parameters : MoleculeData.Definition320TParameters) {Lambda : ℝ}
    (cap : parameters.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda)
    (i : Fin (section14PaperTreeOrderCount Lambda)) :
    (i.val + 1) + 1 < parameters.clusterCap := by
  have cutoff := (section14PaperTreeOrderEquiv large i).property.2
  change ((i.val + 1 : ℕ) : ℝ) < Lambda - 1 at cutoff
  rw [cap]
  apply Nat.lt_ceil.mpr
  push_cast at cutoff ⊢
  linarith

/-- Free input plus the complete original positive-order leading regular
family, at exactly the paper's strict real order cutoff. -/
def section14PaperLeadingRegularApproximation
    (parameters : MoleculeData.Definition320TParameters) (firstLayer : parameters.ell = 1)
    (Lambda : ℝ) (cap : parameters.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda)
    {d : ℕ} (epsilon : ℝ) (tau : PositiveLayerWidth) (input : PhasePoint d → ℝ) (root : PhasePoint d) : ℝ :=
  input root + ∑ i : Fin (section14PaperTreeOrderCount Lambda),
    section14ActualLeadingRegularSum parameters firstLayer (i.val + 1)
      (section14PaperLeading_order_below parameters cap large i) epsilon tau input root

/-- The whole original leading regular family reduces to the previously
estimated finite tree approximation, including its free term and exact real
cutoff. No class count, cancellation or integral value is supplied as a premise. -/
theorem section14PaperLeadingRegularApproximation_eq_finite
    (parameters : MoleculeData.Definition320TParameters) (firstLayer : parameters.ell = 1)
    (Lambda : ℝ) (cap : parameters.clusterCap = ⌈Lambda⌉₊) (large : 1 < Lambda)
    {d : ℕ} (hd : 0 < d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (input : PhasePoint d → ℝ) (measurable : Measurable input) (root : PhasePoint d) :
    section14PaperLeadingRegularApproximation parameters firstLayer Lambda cap large epsilon tau input root =
      section14FinitePositiveTreeApproximation (section14PaperTreeOrderCount Lambda)
        epsilon tau tau.val input root :=
  section14ActualLeadingRegularSum_finite_eq_approximation parameters firstLayer
    (section14PaperTreeOrderCount Lambda) (section14PaperLeading_order_below parameters cap large)
    hd positive tau input measurable root

end
end Boltzmann.Molecule
