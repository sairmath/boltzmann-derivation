module

public import Boltzmann.Estimates.Section14RegularizedVelocityTails
public import Boltzmann.Estimates.Section14MixedGaussianCompensation

/-!
# All velocity tails are literal compensated mixed inputs

The original every-root dyadic bound is expressed entirely with actual
mixed inputs, so their individual norm compensation and all-bottom
localization can be applied. The original selected set V, strict clocks,
plus shift and every original density factor remain inside each cutoff.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.LabeledMolecule
open Classical MeasureTheory Kinetic
open scoped ENNReal BigOperators
noncomputable section

variable (M : LabeledMolecule)
  (uniqueRoot : MoleculeData.HasUniqueRootLabeledOne M)
  (connected : ∀ line, HardSphere.definition57ExactComponentOfLine M (M.section14RootLine uniqueRoot) =
    HardSphere.definition57ExactComponentOfLine M line)
  (hasAtom : Nonempty M.data.incidence.Atom)
local notation "B" => M.section14RootBoundary uniqueRoot connected hasAtom

/-- The unrestricted actual mixed-input Bol norm reduces to literal
Gaussian-compensated input families with the original dyadic coefficients. -/
theorem section14_regularized_compensated_mixed_tail_bol {d : ℕ}
    (schedule : (B).data.incidence.Definition73AtomLinearization)
    (original : (B).data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon gamma : ℝ} (positive : 0 < epsilon) (gammaPositive : 0 < gamma) (gammaSmall : gamma ≤ 1)
    (query beta : ℝ) (tau : PositiveLayerWidth) (f remainder : PhasePoint d → ℝ)
    (measurableF : Measurable f) (measurableR : Measurable remainder)
    (V : Finset (B).data.incidence.Edge) (subset : V ⊆ (B).data.incidence.bottomEndEdges) :
    bolNorm beta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon query
      (fun state => ENNReal.ofReal |(B).data.section14SubleadingInputQ tau f remainder V state|)) ≤
      ∑' index : ℕ, ENNReal.ofReal (Real.exp (-(gamma / 8) * ((2 : ℝ) ^ index) ^ 2)) *
        bolNorm beta (M.section14RegularizedRetainedDensity uniqueRoot connected hasAtom schedule original epsilon query
          (fun state => if ∀ edge, ‖(state.1 edge).2‖ ≤ (2 : ℝ) ^ index then
            ENNReal.ofReal |(B).data.section14SubleadingInputQ tau
              (fun phase => Real.exp ((gamma / 2) * ‖phase.2‖ ^ 2) * f phase)
              (fun phase => Real.exp ((gamma / 2) * ‖phase.2‖ ^ 2) * remainder phase) V state| else 0)) := by
  have actual := M.section14_regularized_mixed_velocity_tail_bol uniqueRoot connected hasAtom schedule original
    positive gammaPositive gammaSmall query beta tau f remainder measurableF measurableR V
  dsimp only at actual
  simpa only [section14_mixed_absolute_gaussian_compensation (B).data tau f remainder V subset] using actual

end
end Boltzmann.Molecule.LabeledMolecule
