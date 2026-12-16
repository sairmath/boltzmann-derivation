module

public import Boltzmann.Molecule.Section14TErrorInputIntegral
public import Boltzmann.Estimates.Section14RegularizedDensityIdentity

/-!
# Error deletion on the actual regularized densities

The Section 14.3 Point 5 operation tree acts on the regularized source T.
Combine its every-root absolute-input deletion inequality with Point 4's
proved native recovery identity on both actual molecules. The comparison
holds at every observation phase and hence in the original Bol norm.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ExactDefinition320TErrorGeneration
open Classical MeasureTheory Kinetic
open scoped ENNReal
noncomputable section

variable {p : MoleculeData.Definition320TParameters} {M : LabeledMolecule}
  (g : ExactDefinition320TErrorGeneration p M) (hasAtom : Nonempty g.source.data.incidence.Atom)

private abbrev errorBoundary := M.section14RootBoundary g.section14_unique_root g.section14_connected g.section14_data.1
private abbrev sourceBoundary := g.source.section14RootBoundary g.source_isExactT.2.2.2.1
  (section14_exact_T_connected g.source_isExactT) hasAtom
private abbrev errorPresentation (atom : M.data.incidence.Atom) :=
  M.section14RootBoundaryPresentationEquiv g.section14_unique_root g.section14_connected g.section14_data.1 atom
private abbrev sourcePresentation (atom : g.source.data.incidence.Atom) :=
  g.source.section14RootBoundaryPresentationEquiv g.source_isExactT.2.2.2.1
    (section14_exact_T_connected g.source_isExactT) hasAtom atom
local notation "E" => errorBoundary g
local notation "S" => sourceBoundary g hasAtom
local notation "EP" => errorPresentation g
local notation "SP" => sourcePresentation g hasAtom

/-- The absolute original error input is dominated by the actual source
on which the proved Choice 2 tree operates, after BOTH regularizations. -/
theorem section14_error_regularizedDensity_le {d : ℕ}
    (errorSchedule : (E).data.incidence.Definition73AtomLinearization)
    (sourceSchedule : (S).data.incidence.Definition73AtomLinearization)
    (errorPresentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (sourcePresentations : g.source.data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (query : ℝ)
    (tau : PositiveLayerWidth) (density : PhasePoint d → ℝ) (measurableDensity : Measurable density)
    (phase : PhasePoint d) :
    M.section14RegularizedRetainedDensity g.section14_unique_root g.section14_connected g.section14_data.1
      errorSchedule (fun atom => EP atom (errorPresentations atom)) epsilon query
      (fun state => ENNReal.ofReal |(E).data.section14InputQ tau density state|) phase ≤
    g.source.section14RegularizedRetainedDensity g.source_isExactT.2.2.2.1
      (section14_exact_T_connected g.source_isExactT) hasAtom
      sourceSchedule (fun atom => SP atom (sourcePresentations atom)) epsilon query
      (fun state => ENNReal.ofReal |(S).data.section14InputQ tau density state|) phase := by
  have old := M.section14RegularizedRetainedDensity_eq_original
    g.section14_unique_root g.section14_connected g.section14_data.1
    errorSchedule (fun atom => EP atom (errorPresentations atom)) positive query
    (fun state => ENNReal.ofReal |(E).data.section14InputQ tau density state|)
    (((E).data.section14InputQ_measurable tau density measurableDensity).abs.ennreal_ofReal) phase
  have new := g.source.section14RegularizedRetainedDensity_eq_original
    g.source_isExactT.2.2.2.1 (section14_exact_T_connected g.source_isExactT) hasAtom
    sourceSchedule (fun atom => SP atom (sourcePresentations atom)) positive query
    (fun state => ENNReal.ofReal |(S).data.section14InputQ tau density state|)
    (((S).data.section14InputQ_measurable tau density measurableDensity).abs.ennreal_ofReal) phase
  exact old.le.trans ((g.section14_retained_inputQ_lintegral_le hasAtom errorSchedule sourceSchedule
    errorPresentations sourcePresentations positive (freeTransport (-query) phase) tau density
    measurableDensity).trans new.symm.le)

/-- Every weight uses the paper's ordinary supremum over all phases;
there is no exceptional-root or essential-supremum replacement. -/
theorem section14_error_regularized_bolNorm_le {d : ℕ}
    (errorSchedule : (E).data.incidence.Definition73AtomLinearization)
    (sourceSchedule : (S).data.incidence.Definition73AtomLinearization)
    (errorPresentations : M.data.incidence.Definition73AtomBranchPresentationFamily)
    (sourcePresentations : g.source.data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (query beta : ℝ)
    (tau : PositiveLayerWidth) (density : PhasePoint d → ℝ) (measurableDensity : Measurable density) :
    bolNorm beta (M.section14RegularizedRetainedDensity g.section14_unique_root g.section14_connected
      g.section14_data.1 errorSchedule (fun atom => EP atom (errorPresentations atom)) epsilon query
      (fun state => ENNReal.ofReal |(E).data.section14InputQ tau density state|)) ≤
    bolNorm beta (g.source.section14RegularizedRetainedDensity g.source_isExactT.2.2.2.1
      (section14_exact_T_connected g.source_isExactT) hasAtom
      sourceSchedule (fun atom => SP atom (sourcePresentations atom)) epsilon query
      (fun state => ENNReal.ofReal |(S).data.section14InputQ tau density state|)) :=
  bolNorm_mono (g.section14_error_regularizedDensity_le hasAtom errorSchedule sourceSchedule
    errorPresentations sourcePresentations positive query tau density measurableDensity)

end
end Boltzmann.Molecule.ExactDefinition320TErrorGeneration
