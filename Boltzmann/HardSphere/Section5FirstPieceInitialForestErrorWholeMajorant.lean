module

public import Boltzmann.HardSphere.Section5FirstPieceInitialForestErrorPaperMajorant
public import Boltzmann.HardSphere.Section5ChosenFirstErrorGeometricMajorant

/-!
# The original given-forest first error PAPER term has its whole-Q majorant

Compose the original PAPER-to-chosen-row estimate with the genuine
single-piece-to-whole structural reader. Both estimates use the same
literal Icc root, chosen error source, actual forest-edge boundary,
epsilon and time-zero density. The whole candidate is the one used by the
existing attached-source injection into the original exact error root fiber.
No initial E0 forest expansion or additional product backend is introduced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5FirstPieceInitialForestErrorWholeMajorant

open Classical MeasureTheory Boltzmann.Molecule
open Section5FirstPieceInitialForestErrorSourceInjection
open Section5FirstPieceInitialForestErrorPaperMajorant Section5ChosenFirstErrorGeometricMajorant
open Section5GeometricCSourceWeight Definition317ActualGeometricDynamics
open Section5ActualAE.Topological
open scoped BigOperators NNReal ENNReal
noncomputable section

variable {parameters : Proposition325Parameters}
  {ell : PositiveCumulantLayerIndex parameters.L} {s : ℕ}
  (first : ell.1 = 1)
  (source : Source (parameters.definition57ParametersAt ell) ell.1 s)

private abbrev representative := definition511FErrorRemark513ChosenNormalizedRepresentative
  (parameters.definition57ParametersAt ell) ell.1 s source.1.1

private def original : Definition57OneLayerMolecule 1 where
  molecule := (representative source).1
  layer_positive := le_rfl
  lowestLayer_eq := (representative source).2.1.2.1.1.trans first
  highestLayer_eq := (representative source).2.1.2.1.2.trans first

/-- The actual original native PAPER term for a given literal first forest
is bounded at the SAME original root by the whole geometric absolute-Q
integral of its injected error source. A single conull set works before all
fA and original forest-edge boundary choices, and permits an infinite bound. -/
theorem ae_firstErrorForestPaper_whole_majorant
    (full : (representative source).1.data.IsFull)
    (deleted : AllODeletedCMolecule (original first source).molecule.data)
    {N : ℕ} (bounds : ∀ line, (original first source).molecule.labels line ∈ Finset.Icc 1 N)
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (index : Definition57ExactPaperOAtomIndexing (original first source)) :
    ∀ᵐ root : LabelConfiguration d (Finset.Icc 1 s) ∂volume,
      ∀ (fA : ApproximateOneParticleDensity d) (boundary : source.2.2.Edge → InitialLinkBoundaryConvention),
        ENNReal.ofReal |associatedIntegralEpsilonFactor d (original first source).molecule.data epsilon *
          (∫ nonroot : MoleculeNonrootConfiguration d (original first source).molecule.data,
            phaseFiberSumReal (fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1)
              (fun initial => canonicalNativePaperWeight (original first source) deleted bounds hd positive
                (parameters.definition57ParametersAt ell).Lambda (parameters.definition57ParametersAt ell).Gamma
                tau index initial *
                sourceInput (original first source).molecule source.2.1.1 source.2.1.2
                  (fun point => |fA 0 point|) (initialForestInput source.2.2 epsilon fA boundary) initial)
              (assembleMoleculeConfiguration Identity.equivFin
                (rootConfigurationFromLabels (original first source).molecule
                  (representative source).2.1.2.2.1 root, nonroot)))| ≤
          chosenFirstErrorWholeMajorant first source full hd positive tau fA
            (chosenForestBoundary first source boundary) root := by
  have paper := ae_firstErrorForestPaper_chosenPositive_majorant first source deleted
    (chosenFirstErrorDeletion first source full) bounds hd positive tau index
  have whole := ae_chosenFirstErrorSource_geometric_whole_majorant first source full hd positive tau
  filter_upwards [paper, whole] with root native geometric
  intro fA boundary
  exact (native fA boundary).trans (geometric fA (chosenForestBoundary first source boundary))

end
end Boltzmann.HardSphere.Section5FirstPieceInitialForestErrorWholeMajorant
