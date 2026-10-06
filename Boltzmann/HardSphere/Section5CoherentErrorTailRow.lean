module

public import Boltzmann.HardSphere.Section5CoherentFullPlacementFamily
public import Boltzmann.HardSphere.Section5FullActualStandardTail
public import Boltzmann.HardSphere.Section5NativeRootIntegralPhysical
public import Boltzmann.HardSphere.Section5NativeActualMarginalPhysical

/-!
# Each original full error sector uses one fixed native molecule

The full broad error term in every containing sector is identified with the
standard absolute k-tail row of its minimal-sector native representative.
The complete original chronological weight and original nonroot volume stay
unchanged, providing the exact row for the original error correlation series.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

/-- Every broad complete original error k-sector term is the absolute
standard k-tail row of one fixed complete chronological native operator. -/
theorem ae_coherentFullErrorTail_eq_fixedNativeRow
    {d ell s oldN : ℕ} {parameters : Definition57Parameters} (cls : Definition511FError parameters ell s)
    (oldFits : definition537Definition511FErrorParticleCount cls - s ≤ oldN)
    (anchor : Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset oldN cls oldFits))
    (full : anchor.representative.1.data.IsFull) (permutation : NonrootLinePermutation anchor.representative.1)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (previousCaps : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (k : ℕ) :
    let q := definition537Definition511FErrorParticleCount cls - s
    let base := errorAnchorFullSectorClass cls oldFits anchor full permutation q le_rfl
    let M := fullErrorRetainedOneLayer base
    let current := errorAnchorFullSectorClass cls oldFits anchor full permutation (q + k) (Nat.le_add_right q k)
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    ∀ᵐ head : Configuration d s ∂volume,
      (∫ tail : Configuration d (q + k), fullErrorRetainedComplementMajorant current hd positive tau
        (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + (q + k))) (actualTailAppend head tail)) =
      ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
        phaseFiberSumReal (fun initial => geometricTrajectory (fullErrorRetainedDeletion base) Identity.equivFin hd positive tau initial tau.1)
          (fun initial => canonicalNativePaperWeight M (fullErrorRetainedDeletion base) (fullErrorRetained_labelBounds base)
            hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex base) initial *
            ∫ tail : Configuration d k, |previous (M.molecule.data.incidence.lineCount + k) (appendConfiguration initial tail)|)
          (assembleMoleculeConfiguration Identity.equivFin
            (remark513PaperConfigurationToMoleculeRoot M.molecule s (fullErrorRetainedRepresentative_conditions base).1.1.1.2.2.1
              ((paperConfigurationMeasurableEquiv d s).symm head), nonroot)) := by
  let q := definition537Definition511FErrorParticleCount cls - s
  let base := errorAnchorFullSectorClass cls oldFits anchor full permutation q le_rfl
  let current := errorAnchorFullSectorClass cls oldFits anchor full permutation (q + k) (Nat.le_add_right q k)
  obtain ⟨baseIso⟩ := (errorAnchorFullSectorClass_native cls oldFits anchor full permutation q le_rfl).1
  have currentData := errorAnchorFullSectorClass_native cls oldFits anchor full permutation (q + k) (Nat.le_add_right q k)
  obtain ⟨currentIso⟩ := currentData.1
  let iso := baseIso.trans currentIso.symm
  have count : (s + (q + k)) - (fullErrorRetainedOneLayer current).molecule.data.incidence.lineCount = k := by
    rw [currentData.2]
    have rootBound := definition537_rootIndex_le_definition511FErrorParticleCount cls
    dsimp only [q]
    omega
  have original := ae_fullActualErrorTerm_standardTail current hd positive capPositive tau caps L previousCaps f0
  have operators := ae_paperNativeActualMarginal_physical (fullErrorRetainedDeletion base) (fullErrorRetainedDeletion current)
    (fullErrorRetained_labelBounds base) (fullErrorRetained_labelBounds current) iso hd positive parameters.Lambda parameters.Gamma tau
    (fullErrorRetainedIndex base) (fullErrorRetainedIndex current) caps L f0 k
  have native := ae_actualPaperNonrootIntegral_physical iso
    (fullErrorRetainedRepresentative_conditions base).1.1.1.2.2.1
    (fullErrorRetainedRepresentative_conditions current).1.1.1.2.2.1 _ _ operators
  filter_upwards [original, native] with head first second
  rw [count] at first
  exact first.trans second.symm

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
