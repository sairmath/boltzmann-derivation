module

public import Boltzmann.HardSphere.Section5FullRetainedRootMarginal
public import Boltzmann.HardSphere.Section5ActualNativeMarginalInput

/-!
# Original full retained terms with the unchanged previous standard tail

Combine the actual full root marginal with symmetry of the original previous
density, propagated through all native raw predecessors. These are the full
regular and error terms, with their original clocks, weights and nonroot
volume, now in the exact standard input form used by the correlation series.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal
noncomputable section

private theorem regularRoots {N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (two : 2 ≤ parameters.Lambda)
    (retained : FullRegularRetainedClass (N := N) (ell := ell) (s := s) (parameters := parameters)) :
    (retainedCanonicalOneLayer (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained))).molecule.labels.rootLabelSet
      (retainedCanonicalOneLayer (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained))).molecule.data.layers = Finset.Icc 1 s :=
  (actualRealizedPairRetainedPhysicalIso two (fullRegularRetainedPair (s_le_N := fits) two retained)).rootLabelSet_eq.symm.trans
    (actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained)).realization.retainedWithExternalRoots_rootLabelsAreInitialSegment

/-- The complete original regular full-tail term has the original
standard previous marginal inside its complete native Penrose operator. -/
theorem ae_fullActualRegularTerm_standardTail
    {d ell s n : ℕ} {parameters : Definition57Parameters} {fits : s ≤ s + n}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (retained : FullRegularRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters))
    (caps : ℕ → ℕ) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer) (f0 : OneParticleProbabilityDensity d) :
    let pair := fullRegularRetainedPair (s_le_N := fits) two retained
    let split := actualRealizedPairSplit two pair
    let M := retainedCanonicalOneLayer split
    let m := M.molecule.data.incidence.lineCount
    let roots := regularRoots (fits := fits) two retained
    let density := actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    ∀ᵐ head : Configuration d s ∂volume,
      (∫ tail : Configuration d n, fullRegularRetainedComplementTerm (s_le_N := fits) two hd positive tau retained density
        (actualTailAppend head tail)) =
      ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
        phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion split)
          Identity.equivFin hd positive tau initial tau.1)
          (fun initial => retainedNativePenroseWeight hd positive tau split (fullRegularRetainedPair_regular two retained) initial *
            ∫ tail : Configuration d ((s + n) - m), previous (m + ((s + n) - m)) (appendConfiguration initial tail))
          (assembleMoleculeConfiguration Identity.equivFin
            (remark513PaperConfigurationToMoleculeRoot M.molecule s roots
              ((paperConfigurationMeasurableEquiv d s).symm head), nonroot)) := by
  let split := actualRealizedPairSplit two (fullRegularRetainedPair (s_le_N := fits) two retained)
  let M := retainedCanonicalOneLayer split
  let density := actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)
  have full := ae_fullRegularRetainedTerm_rootMarginal (fits := fits) two hd positive tau retained density
    (integrable_actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L capPositive f0 (s + n))
  have native := ae_actualNativeOperator_standardMarginal M (retainedCanonicalDeletion split)
    (retainedCanonical_labelBounds split) hd positive tau caps parameters.Gamma L f0
  have roots := ae_actualPaperNonrootIntegral_congr M.molecule (regularRoots (fits := fits) two retained) _ _
    (native.mono (fun _ law => (law (retainedNativePenroseWeight hd positive tau split
      (fullRegularRetainedPair_regular two retained))).1))
  filter_upwards [full, roots] with head first second
  exact first.trans second

/-- The entire broad original error term has the absolute original
standard previous marginal inside its complete chronological operator. -/
theorem ae_fullActualErrorTerm_standardTail
    {d ell s n : ℕ} {parameters : Definition57Parameters}
    (retained : FullErrorRetainedClass (N := s + n) (ell := ell) (s := s) (parameters := parameters))
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ)
    (previousCaps : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer) (f0 : OneParticleProbabilityDensity d) :
    let M := fullErrorRetainedOneLayer retained
    let m := M.molecule.data.incidence.lineCount
    let roots := (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.1
    let density := actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    ∀ᵐ head : Configuration d s ∂volume,
      (∫ tail : Configuration d n, fullErrorRetainedComplementMajorant retained hd positive tau density (actualTailAppend head tail)) =
      ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
        phaseFiberSumReal (fun initial => geometricTrajectory (fullErrorRetainedDeletion retained)
          Identity.equivFin hd positive tau initial tau.1)
          (fun initial => canonicalNativePaperWeight M (fullErrorRetainedDeletion retained) (fullErrorRetained_labelBounds retained)
            hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex retained) initial *
              ∫ tail : Configuration d ((s + n) - m), |previous (m + ((s + n) - m)) (appendConfiguration initial tail)|)
          (assembleMoleculeConfiguration Identity.equivFin
            (remark513PaperConfigurationToMoleculeRoot M.molecule s roots
              ((paperConfigurationMeasurableEquiv d s).symm head), nonroot)) := by
  let M := fullErrorRetainedOneLayer retained
  have rootLabels : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s :=
    (fullErrorRetainedRepresentative_conditions retained).1.1.1.2.2.1
  let density := actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)
  have full := ae_fullErrorRetainedMajorant_rootMarginal retained hd positive capPositive tau density
    (integrable_actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L previousCaps f0 (s + n))
  have native := ae_actualNativeOperator_standardMarginal M (fullErrorRetainedDeletion retained)
    (fullErrorRetained_labelBounds retained) hd positive tau caps parameters.Gamma L f0
  have roots := ae_actualPaperNonrootIntegral_congr M.molecule rootLabels _ _
    (native.mono (fun _ law => (law (canonicalNativePaperWeight M (fullErrorRetainedDeletion retained)
      (fullErrorRetained_labelBounds retained) hd positive parameters.Lambda parameters.Gamma tau
      (fullErrorRetainedIndex retained))).2))
  filter_upwards [full, roots] with head first second
  exact first.trans second

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
