module

public import Boltzmann.HardSphere.Section5RetainedNativeSeriesBoundary
public import Boltzmann.HardSphere.Section5ActualCorrelationRescaling
public import Boltzmann.Molecule.AssociatedIntegralRootNonrootFubini

/-!
# Actual native correlation series through the original nonroot integral

Use the original root/nonroot volume-preserving chart. The genuine native
L1 series boundary gives almost every legitimate nonroot integral and
interchange, and the original rescaled correlation equality identifies
that integral with the original associated-integral expression.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section
local instance nativeNonrootSigmaFinite (d count : ℕ) :
    SigmaFinite (volume : Measure (Configuration d count)) := Measure.pi.sigmaFinite _

private theorem ae_integrated_series {d : ℕ} (data : MoleculeData)
    (terms : ℕ → Configuration d data.incidence.lineCount → ℝ)
    (boundary : Definition538IntegralTsumBoundary volume terms)
    (a b : ℝ) (result : Configuration d data.incidence.lineCount → ℝ)
    (same : (fun point => a * ∑' k, terms k point) =ᵐ[volume] fun point => b * result point) :
    ∀ᵐ root : MoleculeRootConfiguration d data ∂volume,
      Summable (fun k => ∫ nonroot : MoleculeNonrootConfiguration d data,
        terms k (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) ∧
      a * (∑' k, ∫ nonroot : MoleculeNonrootConfiguration d data,
        terms k (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) =
      b * ∫ nonroot : MoleculeNonrootConfiguration d data,
        result (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)) := by
  haveI : SigmaFinite (volume : Measure (MoleculeRootConfiguration d data)) := Measure.pi.sigmaFinite _
  haveI : SigmaFinite (volume : Measure (MoleculeNonrootConfiguration d data)) := Measure.pi.sigmaFinite _
  let chart := moleculeConfigurationSplitMeasurableEquiv d data Identity.equivFin
  have preserving := (measurePreserving_moleculeConfigurationSplitMeasurableEquiv d data Identity.equivFin).symm chart
  let joint (k : ℕ) (point : MoleculeRootConfiguration d data × MoleculeNonrootConfiguration d data) :=
    terms k (chart.symm point)
  have jointL1 (k : ℕ) : Integrable (joint k) (volume.prod volume) :=
    preserving.integrable_comp_of_integrable (boundary.term_integrable k)
  have normBoundary : Definition538IntegralTsumBoundary volume
      (fun k root => ∫ nonroot : MoleculeNonrootConfiguration d data, ‖joint k (root, nonroot)‖) := by
    refine ⟨fun k => (jointL1 k).norm.integral_prod_left, ?_⟩
    refine boundary.integral_norm_summable.congr (fun k => ?_)
    simp only [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact ((integral_integral (jointL1 k).norm).trans
      (preserving.integral_comp chart.symm.measurableEmbedding (fun point => ‖terms k point‖))).symm
  have slicedSame := Measure.ae_ae_of_ae_prod (preserving.quasiMeasurePreserving.ae same)
  filter_upwards [ae_all_iff.mpr (fun k => (jointL1 k).prod_right_ae), normBoundary.ae_summable,
    slicedSame] with root termL1 norms equal
  have sliceBoundary : Definition538IntegralTsumBoundary volume
      (fun k nonroot => joint k (root, nonroot)) := ⟨termL1, norms⟩
  have read (point : MoleculeRootConfiguration d data × MoleculeNonrootConfiguration d data) :
      chart.symm point = assembleMoleculeConfiguration Identity.equivFin point :=
    moleculeConfigurationSplitMeasurableEquiv_symm_apply d data Identity.equivFin point
  refine ⟨?_, ?_⟩
  · simpa only [joint, read] using sliceBoundary.summable_integral
  · have law : a * (∑' k, ∫ nonroot, joint k (root, nonroot)) =
        b * ∫ nonroot, result (chart.symm (root, nonroot)) := by
      rw [← sliceBoundary.integral_tsum_eq_tsum_integral, ← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae equal
    simpa only [joint, read] using law

/-- The original actual regular retained row integrates to the exact
nonroot associated-integral expression in (5.32), with genuine summability. -/
theorem ae_actualRegularNonrootSeries
    {d N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := fits) two)
    (regular : actualRealizedPairIsRegular two pair) (caps : ℕ → ℕ) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    let split := actualRealizedPairSplit two pair
    let M := retainedCanonicalOneLayer split
    let count := M.molecule.data.incidence.lineCount
    let flow := fun initial => geometricTrajectory (retainedCanonicalDeletion split)
      Identity.equivFin hd positive tau initial tau.1
    let weight := retainedNativePenroseWeight hd positive tau split regular
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    ∀ᵐ root : MoleculeRootConfiguration d M.molecule.data ∂volume,
      Summable (fun k => (inverseFactorial k).toReal *
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          phaseFiberSumReal flow (fun initial => weight initial *
            ∫ tail : Configuration d k, previous (count + k) (appendConfiguration initial tail))
              (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) ∧
      epsilon ^ (s * (d - 1)) * (∑' k, (inverseFactorial k).toReal *
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          phaseFiberSumReal flow (fun initial => weight initial *
            ∫ tail : Configuration d k, previous (count + k) (appendConfiguration initial tail))
              (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) =
        associatedIntegralEpsilonFactor d M.molecule.data epsilon *
          ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
            phaseFiberSumReal flow (fun initial => weight initial * actualSignedCorrelation epsilon previous count initial)
              (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)) := by
  have boundary := actualRetainedNativeSeries_boundary hd positive tau (actualRealizedPairSplit two pair)
    regular caps L capPositive f0 finite
  have same := ae_actualRegularCorrelationSeries_rescaled two hd positive tau pair regular caps L capPositive f0 finite
  simpa only [integral_const_mul] using ae_integrated_series
    (retainedCanonicalOneLayer (actualRealizedPairSplit two pair)).molecule.data _ boundary _ _ _ same

/-- The full original chronological majorant integrates to the absolute
correlation version of (5.32), under the same actual input bounds. -/
theorem ae_actualPaperNonrootSeries
    {d N ell s : ℕ} {parameters : Definition57Parameters}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (clusterBounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (index : Definition57ExactPaperOAtomIndexing M) (caps : ℕ → ℕ) (L : ℕ)
    (previousCaps : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    let count := M.molecule.data.incidence.lineCount
    let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
    let weight := canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma tau index
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    ∀ᵐ root : MoleculeRootConfiguration d M.molecule.data ∂volume,
      Summable (fun k => (inverseFactorial k).toReal *
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          phaseFiberSumReal flow (fun initial => weight initial *
            ∫ tail : Configuration d k, |previous (count + k) (appendConfiguration initial tail)|)
              (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) ∧
      epsilon ^ (s * (d - 1)) * (∑' k, (inverseFactorial k).toReal *
        ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
          phaseFiberSumReal flow (fun initial => weight initial *
            ∫ tail : Configuration d k, |previous (count + k) (appendConfiguration initial tail)|)
              (assembleMoleculeConfiguration Identity.equivFin (root, nonroot))) =
        associatedIntegralEpsilonFactor d M.molecule.data epsilon *
          ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
            phaseFiberSumReal flow (fun initial => weight initial * |actualSignedCorrelation epsilon previous count initial|)
              (assembleMoleculeConfiguration Identity.equivFin (root, nonroot)) := by
  have boundary := actualPaperNativeSeries_boundary M deleted bounds clusterBounds hd positive capPositive tau index
    caps L previousCaps f0 finite
  have same := ae_actualPaperMajorantCorrelationSeries_rescaled M deleted bounds roots hd positive tau
    parameters.Lambda parameters.Gamma index caps L previousCaps f0 finite
  simpa only [integral_const_mul] using ae_integrated_series M.molecule.data _ boundary _ _ _ same

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
