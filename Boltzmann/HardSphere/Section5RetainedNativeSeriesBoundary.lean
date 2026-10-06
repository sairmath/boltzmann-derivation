module

public import Boltzmann.HardSphere.Section5RetainedNativeContraction
public import Boltzmann.HardSphere.Section5ActualInitialTailL1
public import Boltzmann.HardSphere.Section5ActualMarginalContraction
public import Boltzmann.HardSphere.Proposition512Equation538IntegralTsum

/-!
# Original inner native series has a genuine L1 boundary

The original previous density supplies every factorial input norm tail.
Native complete-operator contraction gives the integrated norm series
before any nonroot integration, for both signed regular and full error
terms. No convergence of already integrated output rows is used backwards.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section
local instance nativeSeriesSigmaFinite (d count : ℕ) :
    SigmaFinite (volume : Measure (Configuration d count)) := Measure.pi.sigmaFinite _

private theorem series_bound {d count : ℕ}
    (density : ∀ N, Definition51FullConfiguration d N → ℝ)
    (inputL1 : ∀ N, Integrable (density N) volume)
    (inputTail : Summable (fun k : ℕ => definition48InverseFactorialReal k *
      ∫ initial : Definition51FullConfiguration d (count + k), |density (count + k) initial|))
    (operator : (Configuration d count → ℝ) → Configuration d count → ℝ)
    (contraction : ∀ rho, Integrable rho volume →
      Integrable (operator rho) volume ∧ (∫ output, |operator rho output|) ≤ ∫ initial, |rho initial|) :
    Definition538IntegralTsumBoundary volume (fun k output => (inverseFactorial k).toReal *
      operator (fun initial => ∫ tail : Configuration d k,
        density (count + k) (actualTailAppend initial tail)) output) := by
  let marginal (k : ℕ) (initial : Configuration d count) :=
    ∫ tail : Configuration d k, density (count + k) (actualTailAppend initial tail)
  have marginalL1 (k : ℕ) : Integrable (marginal k) volume :=
    (integrable_actualTailAppend _ (inputL1 (count + k))).2
  have outputL1 (k : ℕ) := (contraction (marginal k) (marginalL1 k)).1
  refine ⟨fun k => (outputL1 k).const_mul _, ?_⟩
  apply inputTail.of_norm_bounded
  intro k
  have coefficient : 0 ≤ (inverseFactorial k).toReal := ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg coefficient, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    ((contraction (marginal k) (marginalL1 k)).2.trans
      (integral_abs_actualTailAppend_le _ (inputL1 (count + k)))) coefficient

/-- The complete signed native row in (5.38) satisfies integral--series
interchange from the original actual initial law, before nonroot integration. -/
theorem actualRetainedNativeSeries_boundary
    {d N ell s : ℕ} {parameters : Definition57Parameters} {s_le_N : s ≤ N}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (split : Definition510Equation525526PhysicalSplitBoundary N ell s parameters s_le_N)
    (small : (definition510RootedTruncatedPenroseData (retainedBaseOriginal split) s_le_N).AllRootComponentsSmall
      parameters.Lambda split.source.2.1.1)
    (caps : ℕ → ℕ) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    let count := (retainedCanonicalOneLayer split).molecule.data.incidence.lineCount
    let flow := fun initial => geometricTrajectory (retainedCanonicalDeletion split)
      Identity.equivFin hd positive tau initial tau.1
    let weight := retainedNativePenroseWeight hd positive tau split small
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    Definition538IntegralTsumBoundary volume (fun k output => (inverseFactorial k).toReal *
      phaseFiberSumReal flow (fun initial => weight initial *
        ∫ tail : Configuration d k, previous (count + k) (appendConfiguration initial tail)) output) := by
  have boundary := series_bound
    (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0)
    (integrable_actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L capPositive f0)
    (summable_actualPreviousLayerDensity_factorialL1 hd positive caps parameters.Gamma tau.1 L capPositive f0 finite
      (retainedCanonicalOneLayer split).molecule.data.incidence.lineCount)
    _ (retainedNativeOperator_L1_bound hd positive tau split small f0 finite)
  simpa only [actualPreviousLayerDensity, actualTailAppend, Equiv.apply_symm_apply] using boundary

/-- The full unsigned chronological row has the same genuine native
integral--series boundary on its original cluster-capped carrier. -/
theorem actualPaperNativeSeries_boundary
    {d N ell : ℕ} {parameters : Definition57Parameters}
    (M : Definition57OneLayerMolecule ell) (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (clusterBounds : Definition57ExactEveryClusterWithinBounds parameters M.molecule)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (capPositive : 1 ≤ parameters.Lambda) (tau : PositiveLayerWidth)
    (index : Definition57ExactPaperOAtomIndexing M)
    (caps : ℕ → ℕ) (L : ℕ)
    (previousCaps : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    let count := M.molecule.data.incidence.lineCount
    let flow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
    let weight := canonicalNativePaperWeight M deleted bounds hd positive parameters.Lambda parameters.Gamma tau index
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    Definition538IntegralTsumBoundary volume (fun k output => (inverseFactorial k).toReal *
      phaseFiberSumReal flow (fun initial => weight initial *
        ∫ tail : Configuration d k, |previous (count + k) (appendConfiguration initial tail)|) output) := by
  have inputTail : Summable (fun k : ℕ => definition48InverseFactorialReal k *
      ∫ initial : Definition51FullConfiguration d (M.molecule.data.incidence.lineCount + k),
        abs (abs (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 _ initial))) := by
    simpa only [abs_abs] using summable_actualPreviousLayerDensity_factorialL1 hd positive caps
      parameters.Gamma tau.1 L previousCaps f0 finite M.molecule.data.incidence.lineCount
  have boundary := series_bound
    (fun N initial => |actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 N initial|)
    (fun N => (integrable_actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L previousCaps f0 N).abs)
    inputTail _ (canonicalNativePaperOperator_L1_bound M deleted bounds clusterBounds hd positive capPositive tau index f0 finite)
  simpa only [actualPreviousLayerDensity, actualTailAppend, Equiv.apply_symm_apply] using boundary

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
