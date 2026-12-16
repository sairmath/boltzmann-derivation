module

public import Boltzmann.HardSphere.Section5RetainedActualCorrelationSeries
public import Boltzmann.HardSphere.Proposition512Equation533Parameters

/-!
# The exact original epsilon factor after the actual tail-series collapse

Reuse the paper-root physical isomorphism and the existing scalar
prefactor identity. The actual regular and full chronological error
series therefore carry exactly the associated-integral factor of (5.32).
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section

private theorem prefactors {d s : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (M : LabeledMolecule) (roots : M.labels.rootLabelSet M.data.layers = Finset.Icc 1 s) :
    epsilon ^ (s * (d - 1)) * (epsilon ^ (M.data.incidence.lineCount * (d - 1)))⁻¹ =
      associatedIntegralEpsilonFactor d M.data epsilon := by
  simpa only [RawIncidence.particleLineNumber_eq_lineCount, zpow_neg, zpow_natCast, Nat.mul_comm] using
    (definition533_epsilon_prefactors_mul_eq_associatedIntegralEpsilonFactor (d := d) positive M s roots)

/-- The actual original regular pair supplies its own paper root count.
Its complete factorial tail series has exactly the epsilon prefactor in (5.32). -/
theorem ae_actualRegularCorrelationSeries_rescaled
    {d N ell s : ℕ} {parameters : Definition57Parameters} {fits : s ≤ N}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
    (tau : PositiveLayerWidth) (pair : ActualFullRealizedPair (N := N) (ell := ell) (s_le_N := fits) two)
    (regular : actualRealizedPairIsRegular two pair) (caps : ℕ → ℕ) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    let split := actualRealizedPairSplit two pair
    let M := retainedCanonicalOneLayer split
    let count := M.molecule.data.incidence.lineCount
    let nativeFlow := fun initial => geometricTrajectory (retainedCanonicalDeletion split)
      Identity.equivFin hd positive tau initial tau.1
    let multiplier := retainedNativePenroseWeight hd positive tau split regular
    let previous := actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0
    ∀ᵐ output : Configuration d count ∂volume,
      epsilon ^ (s * (d - 1)) * (∑' k : ℕ, (inverseFactorial k).toReal *
        phaseFiberSumReal nativeFlow (fun initial => multiplier initial *
          ∫ tail : Configuration d k, previous (count + k) (appendConfiguration initial tail)) output) =
        associatedIntegralEpsilonFactor d M.molecule.data epsilon * phaseFiberSumReal nativeFlow
          (fun initial => multiplier initial * actualSignedCorrelation epsilon previous count initial) output := by
  dsimp only
  let split := actualRealizedPairSplit two pair
  let M := retainedCanonicalOneLayer split
  have roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s :=
    (actualRealizedPairRetainedPhysicalIso two pair).rootLabelSet_eq.symm.trans
      split.realization.retainedWithExternalRoots_rootLabelsAreInitialSegment
  filter_upwards [ae_retainedOperator_actualCorrelationSeries hd positive tau split regular caps L
    capPositive f0 finite] with output law
  rw [law.2, ← mul_assoc, prefactors positive M.molecule roots]

/-- The complete error majorant has the same exact associated-integral
epsilon normalization, retaining the absolute previous correlation. -/
theorem ae_actualPaperMajorantCorrelationSeries_rescaled
    {d N ell s : ℕ} (M : Definition57OneLayerMolecule ell)
    (deleted : AllODeletedCMolecule M.molecule.data)
    (bounds : ∀ line, M.molecule.labels line ∈ Finset.Icc 1 N)
    (roots : M.molecule.labels.rootLabelSet M.molecule.data.layers = Finset.Icc 1 s)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (Lambda Gamma : ℕ) (index : Definition57ExactPaperOAtomIndexing M) (caps : ℕ → ℕ) (L : ℕ)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) :
    let count := M.molecule.data.incidence.lineCount
    let nativeFlow := fun initial => geometricTrajectory deleted Identity.equivFin hd positive tau initial tau.1
    let multiplier := canonicalNativePaperWeight M deleted bounds hd positive Lambda Gamma tau index
    let previous := actualTruncatedInitialSector hd positive caps Gamma tau.1 L f0
    ∀ᵐ output : Configuration d count ∂volume,
      epsilon ^ (s * (d - 1)) * (∑' k : ℕ, (inverseFactorial k).toReal *
        phaseFiberSumReal nativeFlow (fun initial => multiplier initial *
          ∫ tail : Configuration d k, |previous (count + k) (appendConfiguration initial tail)|) output) =
        associatedIntegralEpsilonFactor d M.molecule.data epsilon * phaseFiberSumReal nativeFlow
          (fun initial => multiplier initial * |actualSignedCorrelation epsilon previous count initial|) output := by
  dsimp only
  filter_upwards [ae_paperMajorant_actualCorrelationSeries M deleted hd positive tau caps Gamma L
    capPositive f0 finite bounds Lambda index] with output law
  rw [law.2, ← mul_assoc, prefactors positive M.molecule roots]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
