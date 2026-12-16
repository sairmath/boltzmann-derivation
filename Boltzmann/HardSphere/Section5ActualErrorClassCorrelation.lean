module

public import Boltzmann.HardSphere.Section5ActualRegularClassCorrelation

/-!
# Original normalized full error class series is its complete correlation orbit

Retain every original error permutation and its complete chronological
operator of the absolute previous correlation. Genuine original class-series
convergence and the proved coherent rows supply the particle-number sum;
absent and nonfull anchor branches remain the original zero contributions.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section

private abbrev ErrorAnchor {ell s : ℕ} {parameters : Definition57Parameters}
    (cls : Definition511FError parameters ell s) := Definition537PhysicalErrorTailPlacementAnchor cls
      (definition537PhysicalActualErrorNormalizedAdmissibleTailSubset (definition537Definition511FErrorParticleCount cls - s) cls le_rfl)

private def errorPermutationCorrelation
    {d ell s : ℕ} {parameters : Definition57Parameters} (cls : Definition511FError parameters ell s)
    (anchor : ErrorAnchor cls) (full : anchor.representative.1.data.IsFull)
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
    (permutation : NonrootLinePermutation anchor.representative.1) (head : Configuration d s) : ℝ :=
  let q := definition537Definition511FErrorParticleCount cls - s
  let base := errorAnchorFullSectorClass cls le_rfl anchor full permutation q le_rfl
  let M := fullErrorRetainedOneLayer base
  let roots := (fullErrorRetainedRepresentative_conditions base).1.1.1.2.2.1
  associatedIntegralEpsilonFactor d M.molecule.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
      phaseFiberSumReal (fun initial => geometricTrajectory (fullErrorRetainedDeletion base) Identity.equivFin hd positive tau initial tau.1)
        (fun initial => canonicalNativePaperWeight M (fullErrorRetainedDeletion base) (fullErrorRetained_labelBounds base)
          hd positive parameters.Lambda parameters.Gamma tau (fullErrorRetainedIndex base) initial *
          |actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
            M.molecule.data.incidence.lineCount initial|)
        (assembleMoleculeConfiguration Identity.equivFin
          (remark513PaperConfigurationToMoleculeRoot M.molecule s roots
            ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))

/-- The entire original error correlation orbit, with its inverse nonroot
factorial and the existing absent-anchor and nonfull zero branches. -/
def actualErrorCorrelationClassTerm
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
    (cls : Definition511FError parameters ell s) (head : Configuration d s) : ℝ :=
  if present : Nonempty (ErrorAnchor cls) then
    let anchor := Classical.choice present
    if full : anchor.representative.1.data.IsFull then
      definition48InverseFactorialReal (definition537Definition511FErrorParticleCount cls - s) *
        ∑ permutation : NonrootLinePermutation anchor.representative.1,
          errorPermutationCorrelation cls anchor full hd positive tau caps L f0 permutation head
    else 0
  else 0

/-- The full original normalized error-class series gives its entire
absolute correlation orbit under exactly the original root epsilon scale. -/
theorem ae_actualErrorClassSeries_eq_correlation
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) (cls : Definition511FError parameters ell s) :
    ∀ᵐ head : Configuration d s ∂volume,
      epsilon ^ (s * (d - 1)) * (∑' n, normalizedFullErrorSectorTerm hd positive tau cls
        (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)) head) =
      actualErrorCorrelationClassTerm hd positive tau caps L f0 cls head := by
  by_cases present : Nonempty (ErrorAnchor cls)
  · let anchor := Classical.choice present
    let q := definition537Definition511FErrorParticleCount cls - s
    by_cases full : anchor.representative.1.data.IsFull
    · have laws := ae_all_iff.mpr (fun permutation => ae_coherentFullErrorSeries_eq_correlation cls le_rfl anchor full permutation
        hd positive (show 1 ≤ parameters.Lambda by omega) tau caps L capPositive f0 finite)
      filter_upwards [(actualPreviousErrorSeries_boundary two hd positive tau caps L capPositive f0 finite cls).ae_summable, laws]
        with head converges each
      let rows (permutation : NonrootLinePermutation anchor.representative.1) (k : ℕ) :=
        (inverseFactorial k).toReal * ∫ tail : Configuration d (q + k),
          fullErrorRetainedComplementMajorant
            (errorAnchorFullSectorClass cls le_rfl anchor full permutation (q + k) (Nat.le_add_right q k)) hd positive tau
            (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + (q + k))) (actualTailAppend head tail)
      rw [actualErrorCorrelationClassTerm, dite_eq_left present, dite_eq_left full]
      apply original_shifted_finite_series q _ rows _ _ _ converges
      · intro n small
        exact dite_eq_right (by omega : ¬ definition537Definition511FErrorParticleCount cls - s ≤ n)
      · intro k
        have law := normalizedFullErrorSectorTerm_coherent cls le_rfl anchor hd positive tau k
          (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + (q + k))) head
        dsimp only at law
        rw [dite_eq_left full] at law
        rw [law]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro permutation _
        dsimp only [rows, q, definition48InverseFactorialReal]
        ring
      · exact each
    · filter_upwards [] with head
      rw [actualErrorCorrelationClassTerm, dite_eq_left present, dite_eq_right full]
      have zeroTerm (n : ℕ) : normalizedFullErrorSectorTerm hd positive tau cls
          (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)) head = 0 := by
        by_cases size : q ≤ n
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le size
          exact (normalizedFullErrorSectorTerm_coherent cls le_rfl anchor hd positive tau k _ head).trans (dite_eq_right full)
        · exact dite_eq_right size
      simp_rw [zeroTerm]
      simp only [tsum_zero, mul_zero]
  · filter_upwards [] with head
    rw [actualErrorCorrelationClassTerm, dite_eq_right present]
    simp_rw [normalizedFullErrorSectorTerm_zero_of_no_anchor cls present hd positive tau]
    simp only [tsum_zero, mul_zero]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
