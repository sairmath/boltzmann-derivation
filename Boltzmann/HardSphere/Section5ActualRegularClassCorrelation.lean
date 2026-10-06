module

public import Boltzmann.HardSphere.Section5CoherentCorrelationSeries
public import Boltzmann.HardSphere.Section5CoherentNormalizedSector
public import Boltzmann.HardSphere.Section5NormalizedEmptyAnchorClasses
public import Boltzmann.HardSphere.Section5ActualGrandCanonicalSeries

/-!
# Original normalized regular class series is its complete correlation orbit

The initial finite zero prefix is removed using the original genuine class
series convergence. Its remaining terms are the complete coherent permutation
sum. Each original factorial row is the original correlation integral, so the
whole nonconstant orbit remains with its printed inverse nonroot factorial.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open Definition317ActualGeometricDynamics
open scoped NNReal BigOperators
noncomputable section

/-- Assemble a finite family of convergent original shifted rows, keeping
the zero initial prefix and both scalar factors explicit. -/
theorem original_shifted_finite_series {I : Type*} [Fintype I]
    (q : ℕ) (terms : ℕ → ℝ) (rows : I → ℕ → ℝ) (values : I → ℝ) (a b : ℝ)
    (converges : Summable terms) (zeroBefore : ∀ n, n < q → terms n = 0)
    (shifted : ∀ k, terms (q + k) = b * ∑ i, rows i k)
    (each : ∀ i, Summable (rows i) ∧ a * (∑' k, rows i k) = values i) :
    a * (∑' n, terms n) = b * ∑ i, values i := by
  have initialSumZero : ∑ n ∈ Finset.range q, terms n = 0 :=
    Finset.sum_eq_zero (fun n member => zeroBefore n (Finset.mem_range.mp member))
  have tail : (∑' n, terms n) = ∑' k, terms (q + k) := by
    simpa only [initialSumZero, zero_add, Nat.add_comm] using (converges.sum_add_tsum_nat_add q).symm
  rw [tail]
  simp_rw [shifted]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun i _ => (each i).1)]
  calc
    a * (b * ∑ i, ∑' k, rows i k) = b * ∑ i, a * (∑' k, rows i k) := by
      rw [← Finset.mul_sum]
      ring
    _ = _ := congrArg (fun value => b * value) (Finset.sum_congr rfl (fun i _ => (each i).2))

private abbrev RegularAnchor {ell s : ℕ} {parameters : Definition57Parameters}
    (cls : Definition511F parameters ell s) := Definition537PhysicalRegularTailPlacementAnchor cls
      (definition537PhysicalRegularNormalizedAdmissibleTailSubset (definition537Definition511FParticleCount cls - s) cls le_rfl)

private def regularPermutationCorrelation
    {d ell s : ℕ} {parameters : Definition57Parameters} (cls : Definition511F parameters ell s)
    (anchor : RegularAnchor cls) (full : anchor.representative.1.data.IsFull)
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
    (permutation : NonrootLinePermutation anchor.representative.1) (head : Configuration d s) : ℝ :=
  let q := definition537Definition511FParticleCount cls - s
  let base := regularAnchorFullSectorClass cls le_rfl anchor full permutation q le_rfl
  let pair := fullRegularRetainedPair (s_le_N := Nat.le_add_right s q) two base
  let split := actualRealizedPairSplit two pair
  let M := retainedCanonicalOneLayer split
  let roots := (actualRealizedPairRetainedPhysicalIso two pair).rootLabelSet_eq.symm.trans
    split.realization.retainedWithExternalRoots_rootLabelsAreInitialSegment
  associatedIntegralEpsilonFactor d M.molecule.data epsilon *
    ∫ nonroot : MoleculeNonrootConfiguration d M.molecule.data,
      phaseFiberSumReal (fun initial => geometricTrajectory (retainedCanonicalDeletion split) Identity.equivFin hd positive tau initial tau.1)
        (fun initial => retainedNativePenroseWeight hd positive tau split (fullRegularRetainedPair_regular two base) initial *
          actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps parameters.Gamma tau.1 L f0)
            M.molecule.data.incidence.lineCount initial)
        (assembleMoleculeConfiguration Identity.equivFin
          (remark513PaperConfigurationToMoleculeRoot M.molecule s roots
            ((paperConfigurationMeasurableEquiv d s).symm head), nonroot))

/-- The complete original regular correlation orbit on a Definition 5.11
class. Its existing absent-anchor and nonfull branches contribute zero. -/
def actualRegularCorrelationClassTerm
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
    (cls : Definition511F parameters ell s) (head : Configuration d s) : ℝ :=
  if present : Nonempty (RegularAnchor cls) then
    let anchor := Classical.choice present
    if full : anchor.representative.1.data.IsFull then
      definition48InverseFactorialReal (definition537Definition511FParticleCount cls - s) *
        ∑ permutation : NonrootLinePermutation anchor.representative.1,
          regularPermutationCorrelation cls anchor full two hd positive tau caps L f0 permutation head
    else 0
  else 0

/-- The original complete normalized class particle series equals its
whole original correlation orbit, with no orbit constancy or convergence
oracle and with the exact root epsilon scaling. -/
theorem ae_actualRegularClassSeries_eq_correlation
    {d ell s : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) (cls : Definition511F parameters ell s) :
    ∀ᵐ head : Configuration d s ∂volume,
      epsilon ^ (s * (d - 1)) * (∑' n, normalizedFullRegularSectorTerm (fits := Nat.le_add_right s n)
        two hd positive tau cls (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)) head) =
      actualRegularCorrelationClassTerm two hd positive tau caps L f0 cls head := by
  by_cases present : Nonempty (RegularAnchor cls)
  · let anchor := Classical.choice present
    let q := definition537Definition511FParticleCount cls - s
    by_cases full : anchor.representative.1.data.IsFull
    · have laws := ae_all_iff.mpr (fun permutation => ae_coherentFullRegularSeries_eq_correlation cls le_rfl anchor full permutation
        two hd positive tau caps L capPositive f0 finite)
      filter_upwards [(actualPreviousRegularSeries_boundary two hd positive tau caps L capPositive f0 finite cls).ae_summable, laws]
        with head converges each
      let rows (permutation : NonrootLinePermutation anchor.representative.1) (k : ℕ) :=
        (inverseFactorial k).toReal * ∫ tail : Configuration d (q + k),
          fullRegularRetainedComplementTerm (s_le_N := Nat.le_add_right s (q + k)) two hd positive tau
            (regularAnchorFullSectorClass cls le_rfl anchor full permutation (q + k) (Nat.le_add_right q k))
            (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + (q + k))) (actualTailAppend head tail)
      rw [actualRegularCorrelationClassTerm, dite_eq_left present, dite_eq_left full]
      apply original_shifted_finite_series q _ rows _ _ _ converges
      · intro n small
        exact dite_eq_right (by omega : ¬ definition537Definition511FParticleCount cls - s ≤ n)
      · intro k
        have law := normalizedFullRegularSectorTerm_coherent cls le_rfl anchor two hd positive tau k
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
      rw [actualRegularCorrelationClassTerm, dite_eq_left present, dite_eq_right full]
      have zeroTerm (n : ℕ) : normalizedFullRegularSectorTerm (fits := Nat.le_add_right s n) two hd positive tau cls
          (actualPreviousLayerDensity hd positive caps parameters.Gamma tau.1 L f0 (s + n)) head = 0 := by
        by_cases size : q ≤ n
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le size
          exact (normalizedFullRegularSectorTerm_coherent cls le_rfl anchor two hd positive tau k _ head).trans (dite_eq_right full)
        · exact dite_eq_right size
      simp_rw [zeroTerm]
      simp only [tsum_zero, mul_zero]
  · filter_upwards [] with head
    rw [actualRegularCorrelationClassTerm, dite_eq_right present]
    simp_rw [normalizedFullRegularSectorTerm_zero_of_no_anchor cls present two hd positive tau]
    simp only [tsum_zero, mul_zero]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
