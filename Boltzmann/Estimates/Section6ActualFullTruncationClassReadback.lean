module

public import Boltzmann.Estimates.Section6ActualZeroPriorLayerTruncationClassReadback
public import Boltzmann.Estimates.Section6ActualFullTruncationCorrelationBound

/-!
# The original full truncation correlation reaches all actual whole classes

Consume the published zero-prior and positive-prior source bounds on every
summand of the original Fin L bad-mass estimate. The zero-prior producer
supplies the actual empty gain; every positive summand keeps its original
orbit-averaged, strictly earlier residual. Nonnegative sums may be reordered
without a summability or finiteness assumption. The original factor two,
root epsilon scale, inverse tail factorials and physical width are unchanged.
This is the actual source predecessor of Proposition 6.3, not its numerical
rate or an unconditional construction of the I1 integral-rate contract.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFullTruncationClassReadback
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open MoleculeData Section15 Section4ActualAE
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualMeasurableLayerApproximation
open Section5ActualResidualFamilyIteration (actualLayerResidualFamily)
open Section6ActualTruncationPreviousCorrelationSource
open Section6ActualPositiveLayerTruncationPhysicalCover (actualSourceTopClass)
open Section6ActualPositiveLayerTruncationClassReadback
open Section6ActualZeroPriorLayerTruncationClassReadback
open Section6ActualFullTruncationCorrelationBound
open Section6ActualFirstLayerTruncationClassSum (firstLayerIndex)
open Section6ActualPositiveLayerTruncationSplice (nextIndex)
open scoped NNReal ENNReal BigOperators
noncomputable section

private def currentLayerIndex (parameters : Proposition325Parameters)
    (prior : Fin parameters.L) : PositiveCumulantLayerIndex parameters.L :=
  ⟨prior.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- The SAME corrected-gain full whole-class PLUS, with the original root
scale, at the next layer of an actual prior sector. -/
def actualFullTruncationWholeClassPLUSLayerMass
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (s : ℕ) (prior : Fin parameters.L) : ℝ≥0∞ :=
  ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1))) *
    ∑' target : ActualPositiveTruncationWholeClass
      (parameters.fParameters (currentLayerIndex parameters prior)) s,
      actualPositiveTruncationWholeClassPLUS parameters.epsilon parameters.epsilon_positive
        parameters.tau (actualMeasurableLayerApproximation parameters hd two f0 finite) .near target

/-- No residual is introduced at the actual initial sector. For a positive
prior this is precisely its published top-orbit average, at the strictly
earlier index prior < prior + 1, with the original epsilon factor. -/
def actualFullTruncationPreviousResidualLayerMass
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (s : ℕ) (prior : Fin parameters.L) : ℝ≥0∞ :=
  if prior.1 = 0 then 0 else
    ∑' fiber : actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (currentLayerIndex parameters prior)) s,
      (Nat.card (topLineAutomorphismGroup (Quotient.out fiber.1).1.molecule) : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal (associatedIntegralEpsilonFactor d
          (Quotient.out fiber.1).1.molecule.data parameters.epsilon) *
          ENNReal.ofReal (∫ current : Configuration d
            (Quotient.out fiber.1).1.molecule.data.incidence.lineCount,
            |actualLayerResidualFamily parameters hd two f0 prior.1
              (Quotient.out fiber.1).1.molecule.data.incidence.lineCount current|))

/-- The original signed truncation-error correlation reaches the complete
Fin L sum of the actual whole-class PLUS masses and positive prior residuals.
The epsilon threshold is fixed before parameters, initial data and roots.
No coverage, class injection, invariant integral, target L1 or small-rate
premise is added; all actual source production is reused from its proofs. -/
theorem exists_pos_actualErrorCorrelation_le_fullLayerWholeClassPLUSSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ s : ℕ, (s : ℝ) ≤ |Real.log parameters.epsilon| →
            (∫⁻ head : Configuration d s,
              ENNReal.ofReal |actualSignedCorrelation parameters.epsilon
                (actualErrorInitialSector hd parameters.epsilon_positive parameters.Lambda
                  parameters.Gamma parameters.tau.1 parameters.tau.2 parameters.L f0) s head|) ≤
              2 * ∑ prior : Fin parameters.L,
                (actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior +
                  actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior) := by
  obtain ⟨epsilon0, positive0, positiveSource⟩ :=
    exists_pos_positiveLayer_physicalBadMass_le_wholeClassPLUSSum_fixedScales d L rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL small two f0 finite spatial s logRange
  let rootScale := ENNReal.ofReal (parameters.epsilon ^ (s * (d - 1)))
  let bad (n : ℕ) (prior : Fin parameters.L) : ℝ≥0∞ :=
    ∫⁻ current : Configuration d (s + n) in
      section15PhysicalBadWordSource parameters.epsilon_positive
        (section15PhysicalSectorLabels (s + n)) (parameters.Lambda (prior.1 + 1))
        parameters.Gamma (parameters.tau.1 : ℝ),
      ENNReal.ofReal |actualTruncatedInitialSector hd parameters.epsilon_positive
        parameters.Lambda parameters.Gamma parameters.tau.1 prior.1 f0 (s + n) current|
  have each (prior : Fin parameters.L) :
      rootScale * (∑' n : ℕ, inverseFactorial n * bad n prior) ≤
        actualFullTruncationWholeClassPLUSLayerMass parameters hd two f0 finite s prior +
          actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior := by
    by_cases initial : prior.1 = 0
    · have sameLayer : currentLayerIndex parameters prior = firstLayerIndex parameters :=
        Subtype.ext (by simp only [currentLayerIndex, firstLayerIndex, initial, zero_add])
      have first := actualZeroPrior_weightedPhysicalBadMass_le_wholeClassPLUSSum
        parameters compatible hd two f0 finite s logRange
      dsimp only at first
      dsimp only [actualFullTruncationWholeClassPLUSLayerMass,
        actualFullTruncationPreviousResidualLayerMass]
      rw [ite_eq_left initial, add_zero, sameLayer]
      simpa only [rootScale, bad, initial, zero_add] using first
    · let previous : PositiveCumulantLayerIndex parameters.L :=
        ⟨prior.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have nextBound : previous.1 + 1 ≤ parameters.L := by
        change prior.1 + 1 ≤ parameters.L
        omega
      have sameLayer : nextIndex previous nextBound = currentLayerIndex parameters prior :=
        Subtype.ext rfl
      have actual := positiveSource parameters compatible sameL small two f0 finite spatial
        .near previous nextBound s logRange
      dsimp only at actual
      rw [sameLayer] at actual
      dsimp only [actualFullTruncationWholeClassPLUSLayerMass,
        actualFullTruncationPreviousResidualLayerMass]
      rw [ite_eq_right initial]
      simpa only [rootScale, bad, previous] using actual
  have original := actualErrorCorrelation_lintegral_le_physicalBadMass parameters hd two f0 s
  calc
    _ ≤ 2 * rootScale * (∑' n : ℕ, inverseFactorial n * ∑ prior : Fin parameters.L, bad n prior) :=
      original
    _ = 2 * ∑ prior : Fin parameters.L, rootScale * (∑' n : ℕ, inverseFactorial n * bad n prior) := by
      rw [mul_assoc]
      congr 1
      calc
        _ = rootScale * (∑' n : ℕ, ∑ prior : Fin parameters.L, inverseFactorial n * bad n prior) := by
          simp_rw [Finset.mul_sum]
        _ = rootScale * ∑ prior : Fin parameters.L, ∑' n : ℕ, inverseFactorial n * bad n prior := by
          congr 1
          simpa only [tsum_fintype] using
            (ENNReal.tsum_comm (f := fun (n : ℕ) (prior : Fin parameters.L) =>
              inverseFactorial n * bad n prior))
        _ = _ := Finset.mul_sum _ _ _
    _ ≤ _ := mul_le_mul' le_rfl (Finset.sum_le_sum (fun prior _ => each prior))

end
end Boltzmann.Estimates.Section6ActualFullTruncationClassReadback
