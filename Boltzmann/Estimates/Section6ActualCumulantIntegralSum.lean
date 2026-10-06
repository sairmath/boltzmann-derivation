module

public import Boltzmann.HardSphere.Section5InitialGainActualLayerPaperBound
public import Boltzmann.HardSphere.Section5InitialGainFullSourceWholeSum

/-!
# The actual cumulant integral bounded by its finite whole-Q image

The genuine PAPER source values are nonnegative and integrable. Split their
finite sum before using each source's AE bound by its same decorated whole
Q, and then reindex only the resulting integral values. This needs neither
measurability of the geometric root functions nor an assumed molecular rate.
The actual coherent cumulant, measurable factor, gain, cutoffs and uniform
epsilon threshold are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualCumulantIntegralSum

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualResidualFamilyIteration Section5ActualMeasurableLayerApproximation
open Section5InitialGainActualLayerPaperBound Section5InitialGainRecursiveSource
open Section5InitialGainFullSourcePaperSum Section5InitialGainFullSourceTarget
open Section5InitialGainFullSourceWholeSum Section5InitialGainFullSourceGeometricHistoryIntegral
open Section5FullSourcePaperHistory (normalizedSections)
open scoped NNReal ENNReal BigOperators

noncomputable section

private instance sourceFinite (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (Q : Finset ℕ) :
    Finite (FullSource parameters ell Q) := by
  letI := sourceChoice_finite (normalizedSections parameters) ell.1 Q
  infer_instance

private instance sourceFintype (parameters : Proposition325Parameters)
    (ell : PositiveCumulantLayerIndex parameters.L) (Q : Finset ℕ) :
    Fintype (FullSource parameters ell Q) := Fintype.ofFinite _

private theorem paperIntegral_le_imageWholeIntegralSum
    {parameters : Proposition325Parameters}
    {ell : PositiveCumulantLayerIndex parameters.L} {Q : Finset ℕ}
    (positiveQ : ∀ label ∈ Q, 1 ≤ label) (rootCap : Q.card ≤ parameters.A ell.1)
    {d : ℕ} (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (convention : InitialLinkBoundaryConvention) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    (∫⁻ root : LabelConfiguration d Q,
      ENNReal.ofReal (fullSourcePaperSum parameters ell hd parameters.epsilon_positive parameters.tau
        fA (fun _ _ _ => convention) Q positiveQ root)) ≤
      ∑ target : ↥(fullSourceTargetImage (ell := ell) rootCap),
        ∫⁻ root : LabelConfiguration d Q,
          fullSourceImageWholeGeometricMajorant rootCap hd parameters.epsilon_positive
            parameters.tau fA (fun _ _ _ => convention) target root := by
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let boundary := fun (H0 : Finset ℕ) (leaf : Equation571InitialGainForest H0)
    (_edge : leaf.Edge) => convention
  let paperValue := fun source : FullSource parameters ell Q =>
    fullSourcePaperValue source positiveQ hd parameters.epsilon_positive parameters.tau fA
      (boundary _ (forest (normalizedSections parameters) source.1))
  let wholeValue := fun source : FullSource parameters ell Q =>
    fullSourceWholeGeometricMajorant source.1 source.2 hd parameters.epsilon_positive parameters.tau fA
      (boundary _ (forest (normalizedSections parameters) source.1))
  have spec := actualMeasurableLayerApproximation_spec parameters hd two f0 finite
  have initialL1 : Integrable (fA 0) := by
    simpa only [Nat.cast_zero, zero_mul] using (spec.2 0 (Nat.zero_le _)).2.1
  have factorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 →
      Integrable (fA ((n : ℝ≥0) * parameters.tau.1)) := by
    intro n bounded
    exact (spec.2 n ((Nat.le_succ n).trans
      (bounded.trans (Finset.mem_Icc.mp ell.2).2))).2.1
  have capPositive : ∀ piece : PositiveCumulantLayerIndex ell.1,
      1 ≤ parameters.Lambda piece.1 := by
    intro piece
    have bounds := Finset.mem_Icc.mp piece.2
    exact (by omega : 1 ≤ 2).trans
      (two piece.1 bounds.1 (bounds.2.trans (Finset.mem_Icc.mp ell.2).2))
  have paperL1 (source : FullSource parameters ell Q) : Integrable (paperValue source) :=
    integrable_fullSourcePaperValue source positiveQ hd parameters.epsilon_positive parameters.tau fA
      (boundary _ (forest (normalizedSections parameters) source.1))
      parameters.epsilon_lt_one.le capPositive f0 finite initialL1 factorL1
  have paperNonnegative (source : FullSource parameters ell Q) (root : LabelConfiguration d Q) :
      0 ≤ paperValue source root :=
    fullSourcePaperValue_nonnegative source positiveQ hd parameters.epsilon_positive parameters.tau fA
      (boundary _ (forest (normalizedSections parameters) source.1)) root
  have each (source : FullSource parameters ell Q) :
      ∀ᵐ root : LabelConfiguration d Q ∂volume,
        ENNReal.ofReal (paperValue source root) ≤ wholeValue source root :=
    (ae_fullSourcePaperHistory_whole_majorant source.1 source.2 positiveQ hd parameters.epsilon_positive
      parameters.tau fA (boundary _ (forest (normalizedSections parameters) source.1))
      parameters.epsilon_lt_one.le capPositive f0 finite initialL1 factorL1).mono
        (fun _ law => law.2)
  change (∫⁻ root : LabelConfiguration d Q,
    ENNReal.ofReal (∑ source : FullSource parameters ell Q, paperValue source root)) ≤ _
  calc
    _ = ∫⁻ root : LabelConfiguration d Q,
        ∑ source : FullSource parameters ell Q, ENNReal.ofReal (paperValue source root) := by
      apply lintegral_congr
      intro root
      exact ENNReal.ofReal_sum_of_nonneg (fun source _ => paperNonnegative source root)
    _ = ∑ source : FullSource parameters ell Q,
        ∫⁻ root : LabelConfiguration d Q, ENNReal.ofReal (paperValue source root) :=
      lintegral_finsetSum' Finset.univ (fun source _ =>
        (paperL1 source).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    _ ≤ ∑ source : FullSource parameters ell Q,
        ∫⁻ root : LabelConfiguration d Q, wholeValue source root :=
      Finset.sum_le_sum (fun source _ => lintegral_mono_ae (each source))
    _ = _ := fullSourceWholeIntegral_sum_eq_image_sum (ell := ell) rootCap hd parameters.epsilon_positive
      parameters.tau fA boundary

/-- The same actual positive-layer coherent cumulant has an extended L1
bound by the integrals of the genuine finite gain-class image, with
coefficient one. Every PAPER L1 input comes from the actual state spec. -/
theorem exists_pos_actualLayerCoherent_lintegral_le_imageWholeIntegralSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ (convention : InitialLinkBoundaryConvention)
            (ell : PositiveCumulantLayerIndex parameters.L)
            (Q : Finset ℕ) (_positiveQ : ∀ label ∈ Q, 1 ≤ label)
            (rootCap : Q.card ≤ parameters.A ell.1),
            let actual := actualConstructedLayerState parameters hd two
              (fun point => (f0 point).toReal)
              (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) ell.1
            let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
            (∫⁻ root : LabelConfiguration d Q, ENNReal.ofReal |actual.2.coherent.value Q root|) ≤
              ∑ target : ↥(fullSourceTargetImage (ell := ell) rootCap),
                ∫⁻ root : LabelConfiguration d Q,
                  fullSourceImageWholeGeometricMajorant rootCap hd parameters.epsilon_positive
                    parameters.tau fA (fun _ _ _ => convention) target root := by
  obtain ⟨epsilon0, positive0, paper⟩ :=
    exists_pos_ae_actualLayerCoherent_le_fullSourcePaperSum_fixedScales d L rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters dimension sameL small two f0 finite spatial convention ell Q positiveQ rootCap
  have paperBound := paper parameters dimension sameL small two f0 finite spatial
    convention ell Q positiveQ rootCap
  exact (lintegral_mono_ae (paperBound.mono (fun _ bound => ENNReal.ofReal_le_ofReal bound))).trans
    (paperIntegral_le_imageWholeIntegralSum (ell := ell) positiveQ rootCap hd two f0 finite convention)

end
end Boltzmann.Estimates.Section6ActualCumulantIntegralSum
