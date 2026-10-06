module

public import Boltzmann.HardSphere.Section5InitialGainActualLayerPaperBound
public import Boltzmann.HardSphere.Section5InitialGainErrorWholeSum
public import Boltzmann.HardSphere.Section5ActualConstructedErrorFamily
public import Boltzmann.HardSphere.Section5ActualFirstErrorWholeBound

/-!
# The actual constructed first error reaches the original whole bounds

For later layers, the already proved uniform PAPER estimate supplies the
actual bounded prior. The same constructed state specification supplies its
factor and cumulant L1, residual L1 and actual correlation expansion. The
coefficient-one corrected error source sum then reaches its true finite
gain-preserving whole image. No induction or expansion premise remains.

At the first layer the genuine initial-correlation bound already gives the
original empty-forest error target. It applies directly to the same actual
constructed error family and does not require a new gain-class embedding.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainActualErrorWholeBound
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.Estimates Section5ActualResidualFamilyIteration
open Section5ActualMeasurableLayerApproximation Section5ActualConstructedErrorFamily
open Section5InitialGainActualLayerPaperBound Section5InitialGainErrorWholeSum
open Section5InitialGainErrorSourceTarget Section5InitialGainErrorPaperBound
open Section5InitialGainFullSourcePaperSum Section5ActualFirstErrorWholeBound
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- At fixed dimension, layer count and spatial density bound, every
later actual first error is bounded by the true finite decorated whole
image. All prior bounds and analytic/expansion data are produced from the
same actual initial law and constructed family. -/
theorem exists_pos_ae_actualConstructedFirstErrorFamily_later_le_imageWholeSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        (compatible : parameters.DimensionCompatible d) → parameters.L = L →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ (convention : InitialLinkBoundaryConvention)
            (ell : PositiveCumulantLayerIndex parameters.L) (later : 2 ≤ ell.1)
            (s : ℕ) (rootCap : s ≤ parameters.A ell.1),
            let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
            ∀ᵐ head : Configuration d s ∂volume,
              ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head| ≤
                ∑ target : ↥(identitySourceTargetImage later hd compatible rootCap),
                  errorSourceImageWholeGeometricMajorant later hd compatible rootCap
                    parameters.epsilon_positive parameters.tau fA (fun _ _ _ => convention) target head := by
  obtain ⟨epsilon0, positive0, paperBound⟩ :=
    exists_pos_ae_actualLayerCoherent_le_fullSourcePaperSum_fixedScales d L rho hd rhoFinite
  refine ⟨min epsilon0 1, lt_min positive0 zero_lt_one, ?_⟩
  intro parameters compatible sameL small two f0 finite spatial convention ell later s rootCap
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let prior := actualConstructedLayerState parameters hd two
    (fun point => (f0 point).toReal)
    (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) (ell.1 - 1)
  have bounds := Finset.mem_Icc.mp ell.2
  have spec := actualMeasurableLayerApproximation_spec parameters hd two f0 finite
  have previous := spec.2 (ell.1 - 1) (by omega)
  have initialL1 : Integrable (fA 0) := by
    simpa only [Nat.cast_zero, zero_mul] using (spec.2 0 (Nat.zero_le _)).2.1
  have prefixFactorL1 : ∀ n : ℕ, n + 1 ≤ ell.1 - 1 →
      Integrable (fA ((n : ℝ≥0) * parameters.tau.1)) := by
    intro n before
    exact (spec.2 n (by omega)).2.1
  have prefixCap : ∀ piece : PositiveCumulantLayerIndex (ell.1 - 1),
      1 ≤ parameters.Lambda piece.1 := by
    intro piece
    have member := Finset.mem_Icc.mp piece.2
    exact (by omega : 1 ≤ 2).trans (two piece.1 member.1 (by omega))
  have actualPrior : ∀ H (positiveH : ∀ label ∈ H, 1 ≤ label),
      H.card ≤ parameters.A (ell.1 - 1) →
      ∀ᵐ root : LabelConfiguration d H ∂volume,
        |prior.2.coherent.value H root| ≤
          fullSourcePaperSum parameters (prefixLayer later) hd parameters.epsilon_positive
            parameters.tau fA (fun _ _ _ => convention) H positiveH root := by
    intro H positiveH cap
    exact paperBound parameters compatible sameL (small.trans (min_le_left _ _))
      two f0 finite spatial convention (prefixLayer later) H positiveH cap
  have estimated := ae_actualNextErrorOne_le_imageWholeSum later hd compatible rootCap
    parameters.epsilon_positive parameters.tau fA (fun _ _ _ => convention)
    (two ell.1 bounds.1 bounds.2) (small.trans (min_le_right _ _)) prefixCap
    f0 finite initialL1 prefixFactorL1 previous.2.1 prior.2 previous.2.2.1
    (actualLayerResidualFamily parameters hd two f0 (ell.1 - 1)) previous.2.2.2.1
    previous.2.2.2.2 actualPrior
  simpa only [fA, actualConstructedFirstErrorFamily, dite_eq_left bounds,
    Proposition325Parameters.definition57ParametersAt] using estimated

/-- The first layer of the same actual first-error family consumes the
proved genuine initial-correlation estimate. Its original empty-forest
whole target is retained, with no prior PAPER or initial-cumulant premise. -/
theorem ae_actualConstructedFirstErrorFamily_first_le_originalErrorTargetSum
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (ell : PositiveCumulantLayerIndex parameters.L) (first : ell.1 = 1)
    (s : ℕ) (rootCap : s ≤ parameters.A ell.1) :
    let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
    ∀ᵐ head : Configuration d s ∂volume,
      ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 ell.1 s head| ≤
        ∑ target : ExactDefinition320FErrorRootFiber (parameters.fParameters ell) (Finset.Icc 1 s),
          firstErrorTargetWholeMajorant first hd parameters.epsilon_positive parameters.tau fA rootCap target head := by
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  have bounds := Finset.mem_Icc.mp ell.2
  have initialFA := (actualMeasurableLayerApproximation_spec parameters hd two f0 finite).1
  have estimated := ae_actualNextErrorOne_first_le_originalErrorTargetSum
    (parameters := parameters) (ell := ell) (s := s) first hd parameters.epsilon_positive
    parameters.tau f0 finite fA rootCap (two ell.1 bounds.1 bounds.2) initialFA
    (actualLayerResidualFamily parameters hd two f0 (ell.1 - 1))
  simpa only [fA, actualConstructedFirstErrorFamily, dite_eq_left bounds,
    Proposition325Parameters.definition57ParametersAt] using estimated

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainActualErrorWholeBound
