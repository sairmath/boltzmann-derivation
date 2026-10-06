module

public import Boltzmann.HardSphere.Section5InitialGainActualLayerPaperBound
public import Boltzmann.HardSphere.Section5InitialGainFullSourceWholeSum

/-!
# The actual layer cumulant in the finite gain-class whole-Q bound

The genuine startup and bounded PAPER induction are followed by the
coefficient-one finite-image whole estimate. The one-particle input is the
measurable representative of the same actual constructed state. All L1
and cap premises are supplied by its existing specification.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainActualLayerWholeBound
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Boltzmann.Estimates
open Section5ActualResidualFamilyIteration Section5ActualMeasurableLayerApproximation
open Section5InitialGainActualLayerPaperBound Section5InitialGainFullSourceTarget
open Section5InitialGainFullSourceWholeSum
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- Every actual positive-layer coherent cumulant below its original cap
is bounded by the whole Q of the genuine finite gain-class image. The
epsilon threshold is uniform at fixed d, L and rho; no startup, inductive
estimate, or output L1 is an additional assumption. -/
theorem exists_pos_ae_actualLayerCoherent_le_imageWholeSum_fixedScales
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
            ∀ᵐ root : LabelConfiguration d Q ∂volume,
              ENNReal.ofReal |actual.2.coherent.value Q root| ≤
                ∑ target : ↥(fullSourceTargetImage (ell := ell) rootCap),
                  fullSourceImageWholeGeometricMajorant rootCap hd parameters.epsilon_positive
                    parameters.tau fA (fun _ _ _ => convention) target root := by
  obtain ⟨epsilon0, positive0, paper⟩ :=
    exists_pos_ae_actualLayerCoherent_le_fullSourcePaperSum_fixedScales d L rho hd rhoFinite
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters dimension sameL small two f0 finite spatial convention ell Q positiveQ rootCap
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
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
  have paperBound := paper parameters dimension sameL small two f0 finite spatial
    convention ell Q positiveQ rootCap
  have wholeBound := ae_fullSourcePaperSum_le_imageWholeSum (parameters := parameters)
    (ell := ell) (H := Q) rootCap hd parameters.epsilon_positive parameters.tau fA
    (fun _ _ _ => convention) positiveQ parameters.epsilon_lt_one.le capPositive
    f0 finite initialL1 factorL1
  filter_upwards [paperBound, wholeBound] with root bounded compared
  exact (ENNReal.ofReal_le_ofReal bounded).trans compared

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainActualLayerWholeBound
