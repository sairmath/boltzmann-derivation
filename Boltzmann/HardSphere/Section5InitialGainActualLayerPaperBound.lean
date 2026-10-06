module

public import Boltzmann.HardSphere.Section5InitialGainFirstSourcePaper
public import Boltzmann.HardSphere.Section5InitialGainFullSourcePaperRecurrence
public import Boltzmann.HardSphere.Section5ActualMeasurableLayerApproximation

/-!
# The corrected PAPER bound for every actual constructed layer

The actual initial law supplies the first estimate. The existing bounded
successor estimate then applies to the unchanged constructed coherent
cumulants, using their measurable factor representatives and proved L1.
The induction only requests the preceding cumulant below its actual cutoff.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainActualLayerPaperBound

open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.Estimates Section5ActualResidualFamilyIteration
open Section5ActualMeasurableLayerApproximation Section5InitialGainFirstSourcePaper
open Section5InitialGainFullSourcePaperSum Section5InitialGainFullSourcePaperRecurrence
open scoped NNReal ENNReal

noncomputable section

/-- Uniformly at fixed dimension, number of layers and spatial density
bound, the original actual coherent cumulant is bounded by the corrected
finite PAPER sum at every positive layer and every root set below A_ell.
No initial or inductive quantitative estimate is assumed. -/
theorem exists_pos_ae_actualLayerCoherent_le_fullSourcePaperSum_fixedScales
    (d L : ℕ) (rho : ℝ≥0∞) (hd : 2 ≤ d) (rhoFinite : rho ≠ ⊤) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤),
          AESpatialDensityBound (fun point => f0 point) rho →
          ∀ (convention : InitialLinkBoundaryConvention)
            (ell : PositiveCumulantLayerIndex parameters.L)
            (Q : Finset ℕ) (positiveQ : ∀ label ∈ Q, 1 ≤ label),
            Q.card ≤ parameters.A ell.1 →
            let actual := actualConstructedLayerState parameters hd two
              (fun point => (f0 point).toReal)
              (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite) ell.1
            let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
            ∀ᵐ root : LabelConfiguration d Q ∂volume,
              |actual.2.coherent.value Q root| ≤
                fullSourcePaperSum parameters ell hd parameters.epsilon_positive parameters.tau fA
                  (fun _ _ _ => convention) Q positiveQ root := by
  obtain ⟨epsilon0, positive0, first⟩ :=
    exists_pos_ae_actualFirstCoherent_le_fullSourcePaperSum_fixedScales d L rho hd rhoFinite
  refine ⟨min epsilon0 1, lt_min positive0 zero_lt_one, ?_⟩
  intro parameters dimension sameL small two f0 finite spatial convention ell Q positiveQ rootCap
  let fA := actualMeasurableLayerApproximation parameters hd two f0 finite
  let state := actualConstructedLayerState parameters hd two
    (fun point => (f0 point).toReal)
    (actualInitialCoherentCumulant hd parameters.epsilon_positive f0 finite)
  have spec := actualMeasurableLayerApproximation_spec parameters hd two f0 finite
  have initialL1 : Integrable (fA 0) := by
    simpa only [Nat.cast_zero, zero_mul] using (spec.2 0 (Nat.zero_le _)).2.1
  have epsilonSmall : parameters.epsilon ≤ 1 := small.trans (min_le_right _ _)
  have allLayers : ∀ n : ℕ, (positiveN : 1 ≤ n) → (bounded : n ≤ parameters.L) →
      ∀ (H : Finset ℕ) (positiveH : ∀ label ∈ H, 1 ≤ label),
        H.card ≤ parameters.A n →
        ∀ᵐ root : LabelConfiguration d H ∂volume,
          |(state n).2.coherent.value H root| ≤
            fullSourcePaperSum parameters ⟨n, Finset.mem_Icc.mpr ⟨positiveN, bounded⟩⟩
              hd parameters.epsilon_positive parameters.tau fA (fun _ _ _ => convention)
              H positiveH root := by
    intro n
    induction n with
    | zero => intro positiveN; omega
    | succ n ih =>
      intro positiveN bounded H positiveH cap
      by_cases zero : n = 0
      · subst n
        have startup := first parameters dimension sameL (small.trans (min_le_left _ _))
          H positiveH cap (two 1 le_rfl bounded) parameters.tau f0 finite spatial
          fA spec.1 convention
        have read := (actualMeasurableLayerApproximation_step_spec parameters hd two f0 finite
          0 bounded).1 H
        simp only [Nat.cast_zero, zero_mul, spec.1] at read
        filter_upwards [read, startup] with root equal estimated
        exact (congrArg abs equal).le.trans estimated
      · have positivePrevious : 1 ≤ n := by omega
        have previousBound : n ≤ parameters.L := by omega
        let layer : PositiveCumulantLayerIndex parameters.L :=
          ⟨n, Finset.mem_Icc.mpr ⟨positivePrevious, previousBound⟩⟩
        have capPositive : ∀ piece : PositiveCumulantLayerIndex layer.1,
            1 ≤ parameters.Lambda piece.1 := by
          intro piece
          have bounds := Finset.mem_Icc.mp piece.2
          exact (by omega : 1 ≤ 2).trans
            (two piece.1 bounds.1 (bounds.2.trans previousBound))
        have factorL1 : ∀ k : ℕ, k + 1 ≤ layer.1 + 1 →
            Integrable (fA ((k : ℝ≥0) * parameters.tau.1)) := by
          intro k bound
          exact (spec.2 k (by dsimp only [layer] at bound; omega)).2.1
        have previousL1 : ∀ K : Finset ℕ, Integrable ((state n).2.coherent.value K) :=
          (spec.2 n previousBound).2.2.1
        have step := ae_abs_actualNextLayerCoherentCumulant_le_fullSourcePaperSum_of_bounded_prior
          layer bounded H positiveH hd parameters.epsilon_positive parameters.tau fA
          (fun _ _ _ => convention) (state n).2 epsilonSmall capPositive
          (two (n + 1) (by omega) bounded) f0 finite initialL1 factorL1 previousL1 cap
          (fun K positiveK boundedK => ih positivePrevious previousBound K positiveK boundedK)
        have read := (actualMeasurableLayerApproximation_step_spec parameters hd two f0 finite
          n bounded).1 H
        filter_upwards [read, step] with root equal estimated
        exact (congrArg abs equal).le.trans estimated
  exact allLayers ell.1 (Finset.mem_Icc.mp ell.2).1 (Finset.mem_Icc.mp ell.2).2 Q positiveQ rootCap

end
end Boltzmann.HardSphere.Section5ActualAE.Topological.Section5InitialGainActualLayerPaperBound
