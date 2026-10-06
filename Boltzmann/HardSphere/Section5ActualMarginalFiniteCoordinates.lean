module

public import Boltzmann.HardSphere.Section5ActualCorrelationSymmetry

/-!
# Original actual marginals under equivalent finite particle coordinates

An equivalence of finite particle labels proves equality of their counts.
After this equality is eliminated, the already proved actual marginal and
correlation symmetry applies. No density representative is substituted.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open scoped NNReal
noncomputable section

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (caps : ℕ → ℕ) (Gamma : ℕ) (tau : ℝ≥0) (L : ℕ) (f0 : OneParticleProbabilityDensity d)

/-- Every original standard previous marginal is AE invariant under any
equivalence of its retained finite labels, with its tail number unchanged. -/
theorem ae_actualPreviousMarginal_finiteEquiv {first second : ℕ}
    (index : Fin first ≃ Fin second) (k : ℕ) :
    (fun head : Configuration d second => ∫ tail : Configuration d k,
      actualTruncatedInitialSector hd positive caps Gamma tau L f0 (first + k)
        (appendConfiguration (fun particle => head (index particle)) tail)) =ᵐ[volume]
    (fun head : Configuration d second => ∫ tail : Configuration d k,
      actualTruncatedInitialSector hd positive caps Gamma tau L f0 (second + k)
        (appendConfiguration head tail)) := by
  have count : first = second := by simpa only [Fintype.card_fin] using Fintype.card_congr index
  subst second
  exact ae_actualPreviousMarginal_symmetric hd positive caps Gamma tau L f0 first k index

/-- The unchanged original actual correlation has the same finite-label
invariance, including the original particle-dependent epsilon power. -/
theorem ae_actualSignedCorrelation_finiteEquiv {first second : ℕ}
    (index : Fin first ≃ Fin second) :
    (fun head : Configuration d second =>
      actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps Gamma tau L f0) first
        (fun particle => head (index particle))) =ᵐ[volume]
    actualSignedCorrelation epsilon (actualTruncatedInitialSector hd positive caps Gamma tau L f0) second := by
  have count : first = second := by simpa only [Fintype.card_fin] using Fintype.card_congr index
  subst second
  exact ae_actualSignedCorrelation_symmetric hd positive caps Gamma tau L f0 first index

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
