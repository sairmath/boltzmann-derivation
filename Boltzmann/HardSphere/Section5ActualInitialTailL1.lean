module

public import Boltzmann.HardSphere.Section4ActualGrandCanonical
public import Boltzmann.HardSphere.Section5ActualTruncatedMarginal

/-!
# Previous actual layer supplies the original input factorial tails

Use the genuine ordered Chapter 4 iteration on the original initial law.
The one-based measurable chart preserves volume. Thus its input L1 and
all shifted factorial norm series follow from the already proved actual
grand-canonical estimate, without an assumed output convergence boundary.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical Section4ActualAE
open scoped NNReal ENNReal
noncomputable section

variable {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon)
  (caps : ℕ → ℕ) (Gamma : ℕ) (tau : ℝ≥0) (L : ℕ)
  (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
  (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)

/-- The unchanged previous actual truncated density in original one-based
full-configuration coordinates. -/
def actualPreviousLayerDensity (N : ℕ) (point : Definition51FullConfiguration d N) : ℝ :=
  actualTruncatedInitialSector hd positive caps Gamma tau L f0 N
    (definition51FullConfigurationEquiv d N point)

include capPositive in
/-- Original previous-layer input L1 comes directly from actual transport
of the original initial density. -/
theorem integrable_actualPreviousLayerDensity (N : ℕ) :
    Integrable (actualPreviousLayerDensity hd positive caps Gamma tau L f0 N) volume :=
  (measurePreserving_definition51FullConfigurationEquiv d N).integrable_comp_of_integrable
    (integrable_integral_actualTruncatedIteration hd positive caps Gamma tau L capPositive _
      (section4_integrable_initialSectorDensity_toReal positive f0)).1

include capPositive finite in
/-- Every original factorial input norm series is genuinely summable. -/
theorem summable_actualPreviousLayerDensity_factorialL1 (s : ℕ) :
    Summable (fun k : ℕ => definition48InverseFactorialReal k *
      ∫ initial : Definition51FullConfiguration d (s + k),
        |actualPreviousLayerDensity hd positive caps Gamma tau L f0 (s + k) initial|) := by
  have nativeL1 (N : ℕ) : Integrable (actualTruncatedInitialSector hd positive caps Gamma tau L f0 N) volume :=
    (integrable_integral_actualTruncatedIteration hd positive caps Gamma tau L capPositive _
      (section4_integrable_initialSectorDensity_toReal positive f0)).1
  have total := ENNReal.summable_toReal
    (actualTruncatedGrandCanonicalL1_ne_top hd positive caps Gamma tau L capPositive f0 finite s)
  refine total.congr (fun k => ?_)
  rw [ENNReal.toReal_mul, ← integral_norm_eq_lintegral_enorm (nativeL1 (s + k)).aestronglyMeasurable]
  simp only [Real.norm_eq_abs]
  apply congrArg (fun x => definition48InverseFactorialReal k * x)
  exact ((measurePreserving_definition51FullConfigurationEquiv d (s + k)).integral_comp
    (definition51FullConfigurationMeasurableEquiv d (s + k)).measurableEmbedding
    (fun initial => |actualTruncatedInitialSector hd positive caps Gamma tau L f0 (s + k) initial|)).symm

include capPositive finite in
/-- The required complementary tail starts after any fixed retained
particle count, using Chapter 4 at that original larger root number. -/
theorem summable_actualPreviousLayerDensity_shiftedFactorialL1 (s q : ℕ) :
    Summable (fun k : ℕ => definition48InverseFactorialReal k *
      ∫ initial : Definition51FullConfiguration d (s + (k + q)),
        |actualPreviousLayerDensity hd positive caps Gamma tau L f0 _ initial|) := by
  refine (summable_actualPreviousLayerDensity_factorialL1 hd positive caps Gamma tau L capPositive f0 finite (s + q)).congr
    (fun k => ?_)
  rw [show s + q + k = s + (k + q) by omega]

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
