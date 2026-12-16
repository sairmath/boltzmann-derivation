module

public import Boltzmann.HardSphere.Section5ActualConstructedErrorFamily

/-!
# The actual first error vanishes in the zero-particle sector

Every exact error representative has a saturated component, and every
component contains a root. Thus its zero-root class is empty. The existing
actual correlation expansion and the unchanged residual budget give the
zero-sector identity for the original constructed first error.

This is the endpoint needed to consume the positive-sector estimate (6.4)
in the existing residual-family maximum, whose index includes zero.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFirstErrorZero
open Classical MeasureTheory Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualErrorSplit Section5ActualConstructedErrorFamily
open Section5ActualResidualFamilyIteration
noncomputable section

private theorem no_error_representative
    {parameters : Definition57Parameters} {ell : ℕ}
    (M : Definition57ExactFError parameters ell 0) : False := by
  obtain ⟨component, _saturated, _unique⟩ := M.2.2.2
  obtain ⟨line, rooted, _owner⟩ := M.2.1.2.2.2.1 component
  have member : M.1.labels line ∈ M.1.labels.rootLabelSet M.1.data.layers :=
    (M.1.labels.mem_rootLabelSet M.1.data.layers (M.1.labels line)).mpr
      ⟨line, rooted, rfl⟩
  have roots : M.1.labels.rootLabelSet M.1.data.layers = Finset.Icc 1 0 :=
    M.2.1.2.2.1
  have impossible : M.1.labels line ∈ Finset.Icc 1 0 := roots ▸ member
  have bounds := Finset.mem_Icc.mp impossible
  omega

private theorem error_classes_empty (parameters : Definition57Parameters) (ell : ℕ) :
    IsEmpty (Definition511FError parameters ell 0) :=
  ⟨fun cls => no_error_representative (Quotient.out cls)⟩

private theorem ae_actualNextErrorOne_zero
    {d ell : ℕ} {parameters : Definition57Parameters}
    (two : 2 ≤ parameters.Lambda) (hd : 2 ≤ d)
    {epsilon : ℝ} (positive : 0 < epsilon) (tau : PositiveLayerWidth)
    (caps : ℕ → ℕ) (L : ℕ) (f0 : OneParticleProbabilityDensity d)
    (residual : ∀ N, Configuration d N → ℝ)
    (ellPositive : 1 ≤ ell)
    (capPositive : ∀ layer, 1 ≤ layer → layer ≤ L → 1 ≤ caps layer)
    (capNext : caps (L + 1) = parameters.Lambda) (finite : ∀ point, f0 point ≠ ⊤) :
    ∀ᵐ head : Configuration d 0 ∂volume,
      actualNextErrorOne (ell := ell) two hd positive tau caps L f0 residual head = 0 := by
  letI := error_classes_empty parameters ell
  have original := ae_actualCorrelation_expansion (s := 0)
    two hd positive tau ellPositive caps L capPositive capNext f0 finite
  filter_upwards [original] with head law
  have bound : |actualOneLayerCorrelationError (ell := ell) two hd positive tau caps L f0 head| ≤ 0 := by
    simpa only [tsum_empty] using law.2
  have equal : actualOneLayerCorrelationError (ell := ell) two hd positive tau caps L f0 head = 0 :=
    abs_eq_zero.mp (le_antisymm bound (abs_nonneg _))
  simp only [actualNextErrorOne, equal, abs_zero, actualErrorResidualBudget,
    tsum_empty, sub_zero, max_self]

/-- The same constructed first error vanishes in the zero-particle
sector at every layer, including its original inactive branches. No
cutting, good-component, or quantitative first-error estimate is assumed. -/
theorem ae_actualConstructedFirstErrorFamily_zero
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤) (n : ℕ) :
    ∀ᵐ head : Configuration d 0 ∂volume,
      actualConstructedFirstErrorFamily parameters hd two f0 n 0 head = 0 := by
  by_cases active : 1 ≤ n ∧ n ≤ parameters.L
  · have capPositive : ∀ layer, 1 ≤ layer → layer ≤ n - 1 → 1 ≤ parameters.Lambda layer := by
      intro layer positive bounded
      exact (by omega : 1 ≤ 2).trans (two layer positive (by omega))
    have capNext : parameters.Lambda (n - 1 + 1) = parameters.Lambda n :=
      congrArg parameters.Lambda (Nat.sub_add_cancel active.1)
    have result := ae_actualNextErrorOne_zero
      (parameters := ⟨parameters.Lambda n, parameters.Gamma⟩) (ell := n)
      (two n active.1 active.2) hd parameters.epsilon_positive parameters.tau
      parameters.Lambda (n - 1) f0 (actualLayerResidualFamily parameters hd two f0 (n - 1))
      active.1 capPositive capNext finite
    simpa only [actualConstructedFirstErrorFamily, dite_eq_left active] using result
  · filter_upwards [] with head
    simp only [actualConstructedFirstErrorFamily, dite_eq_right active]

end
end Boltzmann.Estimates.Section6ActualFirstErrorZero
