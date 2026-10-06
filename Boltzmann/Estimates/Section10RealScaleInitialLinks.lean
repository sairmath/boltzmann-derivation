module

public import Boltzmann.Estimates.Section10RealScaleSize
public import Boltzmann.Estimates.Section10NaturalCapInitialLinks

/-!
# Proposition 10.1 and Remark 10.2 from the original real regular-F scales

Locked source: printed pages 95--96. These endpoints use the literal
equation-(1.32) real sequence and literal real clause-A comparisons.
Their support/rho bounds and the auxiliary existing-F inclusion are proved,
not assumed. The candidate family, original factor, NEW endpoint readers,
far factor and equality conventions remain the established ones.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.HardSphere
open scoped BigOperators

noncomputable section

/-- The full printed replacement family is bounded using the actual rho
and the original real-scale source clauses. -/
theorem initialLinkReplacement_card_le_log_of_realScale
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (small : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon|)
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    (Fintype.card (InitialLinkReplacement ↥(initialLinkLabelSet M)) : ℝ) ≤
      |Real.log scales.epsilon| ^
        (2 * ((scales.sizeExponent + scales.layers + 3 : ℕ) : ℝ) * (M.definition71Rho : ℝ)) := by
  apply initialLinkReplacement_card_le_log
  · have := Nat.cast_nonneg (α := ℝ) Gamma
    linarith
  · exact Nat.cast_nonneg _
  · exact_mod_cast initialLinkLabelSet_card_le_definition71Rho M
  · simpa only [Real.rpow_natCast] using
      realScaleRegularF_rho_cast_le_log_pow scales dimension Gamma small ell M source

/-- The source's explicit sufficient epsilon threshold discharges all
Gamma/logarithm smallness in the literal Proposition10.4(1) conclusion. -/
theorem proposition104_realScale_size_of_epsilon_le
    (scales : RealScaleSequence) (dimension : 1 ≤ scales.dimension)
    (Gamma : ℕ) (positive : 0 < scales.epsilon)
    (small : scales.epsilon ≤ Real.exp (-((Gamma : ℝ) + 2)))
    (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
    (source : RealScaleRegularFClauses scales Gamma ell M) :
    (M.data.incidence.atomNumber : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent ∧
      (M.data.incidence.particleLineNumber : ℝ) ≤ |Real.log scales.epsilon| ^ scales.sizeExponent :=
  proposition104_realScale_size scales dimension Gamma
    (section10_log_large_of_epsilon_le positive small) ell M source

/-- Actual equation (10.1) for every original real-scale regular-F source,
with a threshold fixed before the source, labels, boundaries and positions.
No caller-supplied logarithmic support or rho bound remains. -/
theorem exists_uniform_proposition101_realScale (d L Gamma : ℕ) (dimension : 1 ≤ d) :
    ∃ threshold : ℝ, 0 < threshold ∧ threshold ≤ 1 ∧
      ∀ (scales : RealScaleSequence), scales.dimension = d → scales.layers = L →
        0 < scales.epsilon → scales.epsilon ≤ threshold →
        ∀ (gamma : ℕ), gamma ≤ Gamma →
        ∀ (ell : PositiveCumulantLayerIndex scales.layers) (M : LabeledMolecule)
          (source : RealScaleRegularFClauses scales gamma ell M)
          (labels : NormalizedLineLabeling M.data.incidence)
          (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
          (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
            InitialLinkBoundaryConvention)
          (z : Boltzmann.Configuration d M.data.incidence.lineCount),
          initialLinkFactor M.wellFormed labels oldBoundary scales.epsilon z ≤
            ∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
              initialLinkReplacementFactor M source.lowest labels newBoundary scales.epsilon z candidate := by
  let power : ℕ := L + (((10 * d) ^ 2) ^ L * (1 + 20 * d) + 3) + 2
  obtain ⟨radius, radiusPositive, radiusSmall, uniform⟩ :=
    exists_uniform_proposition101_of_log_support_bound d 1 (power : ℝ)
  refine ⟨min radius (Real.exp (-((Gamma : ℝ) + 2))),
    lt_min radiusPositive (Real.exp_pos _), (min_le_left _ _).trans radiusSmall, ?_⟩
  intro scales dimensionEq layersEq positive epsilonSmall gamma gammaBound ell M source labels oldBoundary newBoundary z
  have gammaCast : (gamma : ℝ) ≤ Gamma := by exact_mod_cast gammaBound
  have gammaLog : (Gamma : ℝ) + 2 ≤ |Real.log scales.epsilon| :=
    section10_log_large_of_epsilon_le positive (epsilonSmall.trans (min_le_right _ _))
  have small : (gamma : ℝ) + 2 ≤ |Real.log scales.epsilon| := by linarith
  have exponent : scales.sizeExponent = power := by
    simp only [RealScaleSequence.sizeExponent, RealScaleSequence.layerExponent,
      RealScaleSequence.maximalExponent, dimensionEq, layersEq, power]
  have support := realScaleRegularF_initialSupport_cast_le_log_pow scales
    (by simpa only [dimensionEq] using dimension) gamma small ell M source
  have bound : ((initialLinkLabelSet M).card : ℝ) ≤
      1 * |Real.log scales.epsilon| ^ (power : ℝ) := by
    simpa only [one_mul, Real.rpow_natCast, exponent] using support
  exact uniform scales.epsilon positive (epsilonSmall.trans (min_le_left _ _))
    M (scales.ceilParameters gamma ell) (Or.inl source.toExactRepresentative)
    bound labels oldBoundary newBoundary z

end
end Boltzmann.Molecule.Section10
