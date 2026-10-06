module

public import Boltzmann.Estimates.Section10NaturalCapSize
public import Boltzmann.Molecule.Section10.Proposition101Uniform

/-!
# Quantitative Proposition 10.1 and Remark 10.2 for natural-cap regular F

Locked source: printed pages 95--96. The support and rho logarithmic bounds
are derived from the existing regular-F membership, rather than requested
again from the caller. One small-epsilon threshold is chosen after d,L and
an upper bound for Gamma, before any molecule, labeling or configuration.
This module concerns the existing natural-cap family only. It neither
assumes nor proves the separate molecule enumeration in Proposition 7.2.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section10

open Boltzmann.HardSphere
open scoped BigOperators

noncomputable section

/-- A concrete version of the source's sufficiently-small epsilon convention. -/
theorem section10_log_large_of_epsilon_le {epsilon bound : ℝ}
    (positive : 0 < epsilon) (small : epsilon ≤ Real.exp (-bound)) :
    bound ≤ |Real.log epsilon| := by
  have logarithm : Real.log epsilon ≤ -bound :=
    (Real.log_le_iff_le_exp positive).mpr small
  exact (by linarith : bound ≤ -Real.log epsilon).trans (neg_le_abs _)

/-- The full replacement family has the printed logarithmic bound with
the ACTUAL Definition7.1 rho; no H0 or rho size hypothesis is added. -/
theorem initialLinkReplacement_card_le_log_of_naturalCap
    (parameters : Proposition325Parameters) (dimension : 1 ≤ parameters.scaleDimension)
    (small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon|)
    (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
    (member : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M) :
    (Fintype.card (InitialLinkReplacement ↥(initialLinkLabelSet M)) : ℝ) ≤
      |Real.log parameters.epsilon| ^
        (2 * (naturalCapRhoExponent parameters : ℝ) * (M.definition71Rho : ℝ)) := by
  apply initialLinkReplacement_card_le_log
  · have := Nat.cast_nonneg (α := ℝ) parameters.Gamma
    linarith
  · exact Nat.cast_nonneg _
  · exact_mod_cast initialLinkLabelSet_card_le_definition71Rho M
  · simpa only [Real.rpow_natCast] using
      definition71Rho_cast_le_log_pow_of_naturalCap parameters dimension small ell M member

/-- The source's uniform small-epsilon Proposition10.1 statement on the
existing regular natural-cap family. All support smallness is proved. -/
theorem exists_uniform_proposition101_naturalCap (d L Gamma : ℕ) (dimension : 1 ≤ d) :
    ∃ threshold : ℝ, 0 < threshold ∧ threshold ≤ 1 ∧
      ∀ (parameters : Proposition325Parameters),
        parameters.scaleDimension = d → parameters.L = L → parameters.Gamma ≤ Gamma →
        parameters.epsilon ≤ threshold →
        ∀ (ell : PositiveCumulantLayerIndex parameters.L) (M : LabeledMolecule)
          (member : MoleculeData.ExactIsFRepresentative (parameters.fParameters ell) M)
          (labels : NormalizedLineLabeling M.data.incidence)
          (oldBoundary : M.data.incidence.Link → InitialLinkBoundaryConvention)
          (newBoundary : Sym2 (Equation571InitialVertex (initialLinkLabelSet M)) →
            InitialLinkBoundaryConvention)
          (z : Boltzmann.Configuration d M.data.incidence.lineCount),
          initialLinkFactor M.wellFormed labels oldBoundary parameters.epsilon z ≤
            ∑ candidate : InitialLinkReplacement (Equation571InitialVertex (initialLinkLabelSet M)),
              initialLinkReplacementFactor M member.1 labels newBoundary parameters.epsilon z candidate := by
  let power : ℕ := L + ((10 * d) ^ 2) ^ L * (1 + 20 * d) + 2
  obtain ⟨radius, radiusPositive, radiusSmall, uniform⟩ :=
    exists_uniform_proposition101_of_log_support_bound d 1 (power : ℝ)
  refine ⟨min radius (Real.exp (-((Gamma : ℝ) + 2))),
    lt_min radiusPositive (Real.exp_pos _), (min_le_left _ _).trans radiusSmall, ?_⟩
  intro parameters dimensionEq layersEq gammaBound epsilonSmall ell M member labels oldBoundary newBoundary z
  have gammaCast : (parameters.Gamma : ℝ) ≤ Gamma := by exact_mod_cast gammaBound
  have gammaLog : (Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| :=
    section10_log_large_of_epsilon_le parameters.epsilon_positive
      (epsilonSmall.trans (min_le_right _ _))
  have small : (parameters.Gamma : ℝ) + 2 ≤ |Real.log parameters.epsilon| := by linarith
  have exponent : parameters.proposition104SizeExponent = power := by
    simp only [Proposition325Parameters.proposition104SizeExponent,
      Proposition325Parameters.layerSizeExponent, Proposition325Parameters.maximalLayerExponent,
      dimensionEq, layersEq, power]
  have support := initialLinkLabelSet_cast_le_log_pow_of_naturalCap parameters
    (by simpa only [dimensionEq] using dimension) small ell M member
  have bound : ((initialLinkLabelSet M).card : ℝ) ≤
      1 * |Real.log parameters.epsilon| ^ (power : ℝ) := by
    simpa only [one_mul, Real.rpow_natCast, exponent] using support
  exact uniform parameters.epsilon parameters.epsilon_positive
    (epsilonSmall.trans (min_le_left _ _)) M (parameters.fParameters ell)
    (Or.inl member) bound labels oldBoundary newBoundary z

end
end Boltzmann.Molecule.Section10
