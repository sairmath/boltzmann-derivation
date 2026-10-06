module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoAmbientSeedCount
public import Boltzmann.Molecule.Cutting.Prop1218StageBounds

/-!
# The numerical large-branch threshold for the actual seed gain

Dividing the source threshold (10 / upsilon)^4 by ten gives coefficient
1000 in front of upsilon inverse to the fourth power. The printed (13.16)
uses the weaker coefficient 100. Passing to it needs nonnegativity of
cTwo inverse times rho3, which the source consumer obtains from its actual
Stage 1 smallness bound on a natural connection count.

These lemmas only combine a branch threshold and an already established
one-tenth pair estimate. They are numerical consumers, not substitutes for
the execution producer or its gain proof. The ambient variant uses the
proved one-way comparison on the same current state and original Z0.
Neither lemma claims strict positivity from unrestricted real constants.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- The actual one-tenth count estimate and the source branch threshold
imply the printed coefficient 100. Only the product's needed sign appears;
no separate sign assumption on either source constant is hidden. -/
theorem p1218_largeRho_pair_lower
    {d mu pair : ℕ} {rho3 cTwo : ℝ}
    (product_nonneg : 0 ≤ cTwo⁻¹ * rho3)
    (large : (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 ≤ (mu : ℝ))
    (oneTenth : (mu : ℝ) / 10 ≤ (pair : ℝ)) :
    100 * ((upsilon d)⁻¹) ^ 4 * cTwo⁻¹ * rho3 ≤ (pair : ℝ) := by
  have scaled := div_le_div_of_nonneg_right large (by norm_num : (0 : ℝ) ≤ 10)
  have strong := scaled.trans oneTenth
  have coefficient : ((10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3) / 10 =
      1000 * ((upsilon d)⁻¹) ^ 4 * cTwo⁻¹ * rho3 := by
    simp only [div_eq_mul_inv]
    ring
  rw [coefficient] at strong
  have nonnegative : 0 ≤ ((upsilon d)⁻¹) ^ 4 * (cTwo⁻¹ * rho3) :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr (upsilon_pos d).le) 4) product_nonneg
  nlinarith only [strong, nonnegative]

/-- An ambient-lower Z0 threshold also suffices for the same actual pair
count: its seed quotient is a quotient of the restricted one. This remains
a consumer of the genuine restricted gain, not an execution existence claim. -/
theorem p1218_largeRho_pair_lower_of_ambientZ0
    (S L : Finset M.Atom) {d pair : ℕ} {rho3 cTwo : ℝ}
    (product_nonneg : 0 ≤ cTwo⁻¹ * rho3)
    (large : (10 / upsilon d) ^ 4 * cTwo⁻¹ * rho3 ≤
      (M.proposition1218StageTwoAmbientSeedCount S L
        (M.proposition1218StageTwoZ0 S L) : ℝ))
    (oneTenth : (M.proposition1218OvComponentNumber S
      (M.proposition1218StageTwoZ0 S L) : ℝ) / 10 ≤ (pair : ℝ)) :
    100 * ((upsilon d)⁻¹) ^ 4 * cTwo⁻¹ * rho3 ≤ (pair : ℝ) := by
  have compare :
      (M.proposition1218StageTwoAmbientSeedCount S L
        (M.proposition1218StageTwoZ0 S L) : ℝ) ≤
      (M.proposition1218OvComponentNumber S (M.proposition1218StageTwoZ0 S L) : ℝ) := by
    exact_mod_cast p1218_ambientZ0Count_le_restricted (M := M) S L
  exact p1218_largeRho_pair_lower product_nonneg (large.trans compare) oneTenth

end Boltzmann.Molecule.RawIncidence
