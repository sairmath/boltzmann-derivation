module

public import Boltzmann.Molecule.Definition93OriginalCaseTwoWeightAbsorption
public import Boltzmann.HardSphere.NativeCentralHeightBound

/-!
# Literal Case 2 native-height weight gain



Locked arXiv:2408.07818v3, Proposition9.3(2), Case2, printed81,
the scalar absorption after (9.40). This consumer removes the finite-K
premise from the earlier scalar estimate: the actual native height density
at epsilon/|zeta| is bounded from the original separation conditions.
The uniform threshold epsilon<=1/64 is fixed before upsilon and geometry.

Both the printed two-thirds weight bound and the coefficient-one gain
after the original epsilon^(d-1) prefactor are proved. No source measure,
conditional trace, support-to-measure identity or physical Delta conclusion
is assumed or asserted. Real exponents and the d=2 density are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.OriginalCaseTwoNativeWeightGain

noncomputable section

/-- Original gap bounds directly absorb the actual native height density,
with no supplied scalar density bound or auxiliary K premise. -/
theorem native_weight_le_two_thirds_and_prefactor_le_power
    {d : ℕ} (hd : 2 ≤ d) {epsilon : ℝ}
    (he : 0 < epsilon) (hsmall : epsilon ≤ 1 / 64)
    (upsilon : ℝ) (hupsilon : 0 < upsilon ∧ upsilon < 1 / (6 * (d : ℝ)))
    (t1 t2 : ℝ) (v1 v3 : Velocity d) (zeta : Position d)
    (gapLower : epsilon ^ upsilon ≤ |t1 - t2|)
    (firstLower : epsilon ^ upsilon ≤ ‖v1 - v3‖)
    (zetaLower : (1 / 2 : ℝ) * epsilon ^ (2 * upsilon) ≤ ‖zeta‖) :
    let W := |t1 - t2| ^ (-((d : ℝ) - 1)) *
      ‖v1 - v3‖ ^ (-((d : ℝ) - 2)) * ‖zeta‖ ^ (-1 : ℝ)
    let density := (1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)
    W * density ≤ epsilon ^ (-(2 / 3 : ℝ)) ∧
      epsilon ^ ((d : ℝ) - 1) * (W * density) ≤ epsilon ^ upsilon := by
  let W := |t1 - t2| ^ (-((d : ℝ) - 1)) *
    ‖v1 - v3‖ ^ (-((d : ℝ) - 2)) * ‖zeta‖ ^ (-1 : ℝ)
  let density := (1 - (epsilon / ‖zeta‖) ^ 2) ^ (((d : ℝ) - 3) / 2)
  change W * density ≤ epsilon ^ (-(2 / 3 : ℝ)) ∧
    epsilon ^ ((d : ℝ) - 1) * (W * density) ≤ epsilon ^ upsilon
  have threshold : epsilon ≤ (max (1 : ℝ) (2 * 2)) ^ (-3 : ℝ) := by
    norm_num [Real.rpow_neg_ofNat] at ⊢
    exact hsmall
  have absorbed := OriginalCaseTwoWeightAbsorption.scalar_weight_le_two_thirds_and_prefactor_le_power
    hd (2 : ℝ) (by norm_num) he threshold upsilon hupsilon t1 t2 v1 v3 zeta
    gapLower firstLower zetaLower
  have heightBound : density ≤ 2 :=
    (HardSphere.NativeCentralHeightBound.case_two_centrality_and_density_le_two
      hd he hsmall upsilon hupsilon zeta zetaLower).2
  have weightNonnegative : 0 ≤ W := by
    dsimp only [W]
    positivity
  have dominate : W * density ≤ 2 * W := by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left heightBound weightNonnegative
  exact ⟨dominate.trans absorbed.1,
    (mul_le_mul_of_nonneg_left dominate (Real.rpow_nonneg he.le _)).trans absorbed.2⟩

end

end Boltzmann.Molecule.OriginalCaseTwoNativeWeightGain
