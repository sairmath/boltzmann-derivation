module

public import Boltzmann.Estimates.Section6ActualTruncationPreviousResidualFamilyBound
public import Boltzmann.Estimates.Section6ActualTruncationTopClassCount
public import Boltzmann.Estimates.Section6ActualResidualOrbitEpsilonPayment

/-!
# The actual previous-residual orbit coefficient

The top clause bounds each molecule's non-root particle count by
`3 * Lambda_ell`.  This separates the genuine inverse-automorphism orbit
coefficient into a finite class count and its worst epsilon weight.  The
class count is then paid for by the quantitative normalized top code.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualTruncationPreviousResidualOrbitBound

open Classical Boltzmann.Molecule Boltzmann.Statistical Boltzmann.HardSphere
open Boltzmann.HardSphere.Section5ActualAE.Topological
open MoleculeData
open Section6ActualPositiveLayerTruncationPhysicalCover (actualSourceTopClass)
open Section6ActualPositiveLayerTruncationClassReadback (topLineAutomorphismGroup)
open Section6ActualTruncationPreviousResidualFamilyBound
open Section6ActualTruncationTopClassCount
open Section6ActualResidualOrbitEpsilonPayment
open scoped ENNReal BigOperators

noncomputable section

/-- The actual top-orbit coefficient is at most the number of source top
classes times the worst epsilon weight allowed by the top particle cap. -/
theorem actualPreviousResidualOrbitCoefficient_le_card_mul_epsilonWeight
    {d : ℕ} (parameters : Proposition325Parameters) (s : ℕ)
    (prior : Fin parameters.L) :
    actualPreviousResidualOrbitCoefficient (d := d) parameters s prior ≤
      (Nat.card (actualSourceTopClass d parameters.epsilon parameters.tau
        (parameters.fParameters (nextLayer parameters prior)) s) : ℝ≥0∞) *
        ENNReal.ofReal
          (parameters.epsilon ^
            (-(((d - 1) * (3 * parameters.Lambda (prior.1 + 1)) : ℕ) : ℤ))) := by
  by_cases initial : prior.1 = 0
  · simp [actualPreviousResidualOrbitCoefficient, initial]
  · let alpha := actualSourceTopClass d parameters.epsilon parameters.tau
      (parameters.fParameters (nextLayer parameters prior)) s
    let P := 3 * parameters.Lambda (prior.1 + 1)
    let W : ℝ≥0∞ := ENNReal.ofReal
      (parameters.epsilon ^ (-(((d - 1) * P : ℕ) : ℤ)))
    letI : Fintype alpha := Fintype.ofFinite _
    have each (fiber : alpha) :
        (Nat.card (topLineAutomorphismGroup (Quotient.out fiber.1).1.molecule) : ℝ≥0∞)⁻¹ *
            ENNReal.ofReal (associatedIntegralEpsilonFactor d
              (Quotient.out fiber.1).1.molecule.data parameters.epsilon) ≤ W := by
      let M := (Quotient.out fiber.1).1.molecule
      have nonrootLe : M.data.layers.nonrootLineNumber ≤ M.data.incidence.lineCount := by
        have partition := M.data.layers.rootLineNumber_add_nonrootLineNumber
        rw [RawIncidence.particleLineNumber_eq_lineCount] at partition
        omega
      have countBound : (d - 1) * M.data.layers.nonrootLineNumber ≤
          (d - 1) * P :=
        Nat.mul_le_mul_left _ (nonrootLe.trans
          (fiber_particleCount_le_threeLambda parameters s prior fiber))
      have exponentBound : -(((d - 1) * P : ℕ) : ℤ) ≤
          -(((d - 1) * M.data.layers.nonrootLineNumber : ℕ) : ℤ) := by
        exact neg_le_neg (by exact_mod_cast countBound)
      have weightBound : associatedIntegralEpsilonFactor d M.data parameters.epsilon ≤
          parameters.epsilon ^ (-(((d - 1) * P : ℕ) : ℤ)) := by
        change parameters.epsilon ^
          (-(((d - 1) * M.data.layers.nonrootLineNumber : ℕ) : ℤ)) ≤ _
        exact zpow_le_zpow_right_of_le_one₀
          parameters.epsilon_positive parameters.epsilon_lt_one.le exponentBound
      have invBound :
          (Nat.card (topLineAutomorphismGroup M) : ℝ≥0∞)⁻¹ ≤ 1 := by
        apply ENNReal.inv_le_one.mpr
        have positive : 1 ≤ Nat.card (topLineAutomorphismGroup M) := Nat.card_pos
        exact_mod_cast positive
      calc
        _ ≤ 1 * ENNReal.ofReal
            (parameters.epsilon ^ (-(((d - 1) * P : ℕ) : ℤ))) :=
          mul_le_mul' invBound (ENNReal.ofReal_le_ofReal weightBound)
        _ = W := by simp only [one_mul, W]
    simp only [actualPreviousResidualOrbitCoefficient, ite_eq_right initial, tsum_fintype]
    calc
      _ ≤ ∑ _fiber : alpha, W := Finset.sum_le_sum (fun fiber _ => each fiber)
      _ = (Nat.card alpha : ℝ≥0∞) * W := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.card_eq_fintype_card]
      _ = _ := rfl

/-- The finite normalized top code replaces the class cardinal by its
explicit zero-link count, without changing the genuine orbit coefficient. -/
theorem actualPreviousResidualOrbitCoefficient_le_count_mul_epsilonWeight
    {d : ℕ} (parameters : Proposition325Parameters) (s : ℕ)
    (prior : Fin parameters.L)
    (positive : 1 ≤ 3 * parameters.Lambda (prior.1 + 1)) :
    let P := 3 * parameters.Lambda (prior.1 + 1)
    let B := 5 * (parameters.Gamma + 2) * (P + 1)
    actualPreviousResidualOrbitCoefficient (d := d) parameters s prior ≤
      (((P + 1) * (B + 1) ^ (8 * B + 4) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal
          (parameters.epsilon ^
            (-(((d - 1) * P : ℕ) : ℤ))) := by
  let caps := parameters.fParameters (nextLayer parameters prior)
  let P := 3 * parameters.Lambda (prior.1 + 1)
  let B := 5 * (parameters.Gamma + 2) * (P + 1)
  have capPositive : 1 ≤ particleCap caps := by
    change 1 ≤ P
    exact positive
  have cardBound := actualSourceTopClass_card_le
    d parameters.epsilon parameters.tau caps s capPositive
  change Nat.card (actualSourceTopClass d parameters.epsilon parameters.tau caps s) ≤
    (P + 1) * (B + 1) ^ (8 * B + 4) at cardBound
  have cardBoundENN :
      (Nat.card (actualSourceTopClass d parameters.epsilon parameters.tau caps s) : ℝ≥0∞) ≤
        (((P + 1) * (B + 1) ^ (8 * B + 4) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast cardBound
  calc
    actualPreviousResidualOrbitCoefficient (d := d) parameters s prior ≤
        (Nat.card (actualSourceTopClass d parameters.epsilon parameters.tau caps s) : ℝ≥0∞) *
          ENNReal.ofReal
            (parameters.epsilon ^ (-(((d - 1) * P : ℕ) : ℤ))) :=
      actualPreviousResidualOrbitCoefficient_le_card_mul_epsilonWeight parameters s prior
    _ ≤ (((P + 1) * (B + 1) ^ (8 * B + 4) : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal
            (parameters.epsilon ^ (-(((d - 1) * P : ℕ) : ℤ))) :=
      mul_le_mul' cardBoundENN le_rfl

/-- At fixed dimension, number of layers, and recollision cap, the original
top-orbit coefficient together with the outer factor `2` is paid by the
exact equation-(3.20) epsilon prefactor. The only per-layer premise is the
existing positive cluster cap. -/
theorem exists_pos_two_mul_actualPreviousResidualOrbitCoefficient_le_equation320Factor
    (d L Gamma : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 → ∀ (s : ℕ) (prior : Fin parameters.L),
          1 ≤ parameters.Lambda (prior.1 + 1) →
          2 * actualPreviousResidualOrbitCoefficient (d := d) parameters s prior ≤
            parameters.equation320Factor d (nextLayer parameters prior) := by
  obtain ⟨epsilon0, positiveThreshold, scalar⟩ :=
    exists_pos_actualResidualOrbitCount_le_epsilonPower d L Gamma hd
  refine ⟨epsilon0, positiveThreshold, ?_⟩
  intro parameters dimension layers gamma small s prior positiveLambda
  let ell := nextLayer parameters prior
  let P := 3 * parameters.Lambda ell.1
  let B := 5 * (parameters.Gamma + 2) * (P + 1)
  let C := (P + 1) * (B + 1) ^ (8 * B + 4)
  have ellBound : ell.1 ≤ parameters.L := (Finset.mem_Icc.mp ell.2).2
  have scalarReal : ((2 * C : ℕ) : ℝ) ≤
      parameters.epsilon ^
        (-((5 * (d - 1) * parameters.Lambda ell.1 : ℕ) : ℤ)) := by
    change ((2 * ((P + 1) * (B + 1) ^ (8 * B + 4)) : ℕ) : ℝ) ≤
      parameters.epsilon ^
        (-((5 * (d - 1) * parameters.Lambda ell.1 : ℕ) : ℤ))
    rw [← mul_assoc]
    exact scalar parameters dimension layers gamma small ell.1 ellBound positiveLambda
  have scalarENN : (2 * C : ℝ≥0∞) ≤
      ENNReal.ofReal
        (parameters.epsilon ^
          (-((5 * (d - 1) * parameters.Lambda ell.1 : ℕ) : ℤ))) := by
    have h := ENNReal.ofReal_le_ofReal scalarReal
    simp only [ENNReal.ofReal_natCast] at h
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have positiveP : 1 ≤ P := by dsimp [P, ell, nextLayer]; omega
  have orbitBound :
      actualPreviousResidualOrbitCoefficient (d := d) parameters s prior ≤
        (C : ℝ≥0∞) *
          ENNReal.ofReal
            (parameters.epsilon ^
              (-(((d - 1) * P : ℕ) : ℤ))) := by
    simpa only [C, P, B, ell, nextLayer] using
      actualPreviousResidualOrbitCoefficient_le_count_mul_epsilonWeight
        parameters s prior positiveP
  calc
    2 * actualPreviousResidualOrbitCoefficient (d := d) parameters s prior ≤
        2 * ((C : ℝ≥0∞) *
          ENNReal.ofReal
            (parameters.epsilon ^ (-(((d - 1) * P : ℕ) : ℤ)))) :=
      mul_le_mul' le_rfl orbitBound
    _ = (2 * C : ℝ≥0∞) *
          ENNReal.ofReal
            (parameters.epsilon ^ (-(((d - 1) * P : ℕ) : ℤ))) := by
      simp only [mul_assoc]
    _ ≤ ENNReal.ofReal
          (parameters.epsilon ^
            (-((5 * (d - 1) * parameters.Lambda ell.1 : ℕ) : ℤ))) *
          ENNReal.ofReal
            (parameters.epsilon ^ (-(((d - 1) * P : ℕ) : ℤ))) :=
      mul_le_mul' scalarENN le_rfl
    _ = parameters.equation320Factor d ell := by
      rw [← ENNReal.ofReal_mul (zpow_pos parameters.epsilon_positive _).le]
      unfold Proposition325Parameters.equation320Factor
        Proposition325Parameters.equation320Exponent
      congr 1
      rw [← zpow_add₀ parameters.epsilon_positive.ne']
      congr 1
      dsimp [P]
      ring

/-- The genuine previous-layer residual mass, including the `2` from the
signed full source, is bounded by the paper epsilon factor times the actual
finite `q ≤ 3 Lambda_ell` family norm. -/
theorem exists_pos_two_mul_actualPreviousResidualLayerMass_le_familyMax
    (d L Gamma : ℕ) (hd : 2 ≤ d) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
        parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (s : ℕ) (prior : Fin parameters.L),
          2 * Section6ActualFullTruncationClassReadback.actualFullTruncationPreviousResidualLayerMass
              parameters hd two f0 s prior ≤
            parameters.equation320Factor d (nextLayer parameters prior) *
              ENNReal.ofReal (Section5ActualResidualFamilyNormBound.actualResidualFamilyL1Max
                (3 * parameters.Lambda (prior.1 + 1))
                (Section5ActualResidualFamilyIteration.actualLayerResidualFamily
                  parameters hd two f0 prior.1)) := by
  obtain ⟨epsilon0, positiveThreshold, paid⟩ :=
    exists_pos_two_mul_actualPreviousResidualOrbitCoefficient_le_equation320Factor
      d L Gamma hd
  refine ⟨epsilon0, positiveThreshold, ?_⟩
  intro parameters dimension layers gamma small two f0 s prior
  have positive : 1 ≤ parameters.Lambda (prior.1 + 1) := by
    have lower : 1 ≤ prior.1 + 1 := by omega
    have upper : prior.1 + 1 ≤ parameters.L := by omega
    have cap := two (prior.1 + 1) lower upper
    omega
  have coefficient := paid parameters dimension layers gamma small s prior positive
  have family := actualPreviousResidualLayerMass_le_orbitCoefficient_mul_familyMax
    parameters hd two f0 s prior
  calc
    2 * Section6ActualFullTruncationClassReadback.actualFullTruncationPreviousResidualLayerMass
          parameters hd two f0 s prior ≤
        2 * (actualPreviousResidualOrbitCoefficient (d := d) parameters s prior *
          ENNReal.ofReal (Section5ActualResidualFamilyNormBound.actualResidualFamilyL1Max
            (3 * parameters.Lambda (prior.1 + 1))
            (Section5ActualResidualFamilyIteration.actualLayerResidualFamily
              parameters hd two f0 prior.1))) :=
      mul_le_mul' le_rfl family
    _ = (2 * actualPreviousResidualOrbitCoefficient (d := d) parameters s prior) *
          ENNReal.ofReal (Section5ActualResidualFamilyNormBound.actualResidualFamilyL1Max
            (3 * parameters.Lambda (prior.1 + 1))
            (Section5ActualResidualFamilyIteration.actualLayerResidualFamily
              parameters hd two f0 prior.1)) := by rw [mul_assoc]
    _ ≤ parameters.equation320Factor d (nextLayer parameters prior) *
          ENNReal.ofReal (Section5ActualResidualFamilyNormBound.actualResidualFamilyL1Max
            (3 * parameters.Lambda (prior.1 + 1))
            (Section5ActualResidualFamilyIteration.actualLayerResidualFamily
              parameters hd two f0 prior.1)) :=
      mul_le_mul' coefficient le_rfl

end
end Boltzmann.Estimates.Section6ActualTruncationPreviousResidualOrbitBound
