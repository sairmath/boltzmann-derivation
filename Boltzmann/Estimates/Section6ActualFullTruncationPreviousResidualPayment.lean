module

public import Boltzmann.Estimates.Section6ActualTruncationPreviousResidualOrbitBound
public import Boltzmann.Estimates.Section6ActualResidualPaymentWidth

/-!
# The previous-layer residual of the actual (3.20) source, paid by (3.19) and (6.4)

Locked source: arXiv:2408.07818v3, printed page 178 ("The term `Err((ℓ − 1)τ)` is
already controlled using (3.19) and (6.4)"), equation (3.20) (printed page 34) and its
derivation (printed pages 59–61).

`exists_pos_two_mul_actualPreviousResidualLayerMass_le_familyMax` bounds twice the
previous-residual layer mass of the actual (3.20) source at the prior sector `ℓ − 1` by
the (3.20) prefactor `ε^(-8(d-1)Λ_ℓ)` (`equation320Factor`) times the L1 maximum of the
actual residual family `Err((ℓ − 1)τ)` over the particle numbers `q ≤ 3Λ_ℓ`.  This module
pays that product with (3.19) and (6.4):

* `ofReal_actualResidualFamilyL1Max_le_paymentBudget`: every `q ≤ 3Λ_ℓ` is at most
  `A_{ℓ−1} = Λ_ℓ^(10d)`, so the actual Chapter 5 iteration (3.19) with (6.4) at the
  numerical payment width (`actualResidual_L1_le_paymentBudget`) bounds the family maximum
  by the (3.19) budget at `ℓ − 1`;
* `exists_pos_equation320Factor_mul_paymentBudget_le`: at fixed `d, L`, payment width
  `Δ < 1` and exponent `ρ`, one threshold below which the prefactor times that budget is
  at most `ε^ρ` at every prior sector.  Every term of the budget carries `Δ^(Λ_k/10)` with
  `k ≤ ℓ − 1`, and `Λ_k = Λ_{k+1}^((10d)²)` beats every fixed power of `ε^(-1)` at the
  scale `Λ_{k+1} ≥ Λ_j, A_j, Λ_ℓ` (`j > k`), since `|log ε| < Λ_{k+1} + 1`;
* `exists_pos_two_mul_actualPreviousResidualLayerMass_le_epsilonPower`: the combination,
  below one threshold fixed after `d, L, Γ, Δ, ρ` and before the parameter block, the
  initial law, the Chapter 5 family and the roots.

Nonclaims: (6.4) is a hypothesis here; no class-mass bound, no Proposition 6.3 and no
(6.5) is asserted.  The orbit count and the (3.20) prefactor are the published
`Section6ActualTruncationPreviousResidualOrbitBound`; nothing is restated.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section6ActualFullTruncationPreviousResidualPayment

open Classical MeasureTheory Filter Asymptotics Boltzmann.Molecule Boltzmann.Statistical
open Boltzmann.HardSphere Boltzmann.HardSphere.Section5ActualAE.Topological
open Section5ActualConstructedErrorFamily Section5InitialGainActualFamily
open Section5ActualResidualFamilyIteration (actualLayerResidualFamily)
open Section5ActualResidualFamilyNormBound (actualResidualFamilyL1Max)
open Section6ActualFullTruncationClassReadback (actualFullTruncationPreviousResidualLayerMass)
open Section6ActualTruncationPreviousResidualFamilyBound (nextLayer)
open Section6ActualTruncationPreviousResidualOrbitBound
open Section6ActualResidualPaymentWidth (actualResidualPaymentBudget
  actualResidual_L1_le_paymentBudget)
open scoped NNReal ENNReal BigOperators

noncomputable section

/-! ## The caps of (1.32) along the layers -/

private theorem A_succ_le (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension) {j : ℕ} (bounded : j + 1 ≤ parameters.L) :
    parameters.A (j + 1) ≤ parameters.A j := by
  have previous : parameters.A j =
      parameters.Lambda (j + 1) ^ (10 * parameters.scaleDimension) := by
    simpa using parameters.A_previous_eq (j + 1) (by omega) bounded
  rw [previous, parameters.Lambda_eq (j + 1) bounded, ← pow_mul]
  exact Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) _

private theorem A_antitone (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension) :
    ∀ n i : ℕ, i + n ≤ parameters.L → parameters.A (i + n) ≤ parameters.A i := by
  intro n
  induction n with
  | zero => intro i _; exact le_rfl
  | succ n ih =>
      intro i bounded
      calc parameters.A (i + (n + 1)) = parameters.A (i + n + 1) := rfl
        _ ≤ parameters.A (i + n) := A_succ_le parameters dimension (by omega)
        _ ≤ parameters.A i := ih i (by omega)

private theorem A_le_of_le (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension) {i j : ℕ} (order : i ≤ j)
    (bounded : j ≤ parameters.L) : parameters.A j ≤ parameters.A i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le order
  exact A_antitone parameters dimension n i bounded

private theorem Lambda_le_of_le (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension) {i j : ℕ} (order : i ≤ j)
    (bounded : j ≤ parameters.L) : parameters.Lambda j ≤ parameters.Lambda i := by
  rw [parameters.Lambda_eq j bounded, parameters.Lambda_eq i (order.trans bounded)]
  exact Nat.pow_le_pow_left (A_le_of_le parameters dimension order bounded) _

private theorem A_le_Lambda (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension) {j : ℕ} (bounded : j ≤ parameters.L) :
    parameters.A j ≤ parameters.Lambda j := by
  rw [parameters.Lambda_eq j bounded]
  exact Nat.le_self_pow (by omega) _

/-! ## The residual family maximum under (3.19) and (6.4) -/

/-- **The family maximum is paid by the (3.19) budget.**  Every particle number
`q ≤ 3Λ_ℓ` of the family maximum is at most `A_{ℓ−1} = Λ_ℓ^(10d)`, so the actual Chapter 5
iteration with (6.4) at the payment width bounds each residual L1 by the budget at
`ℓ − 1`. -/
theorem ofReal_actualResidualFamilyL1Max_le_paymentBudget
    {d : ℕ} (parameters : Proposition325Parameters) (hd : 2 ≤ d)
    (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
    (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
    (compatible : parameters.DimensionCompatible d)
    (convention : InitialLinkBoundaryConvention)
    (family : ActualChapter5Family parameters hd two f0 finite compatible convention)
    (paymentWidth : PositiveLayerWidth)
    (firstErrorBound : ∀ (k : PositiveCumulantLayerIndex parameters.L) (p : ℕ),
      1 ≤ p → p ≤ parameters.A k.1 →
      (∫⁻ head : Boltzmann.Configuration d p,
        ENNReal.ofReal |actualConstructedFirstErrorFamily parameters hd two f0 k.1 p head|) ≤
        ENNReal.ofReal ((paymentWidth.1 : ℝ) ^ ((parameters.Lambda k.1 : ℝ) / 10)))
    (prior : Fin parameters.L) :
    ENNReal.ofReal (actualResidualFamilyL1Max (3 * parameters.Lambda (prior.1 + 1))
        (actualLayerResidualFamily parameters hd two f0 prior.1)) ≤
      actualResidualPaymentBudget d parameters paymentWidth prior.1 := by
  have bounded : prior.1 ≤ parameters.L := prior.2.le
  have dimension : parameters.scaleDimension = d := compatible
  have lambdaTwo : 2 ≤ parameters.Lambda (prior.1 + 1) :=
    two (prior.1 + 1) (by omega) prior.2
  have previous : parameters.A prior.1 =
      parameters.Lambda (prior.1 + 1) ^ (10 * parameters.scaleDimension) := by
    simpa using parameters.A_previous_eq (prior.1 + 1) (by omega) prior.2
  have cap : 3 * parameters.Lambda (prior.1 + 1) ≤ parameters.A prior.1 := by
    rw [previous]
    have square : 4 ≤ parameters.Lambda (prior.1 + 1) * parameters.Lambda (prior.1 + 1) :=
      Nat.mul_le_mul lambdaTwo lambdaTwo
    calc
      3 * parameters.Lambda (prior.1 + 1) ≤
          (parameters.Lambda (prior.1 + 1) * parameters.Lambda (prior.1 + 1)) *
            parameters.Lambda (prior.1 + 1) :=
        Nat.mul_le_mul_right _ (le_trans (by norm_num) square)
      _ = parameters.Lambda (prior.1 + 1) ^ 3 := by ring
      _ ≤ parameters.Lambda (prior.1 + 1) ^ (10 * parameters.scaleDimension) :=
        Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨index, -, attained⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin (3 * parameters.Lambda (prior.1 + 1) + 1))).Nonempty)
    (fun p : Fin (3 * parameters.Lambda (prior.1 + 1) + 1) =>
      ∫ initial : Boltzmann.Configuration d p.1,
        |actualLayerResidualFamily parameters hd two f0 prior.1 p.1 initial|)
  unfold actualResidualFamilyL1Max
  rw [attained]
  have cutoff : index.1 ≤ parameters.A prior.1 := (Nat.le_of_lt_succ index.2).trans cap
  rw [ofReal_integral_eq_lintegral_ofReal (family.residualL1 prior.1 bounded index.1).abs
    (Filter.Eventually.of_forall (fun _ => abs_nonneg _))]
  exact actualResidual_L1_le_paymentBudget parameters hd two f0 finite compatible convention
    family paymentWidth firstErrorBound prior.1 bounded index.1 cutoff

/-! ## The (3.20) prefactor against the (3.19) budget -/

/-- Real polynomial dominance with a nonnegative threshold: the published private scalar
lemma `exists_nat_polynomial_dominance` of `PageSixtyTwoCommonStepTwoFixedScales`, on a
real variable. -/
private theorem exists_polynomial_dominance_real (c C D : ℝ) {p q : ℕ} (hc : 0 < c)
    (hqp : q < p) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ x : ℝ, N ≤ x → D + C * x ^ q ≤ c * x ^ p := by
  have hp : 0 < p := Nat.zero_lt_of_lt hqp
  have hconst : (fun _ : ℝ ↦ D) =o[atTop] (fun x : ℝ ↦ x ^ p) := by
    simpa using (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) hp).const_mul_left D
  have hpower : (fun x : ℝ ↦ C * x ^ q) =o[atTop] (fun x : ℝ ↦ x ^ p) :=
    (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) hqp).const_mul_left C
  have hbound : ∀ᶠ x : ℝ in atTop, ‖D + C * x ^ q‖ ≤ c * ‖x ^ p‖ :=
    (hconst.add hpower).bound hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
  refine ⟨max N 0, le_max_right _ _, fun x hx => ?_⟩
  have xN : N ≤ x := (le_max_left N 0).trans hx
  have xNonneg : 0 ≤ x := (le_max_right N 0).trans hx
  calc
    D + C * x ^ q ≤ ‖D + C * x ^ q‖ := Real.le_norm_self _
    _ ≤ c * ‖x ^ p‖ := hN x xN
    _ = c * x ^ p := by rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg xNonneg _)]

/-- **The logarithmic comparison.**  At fixed `d, L`, payment width `Δ < 1` and exponent
`ρ`, below one threshold, for every prior sector and every `1 ≤ k ≤ prior`: the layer
count, the (3.19) amplification of the layers `j ∈ (k, prior]` and the (3.20) prefactor at
`Λ_{prior+1}` are dominated by `Δ^(Λ_k/10)`. -/
private theorem exists_pos_equation320_log_inequality
    (d L : ℕ) (hd : 2 ≤ d) (paymentWidth : PositiveLayerWidth) (rho : ℝ)
    (paymentSmall : (paymentWidth.1 : ℝ) < 1) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ (prior : Fin parameters.L), ∀ k ∈ Finset.Icc 1 prior.1,
          Real.log (L : ℝ) +
              Real.log (paymentWidth.1 : ℝ) * ((parameters.Lambda k : ℝ) / 10) +
              ∑ j ∈ Finset.Icc (k + 1) prior.1,
                Real.log parameters.epsilon *
                  (-((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℝ)) +
              Real.log parameters.epsilon *
                (-((8 * (d - 1) * parameters.Lambda (prior.1 + 1) : ℕ) : ℝ)) ≤
            Real.log parameters.epsilon * rho := by
  set e : ℝ := ((d - 1 : ℕ) : ℝ) with he
  have eNonneg : 0 ≤ e := Nat.cast_nonneg _
  set a : ℝ := -Real.log (paymentWidth.1 : ℝ) with ha
  have widthPositive : 0 < (paymentWidth.1 : ℝ) := by exact_mod_cast paymentWidth.2
  have aPositive : 0 < a := neg_pos.mpr (Real.log_neg widthPositive paymentSmall)
  have exponentGap : 4 < (10 * d) ^ 2 := by nlinarith
  obtain ⟨N, NNonneg, dominance⟩ := exists_polynomial_dominance_real (a / 10)
    (4 * e * (L : ℝ) + 16 * e + 2 * |rho|) (L : ℝ) (by positivity) exponentGap
  refine ⟨Real.exp (-(N + 3)), Real.exp_pos _, ?_⟩
  intro parameters compatible sameL small prior k member
  have dimension : parameters.scaleDimension = d := compatible
  have dimensionOne : 1 ≤ parameters.scaleDimension := by omega
  obtain ⟨kLow, kHigh⟩ := Finset.mem_Icc.mp member
  have priorBound : prior.1 + 1 ≤ parameters.L := prior.2
  have kNext : k + 1 ≤ parameters.L := by omega
  have epsilonPositive := parameters.epsilon_positive
  set x : ℝ := -Real.log parameters.epsilon with hx
  have xLarge : N + 3 ≤ x := by
    have bound := Real.log_le_log epsilonPositive small
    rw [Real.log_exp] at bound
    linarith
  have absLog : |Real.log parameters.epsilon| = x := by
    rw [hx, abs_of_neg (Real.log_neg epsilonPositive parameters.epsilon_lt_one)]
  have terminal : x < (parameters.A parameters.L : ℝ) + 1 := by
    have bound := parameters.log_lt_A_terminal_succ
    rw [absLog] at bound
    exact_mod_cast bound
  set Y : ℕ := parameters.Lambda (k + 1) with hY
  have AY : parameters.A parameters.L ≤ Y :=
    (A_le_of_le parameters dimensionOne kNext le_rfl).trans
      (A_le_Lambda parameters dimensionOne kNext)
  have AYReal : (parameters.A parameters.L : ℝ) ≤ (Y : ℝ) := by exact_mod_cast AY
  have YLarge : N ≤ (Y : ℝ) := by linarith
  have YOne : (1 : ℝ) ≤ (Y : ℝ) := by linarith
  have xLeY : x ≤ 2 * (Y : ℝ) := by linarith
  have xNonneg : 0 ≤ x := by linarith
  -- `Λ_k = Λ_{k+1}^((10d)²)`
  have lambdaK : (parameters.Lambda k : ℝ) = (Y : ℝ) ^ ((10 * d) ^ 2) := by
    have previous : parameters.A k =
        parameters.Lambda (k + 1) ^ (10 * parameters.scaleDimension) := by
      simpa using parameters.A_previous_eq (k + 1) (by omega) kNext
    rw [parameters.Lambda_eq k (by omega), previous, ← pow_mul, dimension, ← hY]
    push_cast
    ring
  -- the (3.20) prefactor at `Λ_{prior+1} ≤ Λ_{k+1}`
  have lambdaNext : parameters.Lambda (prior.1 + 1) ≤ Y :=
    Lambda_le_of_le parameters dimensionOne (by omega) priorBound
  have prefactor : Real.log parameters.epsilon *
      (-((8 * (d - 1) * parameters.Lambda (prior.1 + 1) : ℕ) : ℝ)) ≤
      x * (8 * e * (Y : ℝ)) := by
    have natBound : 8 * (d - 1) * parameters.Lambda (prior.1 + 1) ≤ 8 * (d - 1) * Y :=
      Nat.mul_le_mul_left _ lambdaNext
    have castBound : ((8 * (d - 1) * parameters.Lambda (prior.1 + 1) : ℕ) : ℝ) ≤
        8 * e * (Y : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr natBound
      simpa only [Nat.cast_mul, Nat.cast_ofNat, he] using this
    calc
      Real.log parameters.epsilon *
          (-((8 * (d - 1) * parameters.Lambda (prior.1 + 1) : ℕ) : ℝ)) =
          x * ((8 * (d - 1) * parameters.Lambda (prior.1 + 1) : ℕ) : ℝ) := by
        rw [hx]
        ring
      _ ≤ x * (8 * e * (Y : ℝ)) := mul_le_mul_of_nonneg_left castBound xNonneg
  -- the (3.19) amplification of the layers `j ∈ (k, prior]`
  have sumBound : ∑ j ∈ Finset.Icc (k + 1) prior.1,
      Real.log parameters.epsilon *
        (-((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℝ)) ≤
      (L : ℝ) * (x * (2 * e * (Y : ℝ) ^ 3)) := by
    have each : ∀ j ∈ Finset.Icc (k + 1) prior.1,
        Real.log parameters.epsilon *
          (-((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℝ)) ≤
        x * (2 * e * (Y : ℝ) ^ 3) := by
      intro j memberJ
      obtain ⟨jLow, jHigh⟩ := Finset.mem_Icc.mp memberJ
      have jBound : j ≤ parameters.L := by omega
      have lambdaJ : parameters.Lambda j ≤ Y :=
        Lambda_le_of_le parameters dimensionOne jLow jBound
      have AJ : parameters.A j ≤ Y :=
        (A_le_of_le parameters dimensionOne jLow jBound).trans
          (A_le_Lambda parameters dimensionOne kNext)
      have natBound : 2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) ≤
          2 * (d - 1) * Y ^ 3 := by
        apply Nat.mul_le_mul_left
        calc
          parameters.Lambda j ^ 2 * parameters.A j ≤ Y ^ 2 * Y :=
            Nat.mul_le_mul (Nat.pow_le_pow_left lambdaJ 2) AJ
          _ = Y ^ 3 := by ring
      have castBound : ((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℝ) ≤
          2 * e * (Y : ℝ) ^ 3 := by
        have := (Nat.cast_le (α := ℝ)).mpr natBound
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, he] using this
      calc
        Real.log parameters.epsilon *
            (-((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℝ)) =
            x * ((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℝ) := by
          rw [hx]
          ring
        _ ≤ x * (2 * e * (Y : ℝ) ^ 3) := mul_le_mul_of_nonneg_left castBound xNonneg
    have termNonneg : 0 ≤ x * (2 * e * (Y : ℝ) ^ 3) := by positivity
    calc
      _ ≤ ∑ _j ∈ Finset.Icc (k + 1) prior.1, x * (2 * e * (Y : ℝ) ^ 3) :=
        Finset.sum_le_sum each
      _ = ((Finset.Icc (k + 1) prior.1).card : ℝ) * (x * (2 * e * (Y : ℝ) ^ 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (x * (2 * e * (Y : ℝ) ^ 3)) := by
        apply mul_le_mul_of_nonneg_right _ termNonneg
        have card : (Finset.Icc (k + 1) prior.1).card ≤ L := by
          rw [Nat.card_Icc]
          omega
        exact_mod_cast card
  -- the layer count
  have logL : Real.log (L : ℝ) ≤ (L : ℝ) := by
    rcases Nat.eq_zero_or_pos L with zero | positive
    · rw [zero, Nat.cast_zero, Real.log_zero]
    · exact (Real.log_le_sub_one_of_pos (by exact_mod_cast positive)).trans (by linarith)
  -- the dominance at `Y`
  have dominant := dominance (Y : ℝ) YLarge
  have rhoBound : x * rho ≤ 2 * |rho| * (Y : ℝ) := by
    have first : x * rho ≤ x * |rho| := mul_le_mul_of_nonneg_left (le_abs_self rho) xNonneg
    have second : x * |rho| ≤ 2 * (Y : ℝ) * |rho| :=
      mul_le_mul_of_nonneg_right xLeY (abs_nonneg rho)
    linarith
  have Y2 : (Y : ℝ) ≤ (Y : ℝ) ^ 4 := by
    calc (Y : ℝ) = (Y : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Y : ℝ) ^ 4 := pow_le_pow_right₀ YOne (by norm_num)
  have Y3 : (Y : ℝ) ^ 2 ≤ (Y : ℝ) ^ 4 := pow_le_pow_right₀ YOne (by norm_num)
  have amplification : x * (2 * e * (Y : ℝ) ^ 3) ≤ 2 * (Y : ℝ) * (2 * e * (Y : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_right xLeY (by positivity)
  have prefactorY : x * (8 * e * (Y : ℝ)) ≤ 2 * (Y : ℝ) * (8 * e * (Y : ℝ)) :=
    mul_le_mul_of_nonneg_right xLeY (by positivity)
  have widthTerm : Real.log (paymentWidth.1 : ℝ) * ((parameters.Lambda k : ℝ) / 10) =
      -(a / 10 * (Y : ℝ) ^ ((10 * d) ^ 2)) := by
    rw [lambdaK, ha]
    ring
  have rhoTerm : Real.log parameters.epsilon * rho = -(x * rho) := by
    rw [hx]
    ring
  rw [widthTerm, rhoTerm]
  have LNonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have sumY : (L : ℝ) * (x * (2 * e * (Y : ℝ) ^ 3)) ≤ 4 * e * (L : ℝ) * (Y : ℝ) ^ 4 := by
    calc (L : ℝ) * (x * (2 * e * (Y : ℝ) ^ 3))
        ≤ (L : ℝ) * (2 * (Y : ℝ) * (2 * e * (Y : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left amplification LNonneg
      _ = 4 * e * (L : ℝ) * (Y : ℝ) ^ 4 := by ring
  have prefactorY4 : 2 * (Y : ℝ) * (8 * e * (Y : ℝ)) ≤ 16 * e * (Y : ℝ) ^ 4 := by
    calc 2 * (Y : ℝ) * (8 * e * (Y : ℝ)) = 16 * e * (Y : ℝ) ^ 2 := by ring
      _ ≤ 16 * e * (Y : ℝ) ^ 4 := mul_le_mul_of_nonneg_left Y3 (by positivity)
  have rhoY4 : 2 * |rho| * (Y : ℝ) ≤ 2 * |rho| * (Y : ℝ) ^ 4 :=
    mul_le_mul_of_nonneg_left Y2 (by positivity)
  have expand : (L : ℝ) + (4 * e * (L : ℝ) + 16 * e + 2 * |rho|) * (Y : ℝ) ^ 4 =
      (L : ℝ) + 4 * e * (L : ℝ) * (Y : ℝ) ^ 4 + 16 * e * (Y : ℝ) ^ 4 +
        2 * |rho| * (Y : ℝ) ^ 4 := by ring
  linarith [logL, sumBound, prefactor, prefactorY, sumY, prefactorY4, rhoBound, rhoY4,
    dominant, expand]

/-- The rpow bridge for the exponential of a natural-factor logarithm: the same one-line
bridge as the published private `exp_log_originalLayerFactor`. -/
private theorem exp_log_natFactor {epsilon : ℝ} (positive : 0 < epsilon) (X : ℕ) :
    Real.exp (Real.log epsilon * (-((X : ℕ) : ℝ))) = epsilon ^ (-(X : ℤ)) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos positive]
  congr 2
  push_cast
  ring

/-- **The (3.20) prefactor times the (3.19) budget.**  At fixed `d, L`, payment width
`Δ < 1` and exponent `ρ`, one threshold fixed before the parameter block below which, at
every prior sector, `ε^(-8(d-1)Λ_ℓ)` times the (3.19) budget at `ℓ − 1` is at most
`ε^ρ`. -/
theorem exists_pos_equation320Factor_mul_paymentBudget_le
    (d L : ℕ) (hd : 2 ≤ d) (paymentWidth : PositiveLayerWidth) (rho : ℝ)
    (paymentSmall : (paymentWidth.1 : ℝ) < 1) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L → parameters.epsilon ≤ epsilon0 →
        ∀ prior : Fin parameters.L,
          parameters.equation320Factor d (nextLayer parameters prior) *
              actualResidualPaymentBudget d parameters paymentWidth prior.1 ≤
            ENNReal.ofReal (parameters.epsilon ^ rho) := by
  obtain ⟨epsilon0, positive0, logarithmic⟩ :=
    exists_pos_equation320_log_inequality d L hd paymentWidth rho paymentSmall
  refine ⟨epsilon0, positive0, ?_⟩
  intro parameters compatible sameL small prior
  have LPositive : 1 ≤ L := sameL ▸ parameters.L_positive
  have epsilonPositive := parameters.epsilon_positive
  have widthPositive : 0 < (paymentWidth.1 : ℝ) := by exact_mod_cast paymentWidth.2
  have LReal : (0 : ℝ) < (L : ℝ) := by exact_mod_cast LPositive
  set factor : ℝ := parameters.epsilon ^
    (-((8 * (d - 1) * parameters.Lambda (prior.1 + 1) : ℕ) : ℤ)) with hfactor
  have factorEq : parameters.equation320Factor d (nextLayer parameters prior) =
      ENNReal.ofReal factor := rfl
  have factorNonneg : 0 ≤ factor := (zpow_pos epsilonPositive _).le
  have perTerm : ∀ k ∈ Finset.Icc 1 prior.1,
      ENNReal.ofReal factor *
          (ENNReal.ofReal ((paymentWidth.1 : ℝ) ^ ((parameters.Lambda k : ℝ) / 10)) *
            ∏ j ∈ Finset.Icc (k + 1) prior.1,
              ENNReal.ofReal (parameters.epsilon ^
                (-((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℤ)))) ≤
        ENNReal.ofReal (parameters.epsilon ^ rho / L) := by
    intro k member
    have exponential := Real.exp_le_exp.mpr
      (logarithmic parameters compatible sameL small prior k member)
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log LReal,
      ← Real.rpow_def_of_pos widthPositive, Real.exp_sum,
      exp_log_natFactor epsilonPositive, ← Real.rpow_def_of_pos epsilonPositive]
      at exponential
    simp_rw [exp_log_natFactor epsilonPositive] at exponential
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => (zpow_pos epsilonPositive _).le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg widthPositive.le _),
      ← ENNReal.ofReal_mul factorNonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ LReal]
    calc factor * ((paymentWidth.1 : ℝ) ^ ((parameters.Lambda k : ℝ) / 10) *
          ∏ j ∈ Finset.Icc (k + 1) prior.1, parameters.epsilon ^
            (-((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℤ))) * (L : ℝ)
        = (L : ℝ) * (paymentWidth.1 : ℝ) ^ ((parameters.Lambda k : ℝ) / 10) *
            (∏ j ∈ Finset.Icc (k + 1) prior.1, parameters.epsilon ^
              (-((2 * (d - 1) * (parameters.Lambda j ^ 2 * parameters.A j) : ℕ) : ℤ))) *
            factor := by ring
      _ ≤ parameters.epsilon ^ rho := exponential
  rw [factorEq]
  unfold actualResidualPaymentBudget
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 1 prior.1, ENNReal.ofReal (parameters.epsilon ^ rho / L) :=
      Finset.sum_le_sum perTerm
    _ = ENNReal.ofReal ((Finset.Icc 1 prior.1).card * (parameters.epsilon ^ rho / L)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (parameters.epsilon ^ rho) := by
      apply ENNReal.ofReal_le_ofReal
      have card : ((Finset.Icc 1 prior.1).card : ℝ) ≤ (L : ℝ) := by
        have bound : (Finset.Icc 1 prior.1).card ≤ L := by
          rw [Nat.card_Icc]
          have := prior.2
          omega
        exact_mod_cast bound
      have powerNonneg : 0 ≤ parameters.epsilon ^ rho / L :=
        div_nonneg (Real.rpow_nonneg epsilonPositive.le _) LReal.le
      calc ((Finset.Icc 1 prior.1).card : ℝ) * (parameters.epsilon ^ rho / L)
          ≤ (L : ℝ) * (parameters.epsilon ^ rho / L) :=
            mul_le_mul_of_nonneg_right card powerNonneg
        _ = parameters.epsilon ^ rho := by field_simp

/-! ## The previous-residual layer mass, paid -/

/-- **The `Err((ℓ − 1)τ)` piece of the actual (3.20) source is paid by (3.19) and
(6.4).**  At fixed `d, L, Γ`, payment width `Δ < 1` and exponent `ρ`, below one threshold
fixed before the parameter block, the initial law, the Chapter 5 family and the roots,
twice the actual previous-residual layer mass of every prior sector is at most `ε^ρ`,
whenever (6.4) holds at the payment width at every positive layer. -/
theorem exists_pos_two_mul_actualPreviousResidualLayerMass_le_epsilonPower
    (d L Gamma : ℕ) (hd : 2 ≤ d) (paymentWidth : PositiveLayerWidth) (rho : ℝ)
    (paymentSmall : (paymentWidth.1 : ℝ) < 1) :
    ∃ epsilon0 : ℝ, 0 < epsilon0 ∧
      ∀ (parameters : Proposition325Parameters) (compatible : parameters.DimensionCompatible d),
        parameters.L = L → parameters.Gamma = Gamma → parameters.epsilon ≤ epsilon0 →
        ∀ (two : ∀ n, 1 ≤ n → n ≤ parameters.L → 2 ≤ parameters.Lambda n)
          (f0 : OneParticleProbabilityDensity d) (finite : ∀ point, f0 point ≠ ⊤)
          (convention : InitialLinkBoundaryConvention)
          (_family : ActualChapter5Family parameters hd two f0 finite compatible convention),
          (∀ (k : PositiveCumulantLayerIndex parameters.L) (p : ℕ),
            1 ≤ p → p ≤ parameters.A k.1 →
            (∫⁻ head : Boltzmann.Configuration d p, ENNReal.ofReal
              |actualConstructedFirstErrorFamily parameters hd two f0 k.1 p head|) ≤
              ENNReal.ofReal ((paymentWidth.1 : ℝ) ^ ((parameters.Lambda k.1 : ℝ) / 10))) →
          ∀ (s : ℕ) (prior : Fin parameters.L),
            2 * actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior ≤
              ENNReal.ofReal (parameters.epsilon ^ rho) := by
  obtain ⟨orbit0, orbitPositive, orbit⟩ :=
    exists_pos_two_mul_actualPreviousResidualLayerMass_le_familyMax d L Gamma hd
  obtain ⟨budget0, budgetPositive, budget⟩ :=
    exists_pos_equation320Factor_mul_paymentBudget_le d L hd paymentWidth rho paymentSmall
  refine ⟨min orbit0 budget0, lt_min orbitPositive budgetPositive, ?_⟩
  intro parameters compatible sameL sameGamma small two f0 finite convention family
    firstErrorBound s prior
  have orbitSmall : parameters.epsilon ≤ orbit0 := small.trans (min_le_left _ _)
  have budgetSmall : parameters.epsilon ≤ budget0 := small.trans (min_le_right _ _)
  calc
    2 * actualFullTruncationPreviousResidualLayerMass parameters hd two f0 s prior ≤
        parameters.equation320Factor d (nextLayer parameters prior) *
          ENNReal.ofReal (actualResidualFamilyL1Max (3 * parameters.Lambda (prior.1 + 1))
            (actualLayerResidualFamily parameters hd two f0 prior.1)) :=
      orbit parameters compatible sameL sameGamma orbitSmall two f0 s prior
    _ ≤ parameters.equation320Factor d (nextLayer parameters prior) *
          actualResidualPaymentBudget d parameters paymentWidth prior.1 :=
      mul_le_mul' le_rfl (ofReal_actualResidualFamilyL1Max_le_paymentBudget parameters hd two
        f0 finite compatible convention family paymentWidth firstErrorBound prior)
    _ ≤ ENNReal.ofReal (parameters.epsilon ^ rho) :=
      budget parameters compatible sameL budgetSmall prior

end
end Boltzmann.Estimates.Section6ActualFullTruncationPreviousResidualPayment
