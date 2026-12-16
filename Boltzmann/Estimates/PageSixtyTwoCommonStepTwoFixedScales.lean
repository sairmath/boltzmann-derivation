module

public import Boltzmann.Estimates.PageSixtyTwoCommonStepTwoLogRate
public import Boltzmann.Estimates.PageSixtyTwoCommonStepTwoRate
public import Boltzmann.Estimates.Proposition325ExactRootFiberMainEstimateContextBoundary
public import Boltzmann.Estimates.Proposition325RepresentationNeutralMainEstimates
public import Boltzmann.Molecule.AssociatedTransport
public import Boltzmann.Molecule.CumulantFormula

/-!
# Original-parameter fixed-scale Step-2 threshold

## Source map and exact dependencies

Definition 1.6 and equation (1.32) fix a positive layer count, a positive
layer width, and the natural-valued sequences `A_ell` and `Lambda_ell`.
For fixed dimension `d`, layer count `L`, upper positive width
`0 < tauMax < 1`, and requested exponent `rho`, the exact recurrences make
every earlier scale a sufficiently high power of the terminal cap.  The
parameter field `A_terminal_spec` does not identify the natural cap verbatim
with the printed real quantity `|log epsilon|`; its consequences retain the
exact floor bounds
`A_L <= |log epsilon| < A_L + 1`.

Equations (3.18)--(3.19) on printed page 34 and equation (6.4) in Proposition
6.2 on printed page 61 yield the Step-2 logarithmic boundary consumed below.
The resulting positive epsilon threshold is chosen after `d`, `L`,
`tauMax`, and `rho`, but before the original parameter block, its actual
width, and its epsilon vary. The later block has compatible dimension,
exactly layer count `L`, actual positive width at most `tauMax`, and epsilon
at most the threshold. No context is assumed or constructed.

The proof retains the exact positive-layer carrier `Finset.Icc 1 L`, every
future carrier `Finset.Icc (k + 1) L`, the source power
`tau^(Lambda_k / 10)`, and the factor `2` in the equation-(3.19) exponent
`-2(d-1) Lambda_j^2 A_j`.  The shortened display in Step 2 on printed page
62 starts at layer zero and omits that factor; this module does not identify
it with the proved recursion.  The terminal layer, whose future carrier is
empty, remains a separate case exactly as in the source proof.

The bounded-width theorem keeps the assumptions `2 <= d`, `1 <= L`, and
`tauMax < 1`.  Its `rho : Real` is algebraically arbitrary; positivity is
a separate caller-side condition if the requested power is to be interpreted
as decay.  The exact-width theorem is only the forward specialization taking
the fixed width itself as the upper bound.

## Representation boundary and nonclaims

The original proof now quantifies directly over `Proposition325Parameters`;
its recurrence lemmas and polynomial-dominance argument occur only once.
The previous `MainEstimateCommonContext` endpoints retain their exact
statements as corollaries. No dependency payload, legacy context, enumeration,
Formulae package, or reverse representation is constructed, and no pointwise
fact is inferred from an aggregate closure.

Equation (1.33)'s qualitative symbols are not assigned numerical meanings.
The module does not choose `L`, `tauMax`, an actual width, a context, or the
Definition-1.6 scale package; prove `tau = t_fin / L`; derive the upper-width
condition; vary one fixed `tau` with epsilon; close Steps 3--5; combine
thresholds; construct a rate allocation; or prove a high-dimensional
remainder estimate, Proposition 5.18, a uniform-time statement, or Theorem 1.
The equation-(1.34) beta/theta declarations in `Definition16Sequences` do
not occur in this Step-2 proof and therefore are not imported.

The six lexical imports are the direct owners of the common logarithmic and
closure APIs, common context and `layerCount`, positive layer width, and
Proposition-3.25 parameter fields.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Filter Asymptotics Boltzmann.Molecule
open scoped BigOperators NNReal

noncomputable section

/-- A lower-degree real polynomial evaluated on natural numbers is eventually
bounded by any fixed positive multiple of a higher-degree monomial. -/
private theorem exists_nat_polynomial_dominance
    (c C D : ℝ) {p q : ℕ} (hc : 0 < c) (hqp : q < p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      D + C * (n : ℝ) ^ q ≤ c * (n : ℝ) ^ p := by
  have hp : 0 < p := Nat.zero_lt_of_lt hqp
  have hconst :
      (fun x : ℝ ↦ D) =o[atTop] (fun x : ℝ ↦ x ^ p) := by
    simpa using
      (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) hp).const_mul_left D
  have hpower :
      (fun x : ℝ ↦ C * x ^ q) =o[atTop] (fun x : ℝ ↦ x ^ p) :=
    (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) hqp).const_mul_left C
  have hbound : ∀ᶠ x : ℝ in atTop,
      ‖D + C * x ^ q‖ ≤ c * ‖x ^ p‖ :=
    (hconst.add hpower).bound hc
  have hnat : ∀ᶠ n : ℕ in atTop,
      ‖D + C * (n : ℝ) ^ q‖ ≤ c * ‖(n : ℝ) ^ p‖ :=
    tendsto_natCast_atTop_atTop.eventually hbound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hnat
  refine ⟨N, ?_⟩
  intro n hn
  calc
    D + C * (n : ℝ) ^ q ≤ ‖D + C * (n : ℝ) ^ q‖ :=
      Real.le_norm_self _
    _ ≤ c * ‖(n : ℝ) ^ p‖ := hN n hn
    _ = c * (n : ℝ) ^ p := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]

/-! ## Exact equation-(1.32) recurrence bridges -/

/-- Iterating the two exact equation-(1.32) recurrences expresses every
particle cap as a power of the terminal cap. -/
private theorem commonProposition325_A_eq_terminal_pow
    (parameters : Proposition325Parameters) {k : ℕ}
    (hk : k ≤ parameters.L) :
    parameters.A k =
      parameters.A parameters.L ^
        (((10 * parameters.scaleDimension) ^ 2) ^
          (parameters.L - k)) := by
  induction hk using Nat.decreasingInduction with
  | self => simp
  | of_succ k hk ih =>
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have hkL : k + 1 ≤ parameters.L := hk
      have hprevious : parameters.A k =
          parameters.Lambda (k + 1) ^
            (10 * parameters.scaleDimension) := by
        simpa using parameters.A_previous_eq (k + 1) hk1 hkL
      rw [hprevious]
      rw [parameters.Lambda_eq (k + 1) hkL, ih]
      have hsub : parameters.L - k =
          (parameters.L - (k + 1)) + 1 := by omega
      simp only [← pow_mul]
      rw [hsub]
      congr 1

/-- Substituting the exact `Lambda_k = A_k^(10d)` recurrence into the
terminal particle-cap formula gives the corresponding cluster-cap formula. -/
private theorem commonProposition325_Lambda_eq_terminal_pow
    (parameters : Proposition325Parameters) {k : ℕ}
    (hk : k ≤ parameters.L) :
    parameters.Lambda k =
      parameters.A parameters.L ^
        (((10 * parameters.scaleDimension) ^ 2) ^
            (parameters.L - k) *
          (10 * parameters.scaleDimension)) := by
  rw [parameters.Lambda_eq k hk,
    commonProposition325_A_eq_terminal_pow parameters hk, ← pow_mul]

/-- At fixed positive scale dimension the particle caps are nonincreasing in
the layer index, as an exact consequence of equation (1.32). -/
private theorem commonProposition325_A_antitone
    {d : ℕ} (parameters : Proposition325Parameters)
    (hd : parameters.DimensionCompatible d) (hdpos : 1 ≤ d)
    {i j : ℕ} (hij : i ≤ j) (hjL : j ≤ parameters.L) :
    parameters.A j ≤ parameters.A i := by
  have hiL : i ≤ parameters.L := hij.trans hjL
  rw [commonProposition325_A_eq_terminal_pow parameters hjL,
    commonProposition325_A_eq_terminal_pow parameters hiL]
  have hAL : 0 < parameters.A parameters.L :=
    parameters.A_positive parameters.L le_rfl
  have hscale : parameters.scaleDimension = d := hd
  have hbase : 0 < (10 * parameters.scaleDimension) ^ 2 := by
    rw [hscale]
    positivity
  apply Nat.pow_le_pow_right hAL
  apply Nat.pow_le_pow_right hbase
  omega

/-- For a nonterminal layer, the current cluster cap is exactly the
`(10 d)^3`-rd power of the next particle cap. -/
private theorem commonProposition325_Lambda_eq_next_A_pow_cube
    {d : ℕ} (parameters : Proposition325Parameters)
    (hd : parameters.DimensionCompatible d) {k : ℕ}
    (hk : k < parameters.L) :
    parameters.Lambda k =
      parameters.A (k + 1) ^ ((10 * d) ^ 3) := by
  have hkL : k ≤ parameters.L := hk.le
  have hk1L : k + 1 ≤ parameters.L := hk
  have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hprevious : parameters.A k =
      parameters.Lambda (k + 1) ^
        (10 * parameters.scaleDimension) := by
    simpa using parameters.A_previous_eq (k + 1) hk1 hk1L
  rw [parameters.Lambda_eq k hkL, hprevious,
    parameters.Lambda_eq (k + 1) hk1L]
  have hscale : parameters.scaleDimension = d := hd
  rw [hscale]
  simp only [← pow_mul]
  congr 1
  ring

/-! ## Monotonicity in the positive layer width -/

/-- If the actual positive width is bounded above by a fixed real width, the
fixed-width logarithmic comparison implies the exact Step-2 closure.  The
literal positive- and future-layer carriers and equation-(3.19) factor `2`
are unchanged. -/
private theorem parameterStepTwoClosureAtRate_of_log_width_le
    {d : ℕ} {parameters : Proposition325Parameters} {ell : ℕ}
    {rho tauMaxReal : ℝ}
    (hell : 1 ≤ ell) (htauMaxPos : 0 < tauMaxReal)
    (htauLe :
      (((parameters.tau.1 : NNReal) : ℝ)) ≤ tauMaxReal)
    (hlog : ∀ k ∈ Finset.Icc 1 ell,
      Real.log (ell : ℝ) +
          Real.log tauMaxReal *
            ((parameters.Lambda k : ℝ) / 10) +
          ∑ j ∈ Finset.Icc (k + 1) ell,
            Real.log parameters.epsilon *
              (-((2 * (d - 1) * (parameters.Lambda j) ^ 2 *
                parameters.A j : ℕ) : ℝ)) ≤
        Real.log parameters.epsilon * rho) :
    ParameterStepTwoClosureAtRate d parameters ell rho := by
  apply parameterStepTwoClosureAtRate_of_log hell
  intro k hk
  have htauActualPos :
      0 < (((parameters.tau.1 : NNReal) : ℝ)) :=
    parameters.tau.2
  have hlogTauLe :
      Real.log (((parameters.tau.1 : NNReal) : ℝ)) ≤
        Real.log tauMaxReal :=
    Real.strictMonoOn_log.monotoneOn htauActualPos htauMaxPos htauLe
  have hfactorNonneg :
      0 ≤ ((parameters.Lambda k : ℝ) / 10) := by positivity
  have htauTerm :
      Real.log (((parameters.tau.1 : NNReal) : ℝ)) *
          ((parameters.Lambda k : ℝ) / 10) ≤
        Real.log tauMaxReal *
          ((parameters.Lambda k : ℝ) / 10) :=
    mul_le_mul_of_nonneg_right hlogTauLe hfactorNonneg
  linarith [hlog k hk]

/-! ## Bounded-width across-epsilon endpoint -/

/-- The same original-parameter polynomial comparison, with a fixed numerical
payment width independent of the actual physical layer width. The threshold
is chosen before parameters and epsilon, and the full future loss retains
its equation-(3.19) factor 2. -/
theorem exists_pos_parameterStepTwoLogAtRate_fixedPaymentWidth
    (d L : ℕ) (paymentWidth : PositiveLayerWidth) (rho : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (hpaymentWidth_one : (((paymentWidth.1 : NNReal) : ℝ)) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.epsilon ≤ ε₀ →
        ∀ k ∈ Finset.Icc 1 L,
          Real.log (L : ℝ) +
              Real.log (((paymentWidth.1 : NNReal) : ℝ)) *
                ((parameters.Lambda k : ℝ) / 10) +
              ∑ j ∈ Finset.Icc (k + 1) L,
                Real.log parameters.epsilon *
                  (-((2 * (d - 1) * (parameters.Lambda j) ^ 2 *
                    parameters.A j : ℕ) : ℝ)) ≤
            Real.log parameters.epsilon * rho := by
  let tauReal : ℝ := (((paymentWidth.1 : NNReal) : ℝ))
  let scale : ℕ := 10 * d
  let leading : ℝ := -Real.log tauReal / 10
  let innerLoss : ℝ :=
    4 * ((d - 1 : ℕ) : ℝ) * (L : ℝ) + 2 * |rho|
  let terminalLoss : ℝ := 2 * |rho|
  have hdOne : 1 ≤ d := le_trans (by norm_num) hd
  have htau_pos : 0 < tauReal := paymentWidth.2
  have hlogtau : Real.log tauReal < 0 :=
    Real.log_neg htau_pos hpaymentWidth_one
  have hleading : 0 < leading := by
    dsimp [leading]
    exact div_pos (neg_pos.mpr hlogtau) (by norm_num)
  have hscale : 10 ≤ scale := by
    dsimp [scale]
    omega
  have hinnerGap : 2 * scale + 2 < scale ^ 3 := by
    have hlowSquare : 2 * scale + 2 < scale ^ 2 := by
      exact_mod_cast (show 2 * (scale : ℝ) + 2 < (scale : ℝ) ^ 2 by
        have hscaleReal : (10 : ℝ) ≤ scale := by exact_mod_cast hscale
        nlinarith [sq_nonneg ((scale : ℝ) - 2)])
    exact hlowSquare.trans_le
      (Nat.pow_le_pow_right (by omega : 0 < scale) (by omega : 2 ≤ 3))
  have hterminalGap : 1 < scale := lt_of_lt_of_le (by norm_num) hscale
  obtain ⟨Ninner, hNinner⟩ :=
    exists_nat_polynomial_dominance leading innerLoss (Real.log (L : ℝ))
      hleading hinnerGap
  obtain ⟨Nterminal, hNterminal⟩ :=
    exists_nat_polynomial_dominance leading terminalLoss (Real.log (L : ℝ))
      hleading hterminalGap
  let N : ℕ := max 1 (max Ninner Nterminal)
  let ε₀ : ℝ := Real.exp (-((N : ℝ) + 1))
  refine ⟨ε₀, Real.exp_pos _, ?_⟩
  intro parameters compatible hparametersL hepsilon
  have hscaleDimension : parameters.scaleDimension = d :=
    compatible
  have hlogEpsilonNeg : Real.log parameters.epsilon < 0 :=
    Real.log_neg parameters.epsilon_positive
      parameters.epsilon_lt_one
  have habsLog :
      |Real.log parameters.epsilon| =
        -Real.log parameters.epsilon :=
    abs_of_neg hlogEpsilonNeg
  have hlogEq :
      Real.log parameters.epsilon =
        -|Real.log parameters.epsilon| := by
    linarith
  have hlogRho :
      Real.log parameters.epsilon * rho =
        -|Real.log parameters.epsilon| * rho := by
    exact congrArg (fun x : ℝ ↦ x * rho) hlogEq
  have hlogMonotone := Real.strictMonoOn_log.monotoneOn
    parameters.epsilon_positive (Real.exp_pos _) hepsilon
  have hlogUpper :
      Real.log parameters.epsilon ≤ -((N : ℝ) + 1) := by
    simpa [ε₀] using hlogMonotone
  have hNLog :
      (N : ℝ) + 1 ≤ |Real.log parameters.epsilon| := by
    rw [habsLog]
    linarith
  have hcapStrict :
      |Real.log parameters.epsilon| <
        (parameters.A parameters.L : ℝ) + 1 := by
    simpa using parameters.log_lt_A_terminal_succ
  have hNcap : N ≤ parameters.A parameters.L := by
    apply Nat.le_of_lt
    exact_mod_cast (show (N : ℝ) <
      (parameters.A parameters.L : ℝ) by linarith)
  have hcapPos : 1 ≤ parameters.A parameters.L :=
    parameters.A_positive parameters.L le_rfl
  have hlogLeTwoCap :
      |Real.log parameters.epsilon| ≤
        2 * (parameters.A parameters.L : ℝ) := by
    have hcapPosReal : (1 : ℝ) ≤
        (parameters.A parameters.L : ℝ) := by exact_mod_cast hcapPos
    linarith
  intro k hk
  have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
  by_cases hkLast : k = L
  · subst k
    have hterminal := hNterminal (parameters.A parameters.L)
      ((le_max_right Ninner Nterminal).trans (le_max_right 1 _)
        |>.trans hNcap)
    have hrho :
        rho * |Real.log parameters.epsilon| ≤
          terminalLoss *
            (parameters.A parameters.L : ℝ) ^ 1 := by
      have hrhoAbs : rho * |Real.log parameters.epsilon| ≤
          |rho| * |Real.log parameters.epsilon| := by
        gcongr
        exact le_abs_self rho
      dsimp [terminalLoss]
      rw [pow_one]
      nlinarith [mul_le_mul_of_nonneg_left hlogLeTwoCap (abs_nonneg rho)]
    have hterminalCombined :
        Real.log (L : ℝ) +
            rho * |Real.log parameters.epsilon| ≤
          leading *
            (parameters.A parameters.L : ℝ) ^ scale := by
      linarith
    have hLambdaLast :
        (parameters.Lambda L : ℝ) =
          (parameters.A parameters.L : ℝ) ^ scale := by
      calc
        (parameters.Lambda L : ℝ) =
            (parameters.A L : ℝ) ^ scale := by
          rw [parameters.Lambda_eq L (by simp [hparametersL]),
            hscaleDimension]
          norm_cast
        _ = (parameters.A parameters.L : ℝ) ^ scale := by
          rw [hparametersL]
    rw [show Finset.Icc (L + 1) L = ∅ by
      exact Finset.Icc_eq_empty (by omega), Finset.sum_empty,
      hLambdaLast, hlogRho]
    dsimp [leading, tauReal, scale] at hterminalCombined ⊢
    linarith
  · have hkLt : k < L := lt_of_le_of_ne hkL hkLast
    let a : ℕ := parameters.A (k + 1)
    have hkNextL : k + 1 ≤ parameters.L := by
      rw [hparametersL]
      exact hkLt
    have hcapLeA : parameters.A parameters.L ≤ a := by
      exact commonProposition325_A_antitone parameters compatible hdOne
        hkNextL le_rfl
    have hNa : N ≤ a := hNcap.trans hcapLeA
    have haPos : 1 ≤ a :=
      parameters.A_positive (k + 1) hkNextL
    have hlogLeTwoA :
        |Real.log parameters.epsilon| ≤ 2 * (a : ℝ) := by
      exact hlogLeTwoCap.trans
        (by exact_mod_cast Nat.mul_le_mul_left 2 hcapLeA)
    have hinner := hNinner a
      ((le_max_left Ninner Nterminal).trans (le_max_right 1 _)
        |>.trans hNa)
    have hLambdaCurrent :
        (parameters.Lambda k : ℝ) = (a : ℝ) ^ (scale ^ 3) := by
      rw [commonProposition325_Lambda_eq_next_A_pow_cube parameters
        compatible (by simpa [hparametersL] using hkLt)]
      norm_cast
    have hfutureTerm : ∀ j ∈ Finset.Icc (k + 1) L,
        Real.log parameters.epsilon *
            (-((2 * (d - 1) * (parameters.Lambda j) ^ 2 *
              parameters.A j : ℕ) : ℝ)) ≤
          |Real.log parameters.epsilon| *
            (2 * ((d - 1 : ℕ) : ℝ) *
              (a : ℝ) ^ (2 * scale + 1)) := by
      intro j hj
      have hjBounds := Finset.mem_Icc.mp hj
      have hjLParameters : j ≤ parameters.L := by
        rw [hparametersL]
        exact hjBounds.2
      have hAj : parameters.A j ≤ a :=
        commonProposition325_A_antitone parameters compatible hdOne
          hjBounds.1 hjLParameters
      have hLambdaJ : parameters.Lambda j ≤ a ^ scale := by
        rw [parameters.Lambda_eq j hjLParameters, hscaleDimension]
        exact Nat.pow_le_pow_left hAj scale
      have hB :
          (2 * (d - 1) * (parameters.Lambda j) ^ 2 *
              parameters.A j : ℕ) ≤
            2 * (d - 1) * a ^ (2 * scale + 1) := by
        calc
          2 * (d - 1) * (parameters.Lambda j) ^ 2 *
                parameters.A j ≤
              2 * (d - 1) * (a ^ scale) ^ 2 * a := by gcongr
          _ = 2 * (d - 1) * a ^ (2 * scale + 1) := by
            have hpowMul : (a ^ scale) ^ 2 = a ^ (scale * 2) :=
              (pow_mul a scale 2).symm
            have hpowSucc : a ^ (scale * 2) * a =
                a ^ (scale * 2 + 1) := (pow_succ a (scale * 2)).symm
            rw [hpowMul]
            calc
              2 * (d - 1) * a ^ (scale * 2) * a =
                  2 * (d - 1) * (a ^ (scale * 2) * a) := by ring
              _ = 2 * (d - 1) * a ^ (scale * 2 + 1) := by rw [hpowSucc]
              _ = 2 * (d - 1) * a ^ (2 * scale + 1) := by
                congr 2
                omega
      rw [habsLog]
      have hBReal :
          ((2 * (d - 1) * (parameters.Lambda j) ^ 2 *
              parameters.A j : ℕ) : ℝ) ≤
            2 * ((d - 1 : ℕ) : ℝ) *
              (a : ℝ) ^ (2 * scale + 1) := by
        exact_mod_cast hB
      have hxNonneg : 0 ≤ -Real.log parameters.epsilon :=
        neg_nonneg.mpr hlogEpsilonNeg.le
      nlinarith [mul_le_mul_of_nonneg_left hBReal hxNonneg]
    have hfutureSum :
        ∑ j ∈ Finset.Icc (k + 1) L,
            Real.log parameters.epsilon *
              (-((2 * (d - 1) * (parameters.Lambda j) ^ 2 *
                parameters.A j : ℕ) : ℝ)) ≤
          4 * ((d - 1 : ℕ) : ℝ) * (L : ℝ) *
            (a : ℝ) ^ (2 * scale + 2) := by
      calc
        (∑ j ∈ Finset.Icc (k + 1) L,
            Real.log parameters.epsilon *
              (-((2 * (d - 1) * (parameters.Lambda j) ^ 2 *
                parameters.A j : ℕ) : ℝ))) ≤
            ∑ _j ∈ Finset.Icc (k + 1) L,
              |Real.log parameters.epsilon| *
                (2 * ((d - 1 : ℕ) : ℝ) *
                  (a : ℝ) ^ (2 * scale + 1)) :=
          Finset.sum_le_sum hfutureTerm
        _ ≤ (L : ℝ) *
              (|Real.log parameters.epsilon| *
                (2 * ((d - 1 : ℕ) : ℝ) *
                  (a : ℝ) ^ (2 * scale + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          simp [Nat.card_Icc]
        _ ≤ 4 * ((d - 1 : ℕ) : ℝ) * (L : ℝ) *
              (a : ℝ) ^ (2 * scale + 2) := by
          calc
            (L : ℝ) *
                (|Real.log parameters.epsilon| *
                  (2 * ((d - 1 : ℕ) : ℝ) *
                    (a : ℝ) ^ (2 * scale + 1))) ≤
                (L : ℝ) *
                  ((2 * (a : ℝ)) *
                    (2 * ((d - 1 : ℕ) : ℝ) *
                      (a : ℝ) ^ (2 * scale + 1))) := by gcongr
            _ = 4 * ((d - 1 : ℕ) : ℝ) * (L : ℝ) *
                  (a : ℝ) ^ (2 * scale + 2) := by
              rw [show 2 * scale + 2 = (2 * scale + 1) + 1 by omega,
                pow_succ]
              ring
    have hrho :
        rho * |Real.log parameters.epsilon| ≤
          2 * |rho| * (a : ℝ) ^ (2 * scale + 2) := by
      have hrhoAbs : rho * |Real.log parameters.epsilon| ≤
          |rho| * |Real.log parameters.epsilon| := by
        gcongr
        exact le_abs_self rho
      have haPower : (a : ℝ) ≤ (a : ℝ) ^ (2 * scale + 2) := by
        exact le_self_pow₀ (by exact_mod_cast haPos) (by omega)
      calc
        rho * |Real.log parameters.epsilon| ≤
            |rho| * |Real.log parameters.epsilon| := hrhoAbs
        _ ≤ |rho| * (2 * (a : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogLeTwoA (abs_nonneg rho)
        _ = 2 * |rho| * (a : ℝ) := by ring
        _ ≤ 2 * |rho| * (a : ℝ) ^ (2 * scale + 2) :=
          mul_le_mul_of_nonneg_left haPower
            (mul_nonneg (by norm_num) (abs_nonneg rho))
    have hcombined :
        Real.log (L : ℝ) +
            (∑ j ∈ Finset.Icc (k + 1) L,
              Real.log parameters.epsilon *
                (-((2 * (d - 1) * (parameters.Lambda j) ^ 2 *
                  parameters.A j : ℕ) : ℝ))) +
            rho * |Real.log parameters.epsilon| ≤
          leading * (a : ℝ) ^ (scale ^ 3) := by
      dsimp [innerLoss] at hinner
      linarith
    rw [hLambdaCurrent, hlogRho]
    dsimp [leading, tauReal] at hcombined ⊢
    ring_nf at hcombined ⊢
    linarith

/-- For fixed dimension, layer count, upper positive layer width below one,
and target rate, one positive epsilon threshold closes the exact Step-2 budget
for every compatible original parameter block with that layer count and
actual width at most the upper width. The threshold is chosen before the
parameter block and its epsilon vary. -/
theorem exists_pos_parameterStepTwoClosureAtRate_boundedWidth
    (d L : ℕ) (tauMax : PositiveLayerWidth) (rho : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htauMax_one : (((tauMax.1 : NNReal) : ℝ)) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L →
        (((parameters.tau.1 : NNReal) : ℝ)) ≤
          (((tauMax.1 : NNReal) : ℝ)) →
        parameters.epsilon ≤ ε₀ →
        ParameterStepTwoClosureAtRate d parameters L rho := by
  obtain ⟨ε₀, positive, logarithmic⟩ :=
    exists_pos_parameterStepTwoLogAtRate_fixedPaymentWidth
      d L tauMax rho hd hL htauMax_one
  refine ⟨ε₀, positive, ?_⟩
  intro parameters compatible layers width small
  exact parameterStepTwoClosureAtRate_of_log_width_le hL tauMax.2 width
    (logarithmic parameters compatible layers small)

/-- Fixing the actual width is the forward specialization of the
parameter-only bounded-width threshold. -/
theorem exists_pos_parameterStepTwoClosureAtRate_fixedScales
    (d L : ℕ) (tau : PositiveLayerWidth) (rho : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htau_one : (((tau.1 : NNReal) : ℝ)) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ parameters : Proposition325Parameters,
        parameters.DimensionCompatible d → parameters.L = L →
        parameters.tau = tau → parameters.epsilon ≤ ε₀ →
        ParameterStepTwoClosureAtRate d parameters L rho := by
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_parameterStepTwoClosureAtRate_boundedWidth
      d L tau rho hd hL htau_one
  refine ⟨ε₀, hε₀, ?_⟩
  intro parameters compatible sameL sameTau small
  exact hall parameters compatible sameL (by rw [sameTau]) small

/-- Compatibility with the original common-context bounded-width endpoint. -/
theorem exists_pos_commonStepTwoClosureAtRate_boundedWidth
    (d L : ℕ) (tauMax : PositiveLayerWidth) (rho : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htauMax_one : (((tauMax.1 : NNReal) : ℝ)) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateCommonContext d,
        ctx.layerCount = L →
        (((ctx.parameters.tau.1 : NNReal) : ℝ)) ≤
          (((tauMax.1 : NNReal) : ℝ)) →
        ctx.parameters.epsilon ≤ ε₀ →
        CommonStepTwoClosureAtRate ctx L rho := by
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_parameterStepTwoClosureAtRate_boundedWidth
      d L tauMax rho hd hL htauMax_one
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx sameL width small
  exact hall ctx.parameters ctx.dimension_compatible sameL width small

/-- Compatibility with the original common-context fixed-width endpoint. -/
theorem exists_pos_commonStepTwoClosureAtRate_fixedScales
    (d L : ℕ) (tau : PositiveLayerWidth) (rho : ℝ)
    (hd : 2 ≤ d) (hL : 1 ≤ L)
    (htau_one : (((tau.1 : NNReal) : ℝ)) < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ctx : MainEstimateCommonContext d,
        ctx.layerCount = L → ctx.parameters.tau = tau →
        ctx.parameters.epsilon ≤ ε₀ →
        CommonStepTwoClosureAtRate ctx L rho := by
  obtain ⟨ε₀, hε₀, hall⟩ :=
    exists_pos_parameterStepTwoClosureAtRate_fixedScales
      d L tau rho hd hL htau_one
  refine ⟨ε₀, hε₀, ?_⟩
  intro ctx sameL sameTau small
  exact hall ctx.parameters ctx.dimension_compatible sameL sameTau small

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.exists_pos_commonStepTwoClosureAtRate_boundedWidth
#print axioms Boltzmann.Estimates.exists_pos_commonStepTwoClosureAtRate_fixedScales
