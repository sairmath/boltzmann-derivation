module

public import Boltzmann.Estimates.Main

/-!
# Iterating the layer error

Page 62 begins by removing the error term of the cumulant expansion.  It does so
by applying equation (3.19) repeatedly and combining with the bound (6.4) on the
first error, which turns the one-step recursion into a closed sum.  This file
proves that iteration.

The content is a discrete Gronwall inequality and nothing more.  Proposition
3.25(3) gives `Err = Err^1 + Err^2` with `Err(0) = 0`, equation (3.19) bounds
`Err^2` at a layer by a factor times `Err` at the previous layer, and equation
(6.4) bounds `Err^1`.  Together these say

```text
E(0) = 0,    E(ell) <= a(ell) + c(ell) E(ell-1),
```

whose solution is `E(ell) <= sum over k of a(k) times the product of c(j) for j
above k`.  That is proved abstractly first, for arbitrary extended-nonnegative
sequences, and then instantiated.

Proving it abstractly is not a way of avoiding the specific quantities.  It is
that the specific quantities play no role: the argument uses only the recursion,
and stating it that way makes the closed form checkable independently of what
`a` and `c` are.

## A discrepancy in the source

Equation (3.19) on page 22 carries the exponent `-2(d-1) Lambda_ell^2 A_ell`,
while the display on page 62 that iterates it prints
`-(d-1) Lambda_{ell'}^2 A_{ell'}`, without the factor `2`.  The two do not
agree, and the abstract form does not have to choose: it takes the per-layer
factor as a parameter, and the instantiation below uses the factor from (3.19),
which is the estimate actually being iterated.  Nothing here asserts the page-62
display.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

/-! ## The abstract iteration -/

/-- **Iterating a one-step layer recursion.**

If `E` vanishes at zero and satisfies `E(ell) <= a(ell) + c(ell) E(ell-1)` up to
layer `L`, then `E(ell)` is bounded by the closed sum.

The bound `ell <= L` is carried because the recursion is only available on that
range. -/
theorem le_sum_prod_of_layer_recursion {E a c : ℕ → ℝ≥0∞} {L : ℕ}
    (h0 : E 0 = 0)
    (hrec : ∀ ell : ℕ, 1 ≤ ell → ell ≤ L →
      E ell ≤ a ell + c ell * E (ell - 1)) :
    ∀ ell : ℕ, ell ≤ L →
      E ell ≤ ∑ k ∈ Finset.Icc 1 ell,
        a k * ∏ j ∈ Finset.Icc (k + 1) ell, c j := by
  intro ell
  induction ell with
  | zero =>
      intro _
      simp [h0]
  | succ n ih =>
      intro hn
      have hnL : n ≤ L := Nat.le_of_succ_le hn
      have hstep := hrec (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) hn
      have hE : E ((n + 1) - 1) = E n := by simp
      rw [hE] at hstep
      have hmono : a (n + 1) + c (n + 1) * E n ≤
          a (n + 1) + c (n + 1) *
            ∑ k ∈ Finset.Icc 1 n, a k * ∏ j ∈ Finset.Icc (k + 1) n, c j := by
        gcongr
        exact ih hnL
      refine hstep.trans (hmono.trans ?_)
      have hsum : ∑ k ∈ Finset.Icc 1 (n + 1),
          a k * ∏ j ∈ Finset.Icc (k + 1) (n + 1), c j =
          (∑ k ∈ Finset.Icc 1 n,
            a k * ∏ j ∈ Finset.Icc (k + 1) n, c j) * c (n + 1) +
            a (n + 1) := by
        rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)),
          Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk1 : k + 1 ≤ n + 1 := Nat.succ_le_succ (Finset.mem_Icc.mp hk).2
          rw [Finset.prod_Icc_succ_top hk1, mul_assoc]
        · rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one]
      rw [hsum]
      exact le_of_eq (by ring)

/-! ## The layer error of Proposition 3.25 -/

variable {d : ℕ}

/-- The `L^1` norm of the total error at layer `ell`, for `s` particles. -/
def layerErrorNorm (ctx : MainEstimateContext d) (s ell : ℕ) : ℝ≥0∞ :=
  paperConfigurationL1Norm
    (ctx.data.totalError s (ctx.parameters.layerTime ell))

/-- The `L^1` norm of the first error at layer `ell`. -/
def layerErrorOneNorm (ctx : MainEstimateContext d) (s ell : ℕ) : ℝ≥0∞ :=
  paperConfigurationL1Norm
    (ctx.data.errorOne s (ctx.parameters.layerTime ell))

/-- Splitting the total error costs nothing beyond the triangle inequality.

Measurability is a hypothesis: the Proposition 3.25 data carries no measurability
of its error terms, so it cannot be derived here. -/
theorem layerErrorNorm_le_add {ctx : MainEstimateContext d} {s ell : ℕ}
    (hmeas : AEMeasurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (hsplit : ∀ z : PaperConfiguration d s,
      ctx.data.totalError s (ctx.parameters.layerTime ell) z =
        ctx.data.errorOne s (ctx.parameters.layerTime ell) z +
          ctx.data.errorTwo s (ctx.parameters.layerTime ell) z) :
    layerErrorNorm ctx s ell ≤
      layerErrorOneNorm ctx s ell +
        paperConfigurationL1Norm
          (ctx.data.errorTwo s (ctx.parameters.layerTime ell)) := by
  unfold layerErrorNorm layerErrorOneNorm paperConfigurationL1Norm
  rw [← lintegral_add_left' hmeas]
  refine lintegral_mono fun z ↦ ?_
  rw [hsplit z, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

/-! ## Instantiating at the source's estimates -/

/-- The equation-(3.19) amplification factor, indexed by natural numbers.

`Proposition325Parameters.equation319Factor` is indexed by the subtype of
positive layers; the iteration needs a plain sequence, and the two agree
wherever both are defined. -/
def layerFactor (ctx : MainEstimateContext d) (ell : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (ctx.parameters.epsilon ^
    (-((2 * (d - 1) * (ctx.parameters.Lambda ell) ^ 2 *
      ctx.parameters.A ell : ℕ) : ℤ)))

theorem layerFactor_eq (ctx : MainEstimateContext d)
    (ell : PositiveCumulantLayerIndex ctx.parameters.L) :
    layerFactor ctx ell.1 = ctx.parameters.equation319Factor d ell := rfl

/-- The time of layer zero is zero. -/
theorem layerTime_zero (ctx : MainEstimateContext d) :
    ctx.parameters.layerTime 0 = 0 := by
  simp [Proposition325Parameters.layerTime]

/-- **The one-step recursion**, assembled from the source's own statements.

The triangle inequality splits the total error, equation (3.19) bounds the
second piece by the previous layer, and what is left is the first piece. -/
theorem layerErrorNorm_recursion {ctx : MainEstimateContext d} {s : ℕ}
    (hmeas : ∀ ell : ℕ, AEMeasurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (h318 : Proposition325Equation318 ctx.data ctx.classes ctx.integrals)
    (h319 : Proposition325Equation319 ctx.data)
    (hs1 : 1 ≤ s) {ell : ℕ} (h1 : 1 ≤ ell) (hL : ell ≤ ctx.layerCount)
    (hsA : s ≤ ctx.parameters.A ell) :
    layerErrorNorm ctx s ell ≤
      layerErrorOneNorm ctx s ell +
        layerFactor ctx ell * layerErrorNorm ctx s (ell - 1) := by
  have hmem : ell ∈ Finset.Icc 1 ctx.parameters.L := Finset.mem_Icc.mpr ⟨h1, hL⟩
  have hstep := h319 ⟨ell, hmem⟩ s hs1 hsA
  refine (layerErrorNorm_le_add (hmeas ell) (h318.2.1 ⟨ell, hmem⟩ s hs1 hsA)).trans ?_
  gcongr
  exact hstep

/-- **The iterated layer error.**

The total error at any layer is bounded by the sum, over earlier layers, of the
first error there times the amplification accumulated since.

This is the closed form page 62 uses to discard the error term.  The per-layer
first-error bound (6.4) is not substituted here; doing so is a separate step,
and keeping the first errors symbolic makes the identity independent of that
estimate. -/
theorem layerErrorNorm_le_sum {ctx : MainEstimateContext d} {s : ℕ}
    (hmeas : ∀ ell : ℕ, AEMeasurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (h318 : Proposition325Equation318 ctx.data ctx.classes ctx.integrals)
    (h319 : Proposition325Equation319 ctx.data)
    (hs1 : 1 ≤ s)
    (hsA : ∀ ell : ℕ, ell ≤ ctx.layerCount → s ≤ ctx.parameters.A ell)
    (hs0 : s ≤ ctx.parameters.A 0)
    {ell : ℕ} (hL : ell ≤ ctx.layerCount) :
    layerErrorNorm ctx s ell ≤
      ∑ k ∈ Finset.Icc 1 ell,
        layerErrorOneNorm ctx s k *
          ∏ j ∈ Finset.Icc (k + 1) ell, layerFactor ctx j := by
  have h0 : layerErrorNorm ctx s 0 = 0 := by
    have hzero : ∀ z : PaperConfiguration d s,
        ENNReal.ofReal |ctx.data.totalError s
          (ctx.parameters.layerTime 0) z| = 0 := by
      intro z
      rw [layerTime_zero, h318.1 s hs1 hs0 z]
      simp
    unfold layerErrorNorm paperConfigurationL1Norm
    simp [hzero]
  refine le_sum_prod_of_layer_recursion (L := ctx.layerCount) h0 ?_ ell hL
  intro k hk1 hkL
  exact layerErrorNorm_recursion hmeas h318 h319 hs1 hk1 hkL (hsA k hkL)

end

end Boltzmann.Estimates
