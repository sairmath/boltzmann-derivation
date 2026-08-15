import Boltzmann.Estimates.BolToL1
import Boltzmann.Estimates.LayerErrorIteration
import Boltzmann.Estimates.TensorDifference

/-!
# Steps of the page-62 assembly

The proof of Theorem 1 from Propositions 6.1-6.3 runs in five steps.  This file
carries out the ones that are quantitative in the source, and states precisely
what the others need.

## The five steps

1. Replace the correlation function by its truncation, at a cost bounded by
   (6.5).  Proved below.
2. Discard the error term of the cumulant expansion, using the iteration of
   (3.19).  The closed form with the first-error bound substituted is proved
   below; the source's conclusion that it is *negligible* is not.
3. Replace the approximation by the solution inside the tensor product.  The
   two ingredients exist -- the tensor-product comparison and the bound of the
   `L^1` norm by the `Bol` norm -- but assembling them needs an `L^1` bound on
   the approximation itself, which the source gets from mass conservation.
4. Discard the terms with nonempty `H`, using (6.3) and `s <= |log eps|`.  Not
   done.
5. The excluded-overlap error.  Already complete, with an explicit constant.

## What is qualitative in the source

Steps 2 and 4 end with judgements, not inequalities.  Page 62 says the error
term "is negligible thanks to our choice of the sequences", and that the
nonempty-`H` terms "are also negligible in `L^1`", and it writes the accumulated
errors as `O_{L^1}(eps^theta)`.  No constant or threshold is printed for any of
them; the justification offered is the parameter relations of (1.33).

So the closed forms are proved here and the judgements are not.  Turning a
judgement into a theorem would mean choosing a threshold the source does not
give, and no threshold has been invented.
-/

namespace Boltzmann.Estimates

open MeasureTheory Boltzmann.Molecule
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-! ## Step 1: truncating the correlation function -/

/-- The `L^1` distance between the correlation function at the final time and
its truncation. -/
def correlationTruncationGap (ctx : MainEstimateContext d) (s : ℕ) : ℝ≥0∞ :=
  paperConfigurationL1Norm fun z ↦
    ctx.data.correlation s ctx.parameters.finalTime z -
      ctx.data.truncatedCorrelation s ctx.parameters.finalTime z

/-- **Step 1.**  The truncation changes the correlation function by at most
`eps^{3^{-d-2}}` in `L^1`.

This is equation (3.14) read as a difference and then bounded by (6.5).  Both
are quantitative in the source, so this step is proved outright. -/
theorem correlationTruncationGap_le {ctx : MainEstimateContext d} {s : ℕ}
    (h314 : Proposition325Equation314 ctx.data)
    (h63 : Proposition63Bounds ctx) (hs1 : 1 ≤ s)
    (hsA : s ≤ ctx.parameters.A ctx.layerCount) :
    correlationTruncationGap ctx s ≤
      ENNReal.ofReal
        (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) := by
  have hpt : ∀ z : PaperConfiguration d s,
      ctx.data.correlation s ctx.parameters.finalTime z -
          ctx.data.truncatedCorrelation s ctx.parameters.finalTime z =
        ctx.data.truncationError s z := by
    intro z
    rw [h314 s hs1 hsA z]
    ring
  have heq : correlationTruncationGap ctx s =
      paperConfigurationL1Norm (ctx.data.truncationError s) := by
    unfold correlationTruncationGap
    simp only [hpt]
  rw [heq]
  exact h63 s hs1 hsA

/-! ## Step 2: the error term, with the first-error bound substituted -/

/-- **Step 2, quantitatively.**

The iterated bound on the layer error, with equation (6.4) substituted for the
first error at each layer.

This is as far as the source's arithmetic goes.  What page 62 does next is judge
the right-hand side negligible, which it justifies by the parameter relations of
(1.33) without printing a constant; that judgement is not proved here and no
threshold has been supplied for it. -/
theorem layerErrorNorm_le_sum_tau {ctx : MainEstimateContext d} {s : ℕ}
    (hmeas : ∀ ell : ℕ, AEMeasurable (fun z : PaperConfiguration d s ↦
      ENNReal.ofReal
        |ctx.data.errorOne s (ctx.parameters.layerTime ell) z|) volume)
    (h318 : Proposition325Equation318 ctx.data ctx.classes ctx.integrals)
    (h319 : Proposition325Equation319 ctx.data)
    (h61 : Proposition61Bounds ctx) (h62 : Proposition62Bounds ctx)
    (hs1 : 1 ≤ s)
    (hsA : ∀ ell : ℕ, ell ≤ ctx.layerCount → s ≤ ctx.parameters.A ell)
    (hs0 : s ≤ ctx.parameters.A 0)
    {ell : ℕ} (hL : ell ≤ ctx.layerCount) :
    layerErrorNorm ctx s ell ≤
      ∑ k ∈ Finset.Icc 1 ell,
        ENNReal.ofReal
            (((ctx.parameters.tau.1 : NNReal) : ℝ) ^
              ((ctx.parameters.Lambda k : ℝ) / 10)) *
          ∏ j ∈ Finset.Icc (k + 1) ell, layerFactor ctx j := by
  refine (layerErrorNorm_le_sum hmeas h318 h319 hs1 hsA hs0 hL).trans ?_
  refine Finset.sum_le_sum fun k hk ↦ ?_
  obtain ⟨hk1, hkl⟩ := Finset.mem_Icc.mp hk
  have hkL : k ≤ ctx.layerCount := hkl.trans hL
  have hbound :=
    (Proposition62Bounds.of_proposition61 h61 h62 hk1 hkL).2 s hs1 (hsA k hkL)
  gcongr
  exact hbound

end

end Boltzmann.Estimates
