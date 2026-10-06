module

public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integral--series interchange boundary for equation (5.38)

The passage from the fixed-complement identity to equation (5.38) requires
an interchange between a countable signed series and a configuration-space
integral.  This file isolates a sufficient analytic boundary for that step.

Every term is required to be Bochner integrable, and the series of its
integrated pointwise norms is required to be summable.  These hypotheses give
almost-everywhere absolute pointwise summability, integrability of the
pointwise `tsum`, summability of the term integrals, and the desired
integral--`tsum` identity.  Consequently neither side of the identity is
obtained from Lean's fallback value for a nonsummable series or from the
fallback value of the integral of a nonintegrable function.

This is a generic real-valued theorem on a sigma-finite measured space.  No
claim is made here that the physical terms in equation (5.17), or the
reindexed terms in equation (5.38), satisfy this boundary.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-! ## Explicit analytic boundary -/

/-- A sufficient `L1` boundary for interchanging a countable real-valued
series with an integral.  The sigma-finiteness assumption is exposed at the
typeclass boundary used by every theorem below. -/
structure Definition538IntegralTsumBoundary
    {X I : Type*} [MeasurableSpace X] [Countable I]
    (mu : Measure X) [SigmaFinite mu] (term : I → X → ℝ) : Prop where
  /-- Every term has a genuine Bochner integral. -/
  term_integrable : ∀ i, Integrable (term i) mu
  /-- The integrated pointwise norms give a convergent numerical series. -/
  integral_norm_summable :
    Summable fun i ↦ ∫ x, ‖term i x‖ ∂mu

namespace Definition538IntegralTsumBoundary

variable {X I : Type*} [MeasurableSpace X] [Countable I]
  {mu : Measure X} [SigmaFinite mu] {term : I → X → ℝ}

/-- The `L1` representative of one term in the analytic boundary. -/
private noncomputable def l1Term
    (boundary : Definition538IntegralTsumBoundary mu term)
    (i : I) : X →₁[mu] ℝ :=
  (boundary.term_integrable i).toL1 (term i)

private theorem norm_l1Term
    (boundary : Definition538IntegralTsumBoundary mu term) (i : I) :
    ‖boundary.l1Term i‖ = ∫ x, ‖term i x‖ ∂mu := by
  rw [l1Term, Integrable.norm_toL1]
  rw [integral_norm_eq_lintegral_enorm
    (boundary.term_integrable i).aestronglyMeasurable]
  simp only [edist_zero_right]

private theorem summable_norm_l1Term
    (boundary : Definition538IntegralTsumBoundary mu term) :
    Summable fun i ↦ ‖boundary.l1Term i‖ := by
  exact boundary.integral_norm_summable.congr fun i ↦
    (boundary.norm_l1Term i).symm

private theorem tsum_enorm_l1Term_ne_top
    (boundary : Definition538IntegralTsumBoundary mu term) :
    (∑' i, ‖boundary.l1Term i‖ₑ) ≠ ∞ :=
  tsum_enorm_ne_top_iff_summable_norm.mpr boundary.summable_norm_l1Term

private theorem ae_summable_norm_l1Term
    (boundary : Definition538IntegralTsumBoundary mu term) :
    ∀ᵐ x ∂mu, Summable fun i ↦ ‖boundary.l1Term i x‖ := by
  apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) (by simp)
    (fun i ↦ Lp.aestronglyMeasurable (boundary.l1Term i))
  simpa only [← Lp.enorm_def] using
    boundary.tsum_enorm_l1Term_ne_top

/-- The original terms, not merely chosen `L1` representatives, sum almost
everywhere to the coefficient function of their `L1` sum. -/
private theorem ae_hasSum_l1Term
    (boundary : Definition538IntegralTsumBoundary mu term) :
    ∀ᵐ x ∂mu, HasSum (fun i ↦ term i x)
      ((∑' i, boundary.l1Term i) x) := by
  have hL1 : ∀ᵐ x ∂mu, HasSum (fun i ↦ boundary.l1Term i x)
      ((∑' i, boundary.l1Term i) x) :=
    Lp.hasSum_coeFn_tsum boundary.tsum_enorm_l1Term_ne_top
  have hterm : ∀ᵐ x ∂mu, ∀ i, boundary.l1Term i x = term i x :=
    eventually_countable_forall.2 fun i ↦
      (boundary.term_integrable i).coeFn_toL1
  filter_upwards [hL1, hterm] with x hx hxi
  have hfun : (fun i ↦ boundary.l1Term i x) = fun i ↦ term i x :=
    funext hxi
  rw [hfun] at hx
  exact hx

/-! ## Consequences excluding fallback semantics -/

/-- The norm-majorant boundary implies absolute pointwise summability almost
everywhere. -/
theorem ae_summable_norm
    (boundary : Definition538IntegralTsumBoundary mu term) :
    ∀ᵐ x ∂mu, Summable fun i ↦ ‖term i x‖ := by
  have hterm : ∀ᵐ x ∂mu, ∀ i, boundary.l1Term i x = term i x :=
    eventually_countable_forall.2 fun i ↦
      (boundary.term_integrable i).coeFn_toL1
  filter_upwards [boundary.ae_summable_norm_l1Term, hterm] with x hx hxi
  have hfun : (fun i ↦ ‖boundary.l1Term i x‖) =
      fun i ↦ ‖term i x‖ := by
    funext i
    rw [hxi i]
  rw [hfun] at hx
  exact hx

/-- Absolute pointwise summability in particular gives a genuine signed
pointwise sum almost everywhere. -/
theorem ae_summable
    (boundary : Definition538IntegralTsumBoundary mu term) :
    ∀ᵐ x ∂mu, Summable fun i ↦ term i x := by
  filter_upwards [boundary.ae_summable_norm] with x hx
  exact hx.of_norm

/-- The literal pointwise `tsum` is Bochner integrable.  Thus its integral in
the interchange theorem below is not the zero value used for a
nonintegrable function. -/
theorem integrable_tsum
    (boundary : Definition538IntegralTsumBoundary mu term) :
    Integrable (fun x ↦ ∑' i, term i x) mu := by
  have heq :
      (⇑(∑' i, boundary.l1Term i) : X → ℝ) =ᵐ[mu]
        fun x ↦ ∑' i, term i x := by
    filter_upwards [boundary.ae_hasSum_l1Term] with x hx
    exact hx.tsum_eq.symm
  exact (L1.integrable_coeFn (∑' i, boundary.l1Term i)).congr heq

/-- The scalar series of term integrals is genuinely summable. -/
theorem summable_integral
    (boundary : Definition538IntegralTsumBoundary mu term) :
    Summable fun i ↦ ∫ x, term i x ∂mu := by
  exact boundary.integral_norm_summable.of_norm_bounded fun i ↦
    norm_integral_le_integral_norm (term i)

/-- The term integrals have the integral of the pointwise sum as their
genuine sum. -/
theorem hasSum_integral
    (boundary : Definition538IntegralTsumBoundary mu term) :
    HasSum (fun i ↦ ∫ x, term i x ∂mu)
      (∫ x, ∑' i, term i x ∂mu) :=
  hasSum_integral_of_summable_integral_norm
    boundary.term_integrable boundary.integral_norm_summable

/-- The rigorous integral--series interchange available at the remaining
analytic boundary of equation (5.38). -/
theorem integral_tsum_eq_tsum_integral
    (boundary : Definition538IntegralTsumBoundary mu term) :
    (∫ x, ∑' i, term i x ∂mu) =
      ∑' i, ∫ x, term i x ∂mu := by
  exact boundary.hasSum_integral.tsum_eq.symm

end Definition538IntegralTsumBoundary

end

end Boltzmann.HardSphere
