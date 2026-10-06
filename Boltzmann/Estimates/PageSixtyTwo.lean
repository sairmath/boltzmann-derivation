module

public import Boltzmann.Estimates.BolToL1
public import Boltzmann.Estimates.LayerErrorIteration
public import Boltzmann.Estimates.TensorDifference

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
3. Replace the approximation by the solution inside the tensor product.  Proved
   below, with every constant written out.  The mass of the solution is a
   hypothesis; see `lintegral_abs_fA_le` for why it is not derived.
4. Discard the terms with nonempty `H`, using (6.3) and `s <= |log eps|`.  Each
   summand of (3.15) is factored below into the cumulant's `L^1` norm times a
   power of the approximation's mass, and the sum is bounded by the sum of those.
   Judging the nonempty-`H` total negligible is not done; that judgement is of
   the kind the source does not quantify.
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

Step 3 has the same shape but is better off: its arithmetic is complete, and
what the source adds is only the judgement that the resulting bound is
`O_{L^1}(eps^theta)`.
-/

@[expose] public section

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

/-! ## Step 3: replacing the approximation by the solution -/

/-- The `L^1` norm of a real-valued density is bounded by its signed `Bol`
norm.

This is the extended-nonnegative bound of `lintegral_le_bolNorm` read at
`|h|`, which is what the signed `Bol` norm of equation (1.15) integrates. -/
theorem lintegral_ofReal_abs_le_bolNormReal {beta : ℝ}
    (hcov : LatticeBallsCover d) (h : Boltzmann.PhasePoint d → ℝ) :
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal |h z| ∂volume) ≤
      volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
        (gaussianMass beta d * Boltzmann.Kinetic.bolNormReal beta h) :=
  lintegral_le_bolNorm hcov _

/-- The remainder of equation (6.1) is small in `L^1`.

Equation (6.2) bounds it in `Bol_{beta_ell}`, and the previous lemma converts
that to `L^1`.  The conversion needs the covering hypothesis of equation
(1.15), which is where it enters this chain. -/
theorem lintegral_abs_proposition61Remainder_le
    {ctx : MainEstimateContext d} {ell : ℕ}
    (hcov : LatticeBallsCover d) (h61 : Proposition61At ctx ell) :
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |ctx.proposition61Remainder ell z| ∂volume) ≤
      volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
        (gaussianMass (ctx.weight ell) d *
          ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell)) := by
  refine (lintegral_ofReal_abs_le_bolNormReal (beta := ctx.weight ell) hcov
    _).trans ?_
  gcongr
  exact h61.2

/-- The approximation and the solution differ in `L^1` by their canonical
remainder. This reads the preceding bound through its definition. -/
theorem lintegral_abs_fA_sub_solution_le {ctx : MainEstimateContext d}
    {ell : ℕ} (hcov : LatticeBallsCover d) (h61 : Proposition61At ctx ell) :
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |ctx.data.fA (ctx.parameters.layerTime ell) z -
            (ctx.solution (ctx.time ell) z).toReal| ∂volume) ≤
      volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
        (gaussianMass (ctx.weight ell) d *
          ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell)) := by
  have hpt : ∀ z : Boltzmann.PhasePoint d,
      ctx.data.fA (ctx.parameters.layerTime ell) z -
          (ctx.solution (ctx.time ell) z).toReal =
        ctx.proposition61Remainder ell z := by
    intro z
    rfl
  simp only [hpt]
  exact lintegral_abs_proposition61Remainder_le hcov h61

/-- **The `L^1` bound on the approximation.**

The approximation has mass at most that of the solution plus the remainder,
which is the source's `‖f^A(t_fin)‖_{L^1} <= 1 + eps^theta` with the constant
written out.

The mass of the solution is a hypothesis, and it is now dischargeable.
`Boltzmann.HardSphere.mildBoltzmannSolution_totalMass` gives exactly this
equality for a solution carrying a mild-solution witness with unit initial mass,
which is Theorem 1's `int f_0 = 1` together with conservation along the
Boltzmann equation.

It stays a hypothesis here rather than becoming a field of the context.  Adding
the witness to `MainEstimateContext` would strengthen every statement that
mentions the context, including those that do not need it; leaving it to the
caller keeps this theorem applicable to a solution however its mass is known. -/
theorem lintegral_abs_fA_le {ctx : MainEstimateContext d} {ell : ℕ}
    (hcov : LatticeBallsCover d) (h61 : Proposition61At ctx ell)
    (hfin : ∀ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ell) z ≠ ⊤)
    (hmeasSol : AEMeasurable (ctx.solution (ctx.time ell)) volume)
    {mass : ℝ≥0∞}
    (hmass : (∫⁻ z : Boltzmann.PhasePoint d,
      ctx.solution (ctx.time ell) z ∂volume) ≤ mass) :
    (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |ctx.data.fA (ctx.parameters.layerTime ell) z| ∂volume) ≤
      mass +
        volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell)) := by
  have hpt : ∀ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal |ctx.data.fA (ctx.parameters.layerTime ell) z| ≤
        ctx.solution (ctx.time ell) z +
          ENNReal.ofReal
            |ctx.proposition61Remainder ell z| := by
    intro z
    have habs : |ctx.data.fA (ctx.parameters.layerTime ell) z| ≤
        (ctx.solution (ctx.time ell) z).toReal +
          |ctx.proposition61Remainder ell z| := by
      rw [h61.1 z]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
    refine (ENNReal.ofReal_le_ofReal habs).trans ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _),
      ENNReal.ofReal_toReal (hfin z)]
  calc (∫⁻ z : Boltzmann.PhasePoint d,
        ENNReal.ofReal
          |ctx.data.fA (ctx.parameters.layerTime ell) z| ∂volume)
      ≤ ∫⁻ z : Boltzmann.PhasePoint d,
          (ctx.solution (ctx.time ell) z +
            ENNReal.ofReal
              |ctx.proposition61Remainder ell z|) ∂volume :=
        lintegral_mono hpt
    _ = (∫⁻ z : Boltzmann.PhasePoint d,
          ctx.solution (ctx.time ell) z ∂volume) +
          ∫⁻ z : Boltzmann.PhasePoint d,
            ENNReal.ofReal
              |ctx.proposition61Remainder ell z| ∂volume :=
        lintegral_add_left' hmeasSol _
    _ ≤ mass +
          volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
            (gaussianMass (ctx.weight ell) d *
              ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell)) :=
        add_le_add hmass (lintegral_abs_proposition61Remainder_le hcov h61)

/-- **Step 3, quantitatively.**

The tensor powers of the approximation and of the solution differ in `L^1` by at
most `(s+1)` times the mass bound to the `s` times the one-particle difference,
and the one-particle difference is controlled by equation (6.2).

This is the source's replacement of `f^A` by `f` inside the tensor product, with
every constant written out.  What the source then says -- that the resulting
error is `O_{L^1}(eps^theta)` -- is a judgement about the size of the right-hand
side, and is not made here. -/
theorem tensorPowerGap_le {ctx : MainEstimateContext d} {ell s : ℕ}
    (hcov : LatticeBallsCover d) (h61 : Proposition61At ctx ell)
    (hmeasFA : Measurable (ctx.data.fA (ctx.parameters.layerTime ell)))
    (hmeasSolReal : Measurable fun z : Boltzmann.PhasePoint d ↦
      (ctx.solution (ctx.time ell) z).toReal)
    {M : ℝ≥0∞}
    (hfAM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |ctx.data.fA (ctx.parameters.layerTime ell) z| ∂volume) ≤ M)
    (hsolM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |(ctx.solution (ctx.time ell) z).toReal| ∂volume) ≤ M) :
    (∫⁻ z : Boltzmann.Configuration d (s + 1),
        ENNReal.ofReal
          |(∏ p, ctx.data.fA (ctx.parameters.layerTime ell) (z p)) -
            ∏ p, (ctx.solution (ctx.time ell) (z p)).toReal| ∂volume) ≤
      (s + 1 : ℕ) * M ^ s *
        (volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell))) := by
  refine (lintegral_prod_sub_le hmeasFA hmeasSolReal hfAM hsolM s).trans ?_
  gcongr
  exact lintegral_abs_fA_sub_solution_le hcov h61

/-- **Coordinate form of the quantitative Step-3 lemma.**

For every positive particle number `s`, the empty-complement tensor of the
approximation and that of the solution satisfy the same exact bound as the
zero-based tensor products.  The coefficient is `s * M^(s-1)`, obtained by
writing `s = n+1`; no coordinate-dependent normalization is introduced. -/
theorem paperConfigurationTensorPowerGap_le {d : ℕ}
    {ctx : MainEstimateContext d} {ell s : ℕ} (hs : 1 ≤ s)
    (hcov : LatticeBallsCover d) (h61 : Proposition61At ctx ell)
    (hmeasFA : Measurable (ctx.data.fA (ctx.parameters.layerTime ell)))
    (hmeasSolReal : Measurable fun z : Boltzmann.PhasePoint d ↦
      (ctx.solution (ctx.time ell) z).toReal)
    {M : ℝ≥0∞}
    (hfAM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal
        |ctx.data.fA (ctx.parameters.layerTime ell) z| ∂volume) ≤ M)
    (hsolM : (∫⁻ z : Boltzmann.PhasePoint d,
      ENNReal.ofReal |(ctx.solution (ctx.time ell) z).toReal| ∂volume) ≤ M) :
    paperConfigurationL1Norm
        (fun z : PaperConfiguration d s ↦
          oneParticleTensorComplement
              (ctx.data.fA (ctx.parameters.layerTime ell)) ∅ z -
            oneParticleTensorComplement
              (fun w ↦ (ctx.solution (ctx.time ell) w).toReal) ∅ z) ≤
      (s : ℕ) * M ^ (s - 1) *
        (volume (Metric.closedBall (0 : Boltzmann.Position d) (Real.sqrt (d : ℝ))) *
          (gaussianMass (ctx.weight ell) d *
            ENNReal.ofReal (ctx.parameters.epsilon ^ ctx.exponent ell))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [paperConfigurationL1Norm_emptyTensor_sub_emptyTensor_eq_configuration]
  simpa [Nat.succ_eq_add_one] using
    (tensorPowerGap_le (ctx := ctx) (ell := ell) (s := n) hcov h61
      hmeasFA hmeasSolReal hfAM hsolM)

/-! ## Step 4: the terms with nonempty `H` -/

/-- The labels of `H` seen inside `[s]`, matched with `H` itself.

Equation (3.15) indexes the cumulant by `H` directly, while splitting the
configuration integral produces the subtype of paper labels lying in `H`.  The
two carry the same information, and this is the identification. -/
def paperLabelSubtypeEquiv {s : ℕ} (H : PaperLabelSubset s) :
    {label : PaperParticleLabel s // label.1 ∈ H.1} ≃ {n : ℕ // n ∈ H.1} where
  toFun x := ⟨x.1.1, x.2⟩
  invFun n := ⟨⟨n.1, (Finset.mem_powerset.mp H.2) n.2⟩, n.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reading a configuration on the `H`-labels of `[s]` as one on `H`. -/
def labelSubtypeCongr {d s : ℕ} (H : PaperLabelSubset s) :
    ({label : PaperParticleLabel s // label.1 ∈ H.1} →
        Boltzmann.PhasePoint d) ≃ᵐ LabelConfiguration d H.1 :=
  MeasurableEquiv.arrowCongr' (paperLabelSubtypeEquiv H)
    (MeasurableEquiv.refl (Boltzmann.PhasePoint d))

theorem measurePreserving_labelSubtypeCongr {d s : ℕ}
    (H : PaperLabelSubset s) :
    MeasurePreserving (labelSubtypeCongr (d := d) H) volume volume :=
  volume_preserving_arrowCongr' (paperLabelSubtypeEquiv H)
    (MeasurableEquiv.refl _) (MeasurePreserving.id _)

/-- Restricting a configuration to `H` is the identification applied to the
split coordinates. -/
theorem labelSubtypeCongr_apply {d s : ℕ} (H : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    labelSubtypeCongr (d := d) H
        (fun k : {label : PaperParticleLabel s // label.1 ∈ H.1} ↦ z k.1) =
      restrictPaperConfiguration H z := rfl

/-- The tensor factor of (3.15) is the product over the complementary
labels. -/
theorem oneParticleTensorComplement_eq_prod {d s : ℕ}
    (f : Boltzmann.PhasePoint d → ℝ) (H : PaperLabelSubset s)
    (z : PaperConfiguration d s) :
    oneParticleTensorComplement f H.1 z =
      ∏ k : {label : PaperParticleLabel s // label.1 ∉ H.1}, f (z k.1) := by
  classical
  rw [oneParticleTensorComplement,
    ← Fintype.prod_subtype_mul_prod_subtype (fun label : PaperParticleLabel s ↦
      label.1 ∈ H.1) (fun label ↦ if label.1 ∈ H.1 then 1 else f (z label))]
  have h1 : (∏ i : {x : PaperParticleLabel s // x.1 ∈ H.1},
      (if i.1.1 ∈ H.1 then (1 : ℝ) else f (z i.1))) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [i.2]
  have h2 : (∏ i : {x : PaperParticleLabel s // x.1 ∉ H.1},
      (if i.1.1 ∈ H.1 then (1 : ℝ) else f (z i.1))) =
      ∏ k : {label : PaperParticleLabel s // label.1 ∉ H.1}, f (z k.1) :=
    Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
  rw [h1, h2, one_mul]

/-- **Step 4, one summand.**

For a single `H`, the `L^1` norm of the term in (3.15) is the `L^1` norm of the
cumulant times the mass of the approximation to the power of the number of
complementary labels.

Summing this over the nonempty `H` and judging the total negligible is the rest
of step 4; the judgement is the same kind the source does not quantify, and it
is not made here. -/
theorem lintegral_cumulantTerm_eq {d s : ℕ} (H : PaperLabelSubset s)
    {f : Boltzmann.PhasePoint d → ℝ} (hf : Measurable f)
    {E : LabelConfiguration d H.1 → ℝ} (hE : Measurable E) :
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |oneParticleTensorComplement f H.1 z *
            E (restrictPaperConfiguration H z)| ∂volume) =
      (∫⁻ y : LabelConfiguration d H.1,
          ENNReal.ofReal |E y| ∂volume) *
        (∫⁻ w : Boltzmann.PhasePoint d,
            ENNReal.ofReal |f w| ∂volume) ^
          Fintype.card {label : PaperParticleLabel s // label.1 ∉ H.1} := by
  classical
  have hpt : ∀ z : PaperConfiguration d s,
      ENNReal.ofReal
          |oneParticleTensorComplement f H.1 z *
            E (restrictPaperConfiguration H z)| =
        ENNReal.ofReal
            |E (labelSubtypeCongr (d := d) H
              (fun k : {label : PaperParticleLabel s // label.1 ∈ H.1} ↦
                z k.1))| *
          ∏ k : {label : PaperParticleLabel s // label.1 ∉ H.1},
            ENNReal.ofReal |f (z k.1)| := by
    intro z
    rw [labelSubtypeCongr_apply, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg _), mul_comm,
      oneParticleTensorComplement_eq_prod, Finset.abs_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [hpt]
  rw [lintegral_split_prod_mul
    (fun label : PaperParticleLabel s ↦ label.1 ∈ H.1)
    (F := fun y ↦ ENNReal.ofReal |E (labelSubtypeCongr (d := d) H y)|)
    (hE.comp (labelSubtypeCongr H).measurable).abs.ennreal_ofReal
    hf.abs.ennreal_ofReal]
  congr 1
  exact (measurePreserving_labelSubtypeCongr H).lintegral_comp
    hE.abs.ennreal_ofReal

/-! ## Step 4: summing over the subsets -/

/-- The `L^1` norm of a finite sum is at most the sum of the norms. -/
theorem lintegral_ofReal_abs_sum_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {ι : Type*} (t : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ i ∈ t, Measurable (g i)) :
    (∫⁻ z, ENNReal.ofReal |∑ i ∈ t, g i z| ∂μ) ≤
      ∑ i ∈ t, ∫⁻ z, ENNReal.ofReal |g i z| ∂μ := by
  calc (∫⁻ z, ENNReal.ofReal |∑ i ∈ t, g i z| ∂μ)
      ≤ ∫⁻ z, ∑ i ∈ t, ENNReal.ofReal |g i z| ∂μ := by
        refine lintegral_mono fun z ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg _]
        exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ t, ∫⁻ z, ENNReal.ofReal |g i z| ∂μ :=
        lintegral_finsetSum t fun i hi ↦ (hg i hi).abs.ennreal_ofReal

theorem measurable_oneParticleTensorComplement {d s : ℕ}
    {f : Boltzmann.PhasePoint d → ℝ} (hf : Measurable f) (H : Finset ℕ) :
    Measurable (oneParticleTensorComplement (d := d) (s := s) f H) := by
  classical
  unfold oneParticleTensorComplement
  refine Finset.measurable_prod _ fun label _ ↦ ?_
  by_cases h : label.1 ∈ H
  · simp only [h, if_true]
    exact measurable_const
  · simp only [h, if_false]
    exact hf.comp (measurable_pi_apply label)

theorem measurable_restrictPaperConfiguration {d s : ℕ}
    (H : PaperLabelSubset s) :
    Measurable (restrictPaperConfiguration (d := d) H) :=
  measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _

/-- **Step 4, summed.**

The `L^1` norm of the cumulant expansion's main sum is at most the sum, over
subsets `H`, of the cumulant's `L^1` norm times a power of the approximation's
mass.

Each summand is an equality by the factorization; only the triangle inequality
across the sum loses anything.  The `H = ∅` term is included: it is the main
term `(f^A)^{⊗[s]}`, whose cumulant factor the source normalizes to one, and
separating it is part of what the next step does rather than of this bound.

What page 62 does after this is drop the nonempty-`H` terms as negligible, using
(6.3) and `s <= |log eps|`.  That is a judgement the source does not quantify
and it is not made here. -/
theorem lintegral_cumulantSum_le {ctx : MainEstimateContext d} {ell s : ℕ}
    (hfA : Measurable (ctx.data.fA (ctx.parameters.layerTime ell)))
    (hE : ∀ H : PaperLabelSubset s,
      Measurable (ctx.data.cumulant H.1 (ctx.parameters.layerTime ell))) :
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |∑ H : PaperLabelSubset s,
            oneParticleTensorComplement
                (ctx.data.fA (ctx.parameters.layerTime ell)) H.1 z *
              ctx.data.cumulant H.1 (ctx.parameters.layerTime ell)
                (restrictPaperConfiguration H z)| ∂volume) ≤
      ∑ H : PaperLabelSubset s,
        (∫⁻ y : LabelConfiguration d H.1,
            ENNReal.ofReal
              |ctx.data.cumulant H.1 (ctx.parameters.layerTime ell) y|
            ∂volume) *
          (∫⁻ w : Boltzmann.PhasePoint d,
              ENNReal.ofReal
                |ctx.data.fA (ctx.parameters.layerTime ell) w| ∂volume) ^
            Fintype.card
              {label : PaperParticleLabel s // label.1 ∉ H.1} := by
  refine le_trans (lintegral_ofReal_abs_sum_le Finset.univ _ fun H _ ↦ ?_) ?_
  · exact (measurable_oneParticleTensorComplement hfA H.1).mul
      ((hE H).comp (measurable_restrictPaperConfiguration H))
  · refine le_of_eq (Finset.sum_congr rfl fun H _ ↦ ?_)
    exact lintegral_cumulantTerm_eq H hfA (hE H)

/-! ## Separating the empty cumulant -/

/-- The canonical empty member of the paper subset carrier. -/
private def emptyPaperLabelSubset (s : ℕ) : PaperLabelSubset s :=
  ⟨∅, by simp [paperParticleLabelSet]⟩

@[simp] private theorem emptyPaperLabelSubset_val (s : ℕ) :
    (emptyPaperLabelSubset s).1 = ∅ := rfl

private theorem paperLabelSubset_ne_empty_iff_nonempty
    {s : ℕ} (H : PaperLabelSubset s) :
    H ≠ emptyPaperLabelSubset s ↔ H.1.Nonempty := by
  constructor
  · intro hne
    rw [Finset.nonempty_iff_ne_empty]
    intro hval
    apply hne
    apply Subtype.ext
    simpa using hval
  · intro hnonempty hEq
    apply (Finset.nonempty_iff_ne_empty.mp hnonempty)
    simpa using congrArg Subtype.val hEq

private theorem erase_emptyPaperLabelSubset_eq_filter_nonempty (s : ℕ) :
    Finset.univ.erase (emptyPaperLabelSubset s) =
      Finset.univ.filter (fun H : PaperLabelSubset s ↦ H.1.Nonempty) := by
  ext H
  simp only [Finset.mem_erase, Finset.mem_univ, and_true,
    Finset.mem_filter, true_and, paperLabelSubset_ne_empty_iff_nonempty]

private theorem
    truncatedCorrelation_sub_emptyTensor_eq_nonemptyCumulantSum_add_totalError
    {ctx : MainEstimateContext d}
    (ell : CumulantLayerIndex ctx.parameters.L) {s : ℕ}
    (h315 : Proposition325Equation315 ctx.data)
    (hEmpty : Proposition325EmptyCumulant ctx.data)
    (hs1 : 1 ≤ s) (hsA : s ≤ ctx.parameters.A ell.1)
    (z : PaperConfiguration d s) :
    ctx.data.truncatedCorrelation s (ctx.parameters.layerTime ell.1) z -
        oneParticleTensorComplement
          (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z =
      (∑ H ∈ Finset.univ.erase (emptyPaperLabelSubset s),
        oneParticleTensorComplement
            (ctx.data.fA (ctx.parameters.layerTime ell.1)) H.1 z *
          ctx.data.cumulant H.1 (ctx.parameters.layerTime ell.1)
            (restrictPaperConfiguration H z)) +
        ctx.data.totalError s (ctx.parameters.layerTime ell.1) z := by
  let term : PaperLabelSubset s → ℝ := fun H ↦
    oneParticleTensorComplement
        (ctx.data.fA (ctx.parameters.layerTime ell.1)) H.1 z *
      ctx.data.cumulant H.1 (ctx.parameters.layerTime ell.1)
        (restrictPaperConfiguration H z)
  have hsum : (∑ H : PaperLabelSubset s, term H) =
      (∑ H ∈ Finset.univ.erase (emptyPaperLabelSubset s), term H) +
        term (emptyPaperLabelSubset s) := by
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ _)).symm
  have hemptyTerm : term (emptyPaperLabelSubset s) =
      oneParticleTensorComplement
        (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z := by
    unfold term
    change oneParticleTensorComplement
          (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z *
        ctx.data.cumulant ∅ (ctx.parameters.layerTime ell.1)
          (restrictPaperConfiguration (emptyPaperLabelSubset s) z) =
      oneParticleTensorComplement
        (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z
    rw [show ctx.data.cumulant ∅ (ctx.parameters.layerTime ell.1)
        (restrictPaperConfiguration (emptyPaperLabelSubset s) z) = 1 by
      exact hEmpty ell
        (restrictPaperConfiguration (emptyPaperLabelSubset s) z)]
    simp
  rw [h315 ell s hs1 hsA z]
  change (∑ H : PaperLabelSubset s, term H) +
      ctx.data.totalError s (ctx.parameters.layerTime ell.1) z -
        oneParticleTensorComplement
          (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z = _
  rw [hsum, hemptyTerm]
  ring

/-- **Page 62: separating the tensor main term in equation (3.15).**

The empty cumulant is exactly one, so the `H = ∅` summand is the full tensor
power of `f^A`.  After removing that term, the `L^1` gap between the truncated
correlation and the tensor is bounded by the sum of the factored nonempty
cumulant terms plus the exact layer-error norm.

This is only the structural inequality used in steps 2 and 4.  It does not
declare either term negligible, choose an epsilon threshold, or use the later
indicator and final-time comparisons.  It is derived from equation (3.15),
rather than being a formula printed verbatim on page 62. -/
theorem truncatedCorrelationApproximationTensorGap_le
    {ctx : MainEstimateContext d}
    (ell : CumulantLayerIndex ctx.parameters.L) {s : ℕ}
    (h315 : Proposition325Equation315 ctx.data)
    (hEmpty : Proposition325EmptyCumulant ctx.data)
    (hs1 : 1 ≤ s) (hsA : s ≤ ctx.parameters.A ell.1)
    (hfA : Measurable (ctx.data.fA (ctx.parameters.layerTime ell.1)))
    (hE : ∀ H : PaperLabelSubset s, H.1.Nonempty →
      Measurable (ctx.data.cumulant H.1
        (ctx.parameters.layerTime ell.1))) :
    paperConfigurationL1Norm (fun z : PaperConfiguration d s ↦
        ctx.data.truncatedCorrelation s (ctx.parameters.layerTime ell.1) z -
          oneParticleTensorComplement
            (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z) ≤
      (∑ H ∈ Finset.univ.filter
          (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
        labelConfigurationL1Norm
            (ctx.data.cumulant H.1 (ctx.parameters.layerTime ell.1)) *
          (∫⁻ w : Boltzmann.PhasePoint d,
            ENNReal.ofReal
              |ctx.data.fA (ctx.parameters.layerTime ell.1) w| ∂volume) ^
            Fintype.card
              {label : PaperParticleLabel s // label.1 ∉ H.1}) +
        layerErrorNorm ctx s ell.1 := by
  classical
  let t : Finset (PaperLabelSubset s) :=
    Finset.univ.erase (emptyPaperLabelSubset s)
  let g : PaperLabelSubset s → PaperConfiguration d s → ℝ := fun H z ↦
    oneParticleTensorComplement
        (ctx.data.fA (ctx.parameters.layerTime ell.1)) H.1 z *
      ctx.data.cumulant H.1 (ctx.parameters.layerTime ell.1)
        (restrictPaperConfiguration H z)
  have ht_nonempty {H : PaperLabelSubset s} (hHt : H ∈ t) :
      H.1.Nonempty := by
    change H ∈ Finset.univ.erase (emptyPaperLabelSubset s) at hHt
    apply (paperLabelSubset_ne_empty_iff_nonempty H).mp
    exact (Finset.mem_erase.mp hHt).1
  have hg : ∀ H, H ∈ t → Measurable (g H) := by
    intro H hHt
    exact (measurable_oneParticleTensorComplement hfA H.1).mul
      ((hE H (ht_nonempty hHt)).comp
        (measurable_restrictPaperConfiguration H))
  have hsumMeas : Measurable fun z : PaperConfiguration d s ↦
      ∑ H ∈ t, g H z := by
    exact Finset.measurable_sum _ fun H hHt ↦ hg H hHt
  have hpoint : ∀ z : PaperConfiguration d s,
      ctx.data.truncatedCorrelation s (ctx.parameters.layerTime ell.1) z -
          oneParticleTensorComplement
            (ctx.data.fA (ctx.parameters.layerTime ell.1)) ∅ z =
        (∑ H ∈ t, g H z) +
          ctx.data.totalError s (ctx.parameters.layerTime ell.1) z := by
    intro z
    simpa [t, g] using
      truncatedCorrelation_sub_emptyTensor_eq_nonemptyCumulantSum_add_totalError
        ell h315 hEmpty hs1 hsA z
  have hsumBound :
      (∫⁻ z : PaperConfiguration d s,
          ENNReal.ofReal |∑ H ∈ t, g H z| ∂volume) ≤
        ∑ H ∈ t,
          labelConfigurationL1Norm
              (ctx.data.cumulant H.1 (ctx.parameters.layerTime ell.1)) *
            (∫⁻ w : Boltzmann.PhasePoint d,
              ENNReal.ofReal
                |ctx.data.fA (ctx.parameters.layerTime ell.1) w| ∂volume) ^
              Fintype.card
                {label : PaperParticleLabel s // label.1 ∉ H.1} := by
    refine (lintegral_ofReal_abs_sum_le t g fun H hHt ↦ hg H hHt).trans_eq ?_
    exact Finset.sum_congr rfl fun H hHt ↦
      lintegral_cumulantTerm_eq H hfA (hE H (ht_nonempty hHt))
  unfold paperConfigurationL1Norm
  simp only [hpoint]
  calc
    (∫⁻ z : PaperConfiguration d s,
        ENNReal.ofReal
          |(∑ H ∈ t, g H z) +
            ctx.data.totalError s (ctx.parameters.layerTime ell.1) z| ∂volume)
        ≤ ∫⁻ z : PaperConfiguration d s,
            (ENNReal.ofReal |∑ H ∈ t, g H z| +
              ENNReal.ofReal
                |ctx.data.totalError s
                  (ctx.parameters.layerTime ell.1) z|) ∂volume := by
          refine lintegral_mono fun z ↦ ?_
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = (∫⁻ z : PaperConfiguration d s,
          ENNReal.ofReal |∑ H ∈ t, g H z| ∂volume) +
        ∫⁻ z : PaperConfiguration d s,
          ENNReal.ofReal
            |ctx.data.totalError s
              (ctx.parameters.layerTime ell.1) z| ∂volume :=
      lintegral_add_left' hsumMeas.abs.ennreal_ofReal.aemeasurable _
    _ ≤ (∑ H ∈ t,
          labelConfigurationL1Norm
              (ctx.data.cumulant H.1 (ctx.parameters.layerTime ell.1)) *
            (∫⁻ w : Boltzmann.PhasePoint d,
              ENNReal.ofReal
                |ctx.data.fA (ctx.parameters.layerTime ell.1) w| ∂volume) ^
              Fintype.card
                {label : PaperParticleLabel s // label.1 ∉ H.1}) +
          layerErrorNorm ctx s ell.1 := by
      exact add_le_add hsumBound le_rfl
    _ = _ := by
      rw [show t = Finset.univ.filter
          (fun H : PaperLabelSubset s ↦ H.1.Nonempty) by
        simpa [t] using erase_emptyPaperLabelSubset_eq_filter_nonempty s]

end

end Boltzmann.Estimates
