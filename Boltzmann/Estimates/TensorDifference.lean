module

public import Boltzmann.Estimates.PairFactorization

/-!
# Comparing two tensor products in `L^1`

Page 62 replaces `f^A(t_fin)^{otimes[s]}` by `f(t_fin)^{otimes[s]}`, at a cost
controlled by the one-particle difference.  This file proves the estimate that
licenses the replacement:

```text
‖ f^{otimes[s]} - g^{otimes[s]} ‖_{L1} <= s * M^{s-1} * ‖f - g‖_{L1},
```

where `M` bounds the `L^1` masses of `f` and of `g`.

The densities compared here are real valued, because that is what the source
compares: `f^A` is real valued in this development, and the printed quantity is
the `L^1` norm of a difference.  The norm is the extended-nonnegative integral
of the absolute value, matching the convention already used for configuration
`L^1` norms.

The proof is the telescoping identity `A a - B b = A(a-b) + (A-B) b` applied one
coordinate at a time, so the induction is on the number of particles and each
step splits off the first coordinate.  Nothing here is specific to phase space;
what is used is that the configuration measure is a product.

The bound is stated for `s+1` particles rather than for `s`.  With `s` particles
the exponent would be `s-1` in the natural numbers, which truncates at `s = 0`
and makes the induction step false to state; the `s+1` form carries the same
content without the truncation.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

variable {d : ℕ}

/-! ## The mass of a real tensor power -/

/-- The `L^1` mass of a tensor power is the power of the `L^1` mass.

This is the real-valued form of the product-integral identity, obtained from the
extended-nonnegative one by pushing the absolute value through the product. -/
theorem lintegral_ofReal_abs_prod {ι : Type*} [Fintype ι]
    {f : Boltzmann.PhasePoint d → ℝ} (hf : Measurable f) :
    (∫⁻ z : ι → Boltzmann.PhasePoint d,
        ENNReal.ofReal |∏ i, f (z i)| ∂volume) =
      (∫⁻ w : Boltzmann.PhasePoint d, ENNReal.ofReal |f w| ∂volume) ^
        Fintype.card ι := by
  have hpt : ∀ z : ι → Boltzmann.PhasePoint d,
      ENNReal.ofReal |∏ i, f (z i)| = ∏ i, ENNReal.ofReal |f (z i)| := by
    intro z
    rw [Finset.abs_prod,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ abs_nonneg _]
  simp only [hpt]
  exact lintegral_pi_prod hf.abs.ennreal_ofReal

/-! ## The telescoping step -/

/-- One coordinate of the telescoping identity, as a pointwise bound. -/
theorem abs_mul_sub_mul_le (A B a b : ℝ) :
    |A * a - B * b| ≤ |A| * |a - b| + |A - B| * |b| := by
  have hid : A * a - B * b = A * (a - b) + (A - B) * b := by ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]

/-- **The telescoping step.**

Splitting off the first particle bounds the `s+1`-particle difference by the
`s`-particle difference weighted by the mass of `f`, plus the one-particle
difference weighted by the mass of the tensor power of `g`. -/
theorem lintegral_prod_sub_step {s : ℕ}
    {f g : Boltzmann.PhasePoint d → ℝ} (hf : Measurable f)
    (hg : Measurable g) :
    (∫⁻ z : Boltzmann.Configuration d (s + 1),
        ENNReal.ofReal |(∏ p, f (z p)) - ∏ p, g (z p)| ∂volume) ≤
      (∫⁻ w : Boltzmann.PhasePoint d, ENNReal.ofReal |f w| ∂volume) *
          (∫⁻ y : Boltzmann.Configuration d s,
            ENNReal.ofReal |(∏ p, f (y p)) - ∏ p, g (y p)| ∂volume) +
        (∫⁻ w : Boltzmann.PhasePoint d,
            ENNReal.ofReal |f w - g w| ∂volume) *
          ∫⁻ y : Boltzmann.Configuration d s,
            ENNReal.ofReal |∏ p, g (y p)| ∂volume := by
  haveI : SigmaFinite
      (volume : Measure (Boltzmann.Configuration d s)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have hmp := volume_preserving_piFinSuccAbove
    (fun _ : Fin (s + 1) ↦ Boltzmann.PhasePoint d) 0
  have hprodf : Measurable fun y : Boltzmann.Configuration d s ↦
      ∏ p, f (y p) :=
    Finset.measurable_prod _ fun p _ ↦ hf.comp (measurable_pi_apply p)
  have hprodg : Measurable fun y : Boltzmann.Configuration d s ↦
      ∏ p, g (y p) :=
    Finset.measurable_prod _ fun p _ ↦ hg.comp (measurable_pi_apply p)
  have hG : Measurable fun w : Boltzmann.PhasePoint d ×
      Boltzmann.Configuration d s ↦
      ENNReal.ofReal |f w.1 * (∏ p, f (w.2 p)) -
        g w.1 * ∏ p, g (w.2 p)| := by
    refine Measurable.ennreal_ofReal (Measurable.abs (Measurable.sub ?_ ?_))
    · exact (hf.comp measurable_fst).mul (hprodf.comp measurable_snd)
    · exact (hg.comp measurable_fst).mul (hprodg.comp measurable_snd)
  have hsplit :
      (∫⁻ z : Boltzmann.Configuration d (s + 1),
          ENNReal.ofReal |(∏ p, f (z p)) - ∏ p, g (z p)| ∂volume) =
        ∫⁻ w : Boltzmann.PhasePoint d × Boltzmann.Configuration d s,
          ENNReal.ofReal |f w.1 * (∏ p, f (w.2 p)) -
            g w.1 * ∏ p, g (w.2 p)| ∂volume := by
    rw [← hmp.lintegral_comp hG]
    refine lintegral_congr fun z ↦ ?_
    simp [Fin.prod_univ_succAbove (fun p ↦ f (z p)) 0,
      Fin.prod_univ_succAbove (fun p ↦ g (z p)) 0, Fin.tail]
  have hm1 : Measurable fun w : Boltzmann.PhasePoint d ×
      Boltzmann.Configuration d s ↦
      ENNReal.ofReal |f w.1| *
        ENNReal.ofReal |(∏ p, f (w.2 p)) - ∏ p, g (w.2 p)| :=
    (hf.abs.ennreal_ofReal.comp measurable_fst).mul
      ((hprodf.sub hprodg).abs.ennreal_ofReal.comp measurable_snd)
  rw [hsplit, Measure.volume_eq_prod]
  calc (∫⁻ w : Boltzmann.PhasePoint d × Boltzmann.Configuration d s,
        ENNReal.ofReal |f w.1 * (∏ p, f (w.2 p)) -
          g w.1 * ∏ p, g (w.2 p)| ∂(volume.prod volume))
      ≤ ∫⁻ w : Boltzmann.PhasePoint d × Boltzmann.Configuration d s,
          (ENNReal.ofReal |f w.1| *
              ENNReal.ofReal |(∏ p, f (w.2 p)) - ∏ p, g (w.2 p)| +
            ENNReal.ofReal |f w.1 - g w.1| *
              ENNReal.ofReal |∏ p, g (w.2 p)|) ∂(volume.prod volume) := by
        refine lintegral_mono fun w ↦ ?_
        rw [← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (abs_mul_sub_mul_le _ _ _ _)
    _ = _ := by
        rw [lintegral_add_left hm1]
        congr 1
        · exact lintegral_prod_mul
            (f := fun w : Boltzmann.PhasePoint d ↦ ENNReal.ofReal |f w|)
            (g := fun y : Boltzmann.Configuration d s ↦
              ENNReal.ofReal |(∏ p, f (y p)) - ∏ p, g (y p)|)
            hf.abs.ennreal_ofReal.aemeasurable
            (hprodf.sub hprodg).abs.ennreal_ofReal.aemeasurable
        · exact lintegral_prod_mul
            (f := fun w : Boltzmann.PhasePoint d ↦
              ENNReal.ofReal |f w - g w|)
            (g := fun y : Boltzmann.Configuration d s ↦
              ENNReal.ofReal |∏ p, g (y p)|)
            (hf.sub hg).abs.ennreal_ofReal.aemeasurable
            hprodg.abs.ennreal_ofReal.aemeasurable

/-! ## The tensor difference bound -/

/-- **The tensor-product difference bound.**

If `f` and `g` both have `L^1` mass at most `M`, the `L^1` distance between
their `s+1`-fold tensor powers is at most `(s+1) M^s` times the one-particle
`L^1` distance.

This is what licenses page 62's replacement of the approximation by the
solution inside a tensor product. -/
theorem lintegral_prod_sub_le {f g : Boltzmann.PhasePoint d → ℝ}
    (hf : Measurable f) (hg : Measurable g) {M : ℝ≥0∞}
    (hfM : (∫⁻ w : Boltzmann.PhasePoint d, ENNReal.ofReal |f w| ∂volume) ≤ M)
    (hgM : (∫⁻ w : Boltzmann.PhasePoint d, ENNReal.ofReal |g w| ∂volume) ≤ M)
    (s : ℕ) :
    (∫⁻ z : Boltzmann.Configuration d (s + 1),
        ENNReal.ofReal |(∏ p, f (z p)) - ∏ p, g (z p)| ∂volume) ≤
      (s + 1 : ℕ) * M ^ s *
        ∫⁻ w : Boltzmann.PhasePoint d,
          ENNReal.ofReal |f w - g w| ∂volume := by
  induction s with
  | zero =>
      have hone := volume_preserving_funUnique (Fin 1)
        (Boltzmann.PhasePoint d)
      have hmeas : Measurable fun w : Boltzmann.PhasePoint d ↦
          ENNReal.ofReal |f w - g w| := (hf.sub hg).abs.ennreal_ofReal
      have : (∫⁻ z : Boltzmann.Configuration d 1,
          ENNReal.ofReal |(∏ p, f (z p)) - ∏ p, g (z p)| ∂volume) =
          ∫⁻ w : Boltzmann.PhasePoint d,
            ENNReal.ofReal |f w - g w| ∂volume := by
        rw [← hone.lintegral_comp hmeas]
        refine lintegral_congr fun z ↦ ?_
        simp
      rw [this]
      simp
  | succ s ih =>
      refine (lintegral_prod_sub_step hf hg).trans ?_
      rw [lintegral_ofReal_abs_prod hg, Fintype.card_fin]
      have hpow : (∫⁻ w : Boltzmann.PhasePoint d,
          ENNReal.ofReal |g w| ∂volume) ^ (s + 1) ≤ M ^ (s + 1) := by gcongr
      refine le_trans (add_le_add (mul_le_mul' hfM ih)
        (mul_le_mul' le_rfl hpow)) ?_
      have hkey : M * ((s + 1 : ℕ) * M ^ s *
          ∫⁻ w : Boltzmann.PhasePoint d,
            ENNReal.ofReal |f w - g w| ∂volume) +
          (∫⁻ w : Boltzmann.PhasePoint d,
            ENNReal.ofReal |f w - g w| ∂volume) * M ^ (s + 1) =
          ((s + 1 + 1 : ℕ) : ℝ≥0∞) * M ^ (s + 1) *
            ∫⁻ w : Boltzmann.PhasePoint d,
              ENNReal.ofReal |f w - g w| ∂volume := by
        push_cast
        ring
      exact hkey.le

end

end Boltzmann.Estimates
