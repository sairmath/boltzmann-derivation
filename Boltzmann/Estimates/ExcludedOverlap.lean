module

public import Boltzmann.Statistical.SymmetricDensity

/-!
# The excluded-overlap error of the page-62 assembly

The last step of the proof of Theorem 1 replaces the tensor product
`f(t_fin)^{⊗[s]}` by its restriction to the non-overlap domain `D_s`, at the
cost of

```text
‖ prod_{p in [s]} f(t_fin, z_p) * (1 - 1_{D_s}(z_s)) ‖_{L1} <= C s^2 eps^d.
```

This file proves the combinatorial half of that estimate and isolates the
analytic half.

The combinatorial half is the factor `s^2`.  The complement of `D_s` is the
union, over ordered pairs of distinct labels, of the sets where those two
particles are within `eps`, and there are `s(s-1)` such pairs.  A union bound
over them turns any uniform two-particle estimate into an `s`-particle one with
that factor.  All of this is proved below, for an arbitrary nonnegative
integrand rather than only for tensor products, since nothing in the argument
uses the product structure.

The analytic half is the two-particle estimate itself, and it is a hypothesis
*here*.  That is where `eps^d` comes from -- it is the volume of the ball of
radius `eps` that the close pair is confined to -- and where the constant `C`
comes from, via the bound on the spatial density.

It is discharged elsewhere, not left open.  `PairFactorization.lean` reduces the
`s`-particle hypothesis below to a two-particle one, and `TwoParticle.lean`
proves that from a bound on the spatial density of `f` together with unit mass,
computing the constant explicitly.  A caller therefore never has to supply the
`s`-particle form directly.

The hypothesis is stated about `s` particles here only because that is the shape
the union bound consumes.

The source's constant is written `C` under the Definition 1.6(2) convention,
that is, an unspecified constant depending only on `(d, t_fin, beta, A, B)`.  It
is a parameter here, not a chosen value.
-/

@[expose] public section

namespace Boltzmann.Estimates

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

variable {d s : ℕ} {ε : ℝ}

/-- The configurations in which the two distinct labels `i` and `j` carry
positions closer than `eps`.

This is the failure set of one pair in Definition 1.1's non-overlap
condition. -/
def closePairSet (d s : ℕ) (ε : ℝ) (i j : Fin s) :
    Set (Boltzmann.Configuration d s) :=
  {z | dist (Boltzmann.position (z i)) (Boltzmann.position (z j)) < ε}

theorem measurableSet_closePairSet (d s : ℕ) (ε : ℝ) (i j : Fin s) :
    MeasurableSet (closePairSet d s ε i j) := by
  unfold closePairSet Boltzmann.position
  measurability

/-- The complement of the non-overlap domain is exactly the union of the
close-pair sets over ordered pairs of distinct labels. -/
theorem compl_nonoverlapSet_eq_iUnion (d s : ℕ) (ε : ℝ) :
    (Boltzmann.nonoverlapSet d s ε)ᶜ =
      ⋃ p : {p : Fin s × Fin s // p.1 ≠ p.2},
        closePairSet d s ε p.1.1 p.1.2 := by
  ext z
  simp only [Set.mem_compl_iff, Boltzmann.nonoverlapSet, Set.mem_ofPred_eq,
    Boltzmann.Nonoverlap, Set.mem_iUnion, closePairSet, not_forall, not_le]
  constructor
  · rintro ⟨i, j, hij, hlt⟩
    exact ⟨⟨(i, j), hij⟩, hlt⟩
  · rintro ⟨⟨⟨i, j⟩, hij⟩, hlt⟩
    exact ⟨i, j, hij, hlt⟩

/-- A uniform bound on every close-pair integral.

This is the two-particle estimate the source proves inline.  It is stated for a
general nonnegative integrand, since the union bound below does not use the
product structure. -/
def ClosePairBound (d s : ℕ) (ε : ℝ)
    (g : Boltzmann.Configuration d s → ℝ≥0∞) (bound : ℝ≥0∞) : Prop :=
  ∀ i j : Fin s, i ≠ j →
    (∫⁻ z in closePairSet d s ε i j, g z ∂volume) ≤ bound

/-- The union bound over close pairs.

The integral over the complement of the non-overlap domain is at most the sum
of the close-pair integrals.  The index set is the ordered pairs of distinct
labels, which is what the source's `s^2` counts. -/
theorem lintegral_compl_nonoverlapSet_le_tsum (d s : ℕ) (ε : ℝ)
    (g : Boltzmann.Configuration d s → ℝ≥0∞) :
    (∫⁻ z in (Boltzmann.nonoverlapSet d s ε)ᶜ, g z ∂volume) ≤
      ∑' p : {p : Fin s × Fin s // p.1 ≠ p.2},
        ∫⁻ z in closePairSet d s ε p.1.1 p.1.2, g z ∂volume := by
  rw [compl_nonoverlapSet_eq_iUnion]
  exact lintegral_iUnion_le _ _

/-- The number of ordered pairs of distinct labels is `s(s-1)`. -/
theorem card_distinctPairs (s : ℕ) :
    Fintype.card {p : Fin s × Fin s // p.1 ≠ p.2} = s * (s - 1) := by
  classical
  rw [Fintype.card_subtype]
  have hfilter :
      (Finset.univ.filter fun p : Fin s × Fin s ↦ p.1 ≠ p.2) =
        (Finset.univ : Finset (Fin s)).offDiag := by
    ext p
    simp [Finset.mem_offDiag]
  rw [hfilter, Finset.offDiag_card]
  simp [Nat.mul_sub]

/-- **The excluded-overlap union bound.**

A uniform two-particle bound gives an `s`-particle bound with the factor
`s(s-1)`, which is the source's `s^2` before it is rounded up.  Nothing here
assumes anything about the integrand beyond nonnegativity, which its type
carries. -/
theorem lintegral_compl_nonoverlapSet_le
    {g : Boltzmann.Configuration d s → ℝ≥0∞} {bound : ℝ≥0∞}
    (hpair : ClosePairBound d s ε g bound) :
    (∫⁻ z in (Boltzmann.nonoverlapSet d s ε)ᶜ, g z ∂volume) ≤
      (s * (s - 1) : ℕ) * bound := by
  classical
  refine le_trans (lintegral_compl_nonoverlapSet_le_tsum d s ε g) ?_
  rw [tsum_fintype]
  refine le_trans (Finset.sum_le_card_nsmul _ _ bound ?_) ?_
  · rintro ⟨⟨i, j⟩, hij⟩ _
    exact hpair i j hij
  · rw [nsmul_eq_mul, Finset.card_univ, card_distinctPairs]

/-- The factor in the form the source prints it.

`s(s-1) <= s^2`, so the union bound also gives the estimate with the square. -/
theorem lintegral_compl_nonoverlapSet_le_sq
    {g : Boltzmann.Configuration d s → ℝ≥0∞} {bound : ℝ≥0∞}
    (hpair : ClosePairBound d s ε g bound) :
    (∫⁻ z in (Boltzmann.nonoverlapSet d s ε)ᶜ, g z ∂volume) ≤
      ((s : ℝ≥0∞) ^ 2) * bound := by
  refine le_trans (lintegral_compl_nonoverlapSet_le hpair) ?_
  refine mul_le_mul' ?_ le_rfl
  have hnat : s * (s - 1) ≤ s ^ 2 := by
    have : s - 1 ≤ s := Nat.sub_le _ _
    calc s * (s - 1) ≤ s * s := Nat.mul_le_mul_left _ this
      _ = s ^ 2 := (sq s).symm
  calc ((s * (s - 1) : ℕ) : ℝ≥0∞) ≤ ((s ^ 2 : ℕ) : ℝ≥0∞) :=
        Nat.cast_le.mpr hnat
    _ = (s : ℝ≥0∞) ^ 2 := by push_cast; ring

/-- **The excluded-overlap error in the shape used on page 62.**

For a tensor product of one-particle densities, a uniform close-pair bound of
the source's shape `C eps^d` gives the printed estimate `C s^2 eps^d`.

The constant is a parameter.  Definition 1.6(2) writes it as `C`, meaning an
unspecified constant depending only on `(d, t_fin, beta, A, B)`, so there is no
value to supply. -/
theorem lintegral_productDensity_compl_nonoverlapSet_le
    {f : Boltzmann.PhasePoint d → ℝ≥0∞} {C : ℝ≥0∞}
    (hpair : ClosePairBound d s ε (Statistical.productDensity f)
      (C * ENNReal.ofReal (ε ^ d))) :
    (∫⁻ z in (Boltzmann.nonoverlapSet d s ε)ᶜ,
        Statistical.productDensity f z ∂volume) ≤
      (s : ℝ≥0∞) ^ 2 * C * ENNReal.ofReal (ε ^ d) := by
  refine le_trans (lintegral_compl_nonoverlapSet_le_sq hpair) ?_
  rw [mul_assoc]

end

end Boltzmann.Estimates
