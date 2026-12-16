module

public import Boltzmann.Estimates.Proposition518Equation582FixedCardinalityActivityTail

/-!
# Candidate-series reindexing into the equation-(5.82) activity series

This module isolates the nonnegative scalar-series reindexing between the
cardinality-sliced candidate bound associated with the corrected auxiliary
route around the first displayed estimate in (5.81), on printed page 56, and
the first expanded outer-`m`/inner-`N` activity series used in (5.82).

The private equivalence sends a pair `m ≤ n` satisfying the literal cutoff
`3 * initialLinkUpsilon d * k ≤ m` to `(m, N)` with `N = n - m`; its inverse
sets `n = m + N`.  The public theorem assumes only an aggregate cardwise bound
for `C n`.  It multiplies that entire bound by the nonnegative inverse-factorial
and activity weights and applies monotonicity of `ENNReal` sums.  In particular,
it does not infer termwise bounds from the aggregate hypothesis.

All scalar factors are retained literally: the inverse grand-canonical
partition function, `inverseFactorial`, the binomial coefficient, the activity,
the corrected local factor, and the residual nonoverlap-sector integral.  The
cases `n = 0` and `N = 0` remain present.  The case `m = 0` is present exactly
when it satisfies the unchanged cutoff.  The indices `d` and `k` are arbitrary
(in particular, `k = 0` is included), and no positivity or smallness assumption
on `epsilon` is needed for this algebraic reindexing.

This is an Estimates-layer algebraic boundary.  It does not import or consume
the Main-layer corrected-candidate theorem, construct `C` or its bound, identify
the integrand in (5.79), exchange a sum with an integral, or assert finiteness or
summability.  It also does not perform the later activity cancellation or the
factorial-tail estimate, prove the forest/cumulant estimates of Proposition 5.18,
or establish the zero-time correlation bound.
-/

@[expose] public section

namespace Boltzmann.Estimates

open Boltzmann.Molecule Boltzmann.Statistical MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

set_option autoImplicit false

private def equation581LowerCutoffEquiv (d k : ℕ) :
    (Σ n : ℕ, ↑((Finset.range (n + 1)).filter (fun m : ℕ ↦
      3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)))) ≃
      ({m : ℕ // 3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)} × ℕ) where
  toFun q :=
    (⟨q.2.1, (Finset.mem_filter.mp q.2.2).2⟩, q.1 - q.2.1)
  invFun q :=
    ⟨q.1.1 + q.2, ⟨q.1.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_add_right q.1.1 q.2)), q.1.2⟩⟩⟩
  left_inv q := by
    rcases q with ⟨n, ⟨m, hm⟩⟩
    have hmn : m ≤ n := Nat.le_of_lt_succ
      (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hmn
    dsimp
    rw [Nat.add_sub_cancel_left]
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · simp

private theorem tsum_cardinalitySlices_eq_tsum_cutoff_add
    (d k : ℕ) (F : ℕ → ℕ → ℝ≥0∞) :
    (∑' n : ℕ,
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
          3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)),
        F n m) =
      ∑' m : {m : ℕ //
          3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)},
        ∑' N : ℕ, F (m.1 + N) m.1 := by
  classical
  have hfinite : ∀ n : ℕ,
      (∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
          3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)),
        F n m) =
        ∑' m : ↑((Finset.range (n + 1)).filter (fun m : ℕ ↦
          3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ))), F n m.1 := by
    intro n
    exact (Finset.tsum_subtype'
      ((Finset.range (n + 1)).filter (fun m : ℕ ↦
        3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ))) (F n)).symm
  simp_rw [hfinite]
  rw [← ENNReal.tsum_sigma]
  calc
    (∑' q : Σ n : ℕ,
        ↑((Finset.range (n + 1)).filter (fun m : ℕ ↦
          3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ))),
        F q.1 q.2.1) =
        ∑' q : ({m : ℕ //
            3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)} × ℕ),
          F (q.1.1 + q.2) q.1.1 := by
      simpa [equation581LowerCutoffEquiv] using
        ((equation581LowerCutoffEquiv d k).symm.tsum_eq
          (fun q : Σ n : ℕ,
              ↑((Finset.range (n + 1)).filter (fun m : ℕ ↦
                3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ))) ↦
              F q.1 q.2.1)).symm
    _ = ∑' m : {m : ℕ //
          3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)},
        ∑' N : ℕ, F (m.1 + N) m.1 := ENNReal.tsum_prod'

/-- An aggregate cardwise corrected-candidate bound reindexes monotonically
into the literal expanded outer-`m`/inner-`N` activity series. -/
theorem grandCanonicalWeightedCandidateSeries_le_equation582Expanded_of_cardinalityMajorant
    (d k : ℕ) (epsilon : ℝ) (f₀ : OneParticleProbabilityDensity d)
    (C : ℕ → ℝ≥0∞)
    (hC : ∀ n : ℕ, C n ≤
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
          3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)),
        (n.choose m : ℝ≥0∞) *
          (ENNReal.ofReal
              (Real.rpow epsilon ((d : ℝ) - (1 / 2 : ℝ))) ^ m *
            ∫⁻ y : Boltzmann.Configuration d (n - m) in
              Boltzmann.nonoverlapSet d (n - m) epsilon,
              productDensity f₀ y ∂volume)) :
    (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
        (∑' n : ℕ,
          inverseFactorial n *
            (boltzmannGradActivity d epsilon ^ n * C n)) ≤
      ∑' m : {m : ℕ //
          3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)},
        (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
          (∑' N : ℕ,
            inverseFactorial (m.1 + N) *
              ((m.1 + N).choose m.1 : ℝ≥0∞) *
              (boltzmannGradActivity d epsilon ^ (m.1 + N) *
                ENNReal.ofReal
                    (Real.rpow epsilon ((d : ℝ) - (1 / 2 : ℝ))) ^ m.1 *
                ∫⁻ y : Boltzmann.Configuration d N in
                  Boltzmann.nonoverlapSet d N epsilon,
                  productDensity f₀ y ∂volume)) := by
  let correctedFactor : ℝ≥0∞ :=
    ENNReal.ofReal (Real.rpow epsilon ((d : ℝ) - (1 / 2 : ℝ)))
  let F : ℕ → ℕ → ℝ≥0∞ := fun n m ↦
    inverseFactorial n * (n.choose m : ℝ≥0∞) *
      (boltzmannGradActivity d epsilon ^ n * correctedFactor ^ m *
        ∫⁻ y : Boltzmann.Configuration d (n - m) in
          Boltzmann.nonoverlapSet d (n - m) epsilon,
          productDensity f₀ y ∂volume)
  have hterm : ∀ n : ℕ,
      inverseFactorial n *
          (boltzmannGradActivity d epsilon ^ n * C n) ≤
        ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
            3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)),
          F n m := by
    intro n
    calc
      inverseFactorial n *
          (boltzmannGradActivity d epsilon ^ n * C n) ≤
          inverseFactorial n *
            (boltzmannGradActivity d epsilon ^ n *
              ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
                  3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)),
                (n.choose m : ℝ≥0∞) *
                  (correctedFactor ^ m *
                    ∫⁻ y : Boltzmann.Configuration d (n - m) in
                      Boltzmann.nonoverlapSet d (n - m) epsilon,
                      productDensity f₀ y ∂volume)) := by
        apply mul_le_mul_right
        apply mul_le_mul_right
        simpa only [correctedFactor] using hC n
      _ = ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
            3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)),
          F n m := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [F]
        ac_rfl
  calc
    (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
        (∑' n : ℕ,
          inverseFactorial n *
            (boltzmannGradActivity d epsilon ^ n * C n)) ≤
        (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
          (∑' n : ℕ,
            ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦
                3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)),
              F n m) :=
      mul_le_mul_right (ENNReal.tsum_le_tsum hterm) _
    _ = (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
          (∑' m : {m : ℕ //
              3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)},
            ∑' N : ℕ, F (m.1 + N) m.1) := by
      rw [tsum_cardinalitySlices_eq_tsum_cutoff_add d k F]
    _ = ∑' m : {m : ℕ //
          3 * initialLinkUpsilon d * (k : ℝ) ≤ (m : ℝ)},
        (grandCanonicalPartitionFunction d epsilon f₀)⁻¹ *
          (∑' N : ℕ,
            inverseFactorial (m.1 + N) *
              ((m.1 + N).choose m.1 : ℝ≥0∞) *
              (boltzmannGradActivity d epsilon ^ (m.1 + N) *
                ENNReal.ofReal
                    (Real.rpow epsilon ((d : ℝ) - (1 / 2 : ℝ))) ^ m.1 *
                ∫⁻ y : Boltzmann.Configuration d N in
                  Boltzmann.nonoverlapSet d N epsilon,
                  productDensity f₀ y ∂volume)) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro m
      congr 1
      apply tsum_congr
      intro N
      simp only [F, correctedFactor]
      rw [Nat.add_sub_cancel_left]

end

end Boltzmann.Estimates
