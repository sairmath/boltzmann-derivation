module

public import Boltzmann.HardSphere.Proposition512Equation537Factorial

/-!
# The lower-bound shift in equation (5.38)

After fixing a retained molecule with `m` particle lines and `s` roots, the
ambient tail index in equation (5.38) starts at `m - s`.  The remaining
grand-canonical index is the number of complementary particles.  This file
records that change of index as an actual equivalence

`Nat ≃ {n : Nat // m - s ≤ n}`,

not as an informal substitution involving truncated subtraction.  It also
transports summability and rewrites the factorial coefficient to the
zero-based complementary index.

No molecule term, integral, flow, or interchange of an integral with this
series is asserted here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

noncomputable section

/-! ## The exact lower-bounded index carrier -/

/-- Adding `q` identifies the zero-based natural numbers with the natural
indices greater than or equal to `q`. -/
def definition538TailIndexEquiv (q : ℕ) :
    ℕ ≃ {n : ℕ // q ≤ n} where
  toFun k := ⟨q + k, by omega⟩
  invFun n := n.1 - q
  left_inv k := by
    change (q + k) - q = k
    omega
  right_inv n := by
    apply Subtype.ext
    change q + (n.1 - q) = n.1
    exact Nat.add_sub_of_le n.2

@[simp]
theorem definition538TailIndexEquiv_apply (q k : ℕ) :
    (definition538TailIndexEquiv q k).1 = q + k :=
  rfl

@[simp]
theorem definition538TailIndexEquiv_symm_apply
    (q : ℕ) (n : {n : ℕ // q ≤ n}) :
    (definition538TailIndexEquiv q).symm n = n.1 - q :=
  rfl

/-- Summability on the paper's lower-bounded ambient index is exactly
summability after shifting to the zero-based complementary count. -/
theorem definition538_summable_tailIndex_iff
    (q : ℕ) (term : ℕ → ℝ) :
    Summable (fun n : {n : ℕ // q ≤ n} ↦ term n.1) ↔
      Summable (fun k : ℕ ↦ term (q + k)) := by
  change Summable (fun n : {n : ℕ // q ≤ n} ↦ term n.1) ↔
    Summable
      ((fun n : {n : ℕ // q ≤ n} ↦ term n.1) ∘
        definition538TailIndexEquiv q)
  exact ((definition538TailIndexEquiv q).summable_iff
    (f := fun n : {n : ℕ // q ≤ n} ↦ term n.1)).symm

/-- The `tsum` over the lower-bounded ambient index is the zero-based shifted
`tsum`.  This equivalence reindexing holds unconditionally, but by itself it
does not certify that either displayed `tsum` is a genuine sum. -/
theorem definition538_tsum_tailIndex
    (q : ℕ) (term : ℕ → ℝ) :
    (∑' n : {n : ℕ // q ≤ n}, term n.1) =
      ∑' k : ℕ, term (q + k) := by
  simpa only [definition538TailIndexEquiv_apply] using
    ((definition538TailIndexEquiv q).tsum_eq
      (fun n : {n : ℕ // q ≤ n} ↦ term n.1)).symm

/-! ## The equation-(5.38) coefficient after the shift -/

/-- The natural complement in equation (5.37) becomes the zero-based tail
index after adding the lower bound `m - s`. -/
theorem definition538_shifted_nonrootComplement
    (m s k : ℕ) :
    (m - s + k) - (m - s) = k := by
  omega

/-- The lower-bounded coefficient from equation (5.37), evaluated at the
ambient index `m - s + k`, is exactly the fixed molecule normalization times
the inverse factorial of the complementary count `k`. -/
theorem definition538_shifted_nonrootFactorialCoefficient
    (m s k : ℕ) :
    definition48InverseFactorialReal (m - s) *
        definition48InverseFactorialReal
          ((m - s + k) - (m - s)) =
      definition48InverseFactorialReal (m - s) *
        definition48InverseFactorialReal k := by
  rw [definition538_shifted_nonrootComplement]

/-- The complete lower-bounded coefficient series is the zero-based
complementary-particle series, with the fixed `1 / (m-s)!` factor still
inside each term. -/
theorem definition538_tsum_lowerBoundedFactorial_eq_shifted
    (m s : ℕ) (term : ℕ → ℝ) :
    (∑' n : {n : ℕ // m - s ≤ n},
        (definition48InverseFactorialReal (m - s) *
          definition48InverseFactorialReal (n.1 - (m - s))) * term n.1) =
      ∑' k : ℕ,
        (definition48InverseFactorialReal (m - s) *
          definition48InverseFactorialReal k) * term (m - s + k) := by
  rw [definition538_tsum_tailIndex (m - s)
    (fun n ↦
      (definition48InverseFactorialReal (m - s) *
        definition48InverseFactorialReal (n - (m - s))) * term n)]
  apply tsum_congr
  intro k
  rw [definition538_shifted_nonrootComplement]

/-- Under genuine summability of the complementary series, the fixed
`1 / (m-s)!` factor can be pulled outside the shifted sum. -/
theorem definition538_tsum_lowerBoundedFactorial_eq_fixedFactor_mul_shifted
    (m s : ℕ) (term : ℕ → ℝ)
    (summable : Summable fun k : ℕ ↦
      definition48InverseFactorialReal k * term (m - s + k)) :
    (∑' n : {n : ℕ // m - s ≤ n},
        (definition48InverseFactorialReal (m - s) *
          definition48InverseFactorialReal (n.1 - (m - s))) * term n.1) =
      definition48InverseFactorialReal (m - s) *
        ∑' k : ℕ,
          definition48InverseFactorialReal k * term (m - s + k) := by
  rw [definition538_tsum_lowerBoundedFactorial_eq_shifted]
  have pointwise :
      (fun k : ℕ ↦
          (definition48InverseFactorialReal (m - s) *
            definition48InverseFactorialReal k) * term (m - s + k)) =
        fun k : ℕ ↦
          definition48InverseFactorialReal (m - s) *
            (definition48InverseFactorialReal k * term (m - s + k)) := by
    funext k
    ring
  rw [pointwise]
  simpa only [smul_eq_mul] using
    (summable.hasSum.const_smul
      (definition48InverseFactorialReal (m - s))).tsum_eq

end

end Boltzmann.HardSphere
