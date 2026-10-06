module

public import Boltzmann.Molecule.Definition73GrowingHistoryRecursion

/-!
# Genuine changing-carrier suffix and exact prefix factorization

Starting at a stored prefix of length `start`, the suffix below runs ONLY
the next `remaining` existing actual growing-history steps. Its carrier
grows from the original `H_start` to the original `H_(start + remaining)`.
The zero suffix is the literal identity. Each successor composes the true
step at `start + remaining` on the left, appending the full ordered output
pair and its signed event time. Every earlier output/time and every
original bottom label remain in that same actual history carrier.

Exact kernel factorization is proved by induction from the existing prefix
recursion. The suffix does not manufacture any absent future coordinate,
project a completed future onto an earlier marginal, or normalize any
zero/infinite contact mass. There is no prescribed real-time restriction,
physical acceptance condition or extra factorization premise.

All real radii and natural dimensions are allowed. Zero remaining length,
zero start and an atom-free molecule are covered by the same bounded
recursion. Attaching this suffix to a backward-prefix joint law, identifying
the global physical source and unrestricted Delta, and cut gluing remain
separate subsequent steps.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.GrowingHistorySuffixFactorization

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {M : RawIncidence} {d : ℕ}

/-- Run the actual next steps on the genuine changing prefix carrier.
No missing future output is read or filled by a default. At zero, the
target count `start + 0` is definitionally the original `start`. -/
def growingHistorySuffixKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) : (remaining : ℕ) → start + remaining ≤ M.atomCount →
      Kernel (Definition73GrowingHistoryPrefix d M start)
        (Definition73GrowingHistoryPrefix d M (start + remaining))
  | 0, _ => Kernel.id
  | remaining + 1, hbound =>
      schedule.definition73GrowingHistoryStepKernel hpath presentations
        ⟨start + remaining, by omega⟩ epsilon ∘ₖ
          growingHistorySuffixKernel schedule hpath presentations epsilon start remaining
            (by omega)

/-- A suffix with no remaining atom is the literal identity on the SAME
full stored history, including all event times and original bottom labels. -/
theorem growingHistorySuffixKernel_zero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start : ℕ) (hbound : start + 0 ≤ M.atomCount) :
    growingHistorySuffixKernel (d := d) schedule hpath presentations epsilon start 0 hbound =
      (Kernel.id : Kernel (Definition73GrowingHistoryPrefix d M start)
        (Definition73GrowingHistoryPrefix d M start)) := rfl

/-- The new actual step acts after all preceding suffix steps. The target
count `start + (remaining + 1)` is definitionally `(start + remaining) + 1`. -/
theorem growingHistorySuffixKernel_succ
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + (remaining + 1) ≤ M.atomCount) :
    growingHistorySuffixKernel (d := d)
        schedule hpath presentations epsilon start (remaining + 1) hbound =
      schedule.definition73GrowingHistoryStepKernel hpath presentations
        ⟨start + remaining, by omega⟩ epsilon ∘ₖ
          growingHistorySuffixKernel schedule hpath presentations epsilon start remaining
            (by omega) := rfl

/-- S-finiteness is inherited from the genuine actual steps. It does not
assert that a suffix has unit mass or preserves an earlier marginal. -/
theorem isSFiniteKernel_growingHistorySuffixKernel
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount) :
    IsSFiniteKernel (growingHistorySuffixKernel (d := d)
      schedule hpath presentations epsilon start remaining hbound) := by
  revert hbound
  induction remaining with
  | zero =>
      intro hbound
      rw [growingHistorySuffixKernel_zero]
      infer_instance
  | succ remaining ih =>
      intro hbound
      rw [growingHistorySuffixKernel_succ]
      letI := ih (by omega)
      letI := schedule.isSFiniteKernel_definition73GrowingHistoryStepKernel
        (d := d) hpath presentations ⟨start + remaining, by omega⟩ epsilon
      infer_instance

/-- The existing actual prefix of length `start + remaining` factors
EXACTLY through its existing prefix of length `start` and the constructed
genuine suffix. This is a kernel identity at every original bottom input,
not a marginal identification or a hypothesis on a future completion. -/
theorem growingHistoryPrefixKernel_eq_suffix_comp_prefix
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount) :
    schedule.definition73GrowingHistoryPrefixKernel (d := d)
        hpath presentations epsilon (start + remaining) hbound =
      growingHistorySuffixKernel schedule hpath presentations epsilon start remaining hbound ∘ₖ
        schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon start
          (by omega) := by
  revert hbound
  induction remaining with
  | zero =>
      intro hbound
      rw [growingHistorySuffixKernel_zero, Kernel.id_comp]
      rfl
  | succ remaining ih =>
      intro hbound
      change schedule.definition73GrowingHistoryPrefixKernel (d := d)
          hpath presentations epsilon ((start + remaining) + 1) hbound = _
      rw [schedule.definition73GrowingHistoryPrefixKernel_succ,
        growingHistorySuffixKernel_succ, ih (by omega), Kernel.comp_assoc]

/-- Starting at zero uses the original deterministic empty-history seed,
not an arbitrary full-history default. In an atom-free molecule the bound
forces zero remaining length, so the suffix is precisely the identity. -/
theorem growingHistoryPrefixKernel_eq_suffix_from_zero
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (remaining : ℕ) (hbound : 0 + remaining ≤ M.atomCount) :
    schedule.definition73GrowingHistoryPrefixKernel (d := d)
        hpath presentations epsilon (0 + remaining) hbound =
      growingHistorySuffixKernel schedule hpath presentations epsilon 0 remaining hbound ∘ₖ
        Kernel.deterministic
          (fun bottom : Definition73BottomEndPhaseConfiguration d M =>
            (bottom, fun index : Fin 0 => Fin.elim0 index))
          (measurable_id.prodMk measurable_const) := by
  rw [growingHistoryPrefixKernel_eq_suffix_comp_prefix,
    schedule.definition73GrowingHistoryPrefixKernel_zero]

/-- The full measurable nonnegative test can see the complete later
history after the true suffix. No factorization of that test, local mass
normalization or independence of the earlier stored history is required. -/
theorem lintegral_growingHistoryPrefixKernel_eq_suffix
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (start remaining : ℕ) (hbound : start + remaining ≤ M.atomCount)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    {Q : Definition73GrowingHistoryPrefix d M (start + remaining) → ℝ≥0∞}
    (hQ : Measurable Q) :
    (∫⁻ later, Q later ∂schedule.definition73GrowingHistoryPrefixKernel
      hpath presentations epsilon (start + remaining) hbound bottom) =
      ∫⁻ earlier, ∫⁻ later, Q later
        ∂growingHistorySuffixKernel schedule hpath presentations epsilon start remaining
          hbound earlier
        ∂schedule.definition73GrowingHistoryPrefixKernel hpath presentations epsilon start
          (by omega) bottom := by
  rw [growingHistoryPrefixKernel_eq_suffix_comp_prefix]
  exact Kernel.lintegral_comp _ _ _ hQ

end

end Boltzmann.Molecule.GrowingHistorySuffixFactorization
