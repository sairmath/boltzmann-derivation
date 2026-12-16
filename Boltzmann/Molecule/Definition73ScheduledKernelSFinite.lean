module

public import Boltzmann.Molecule.Definition73ScheduledFixedStateKernel

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: s-finiteness of scheduled fixed-state compositions

Locked source: arXiv:2408.07818v3, Definition 7.3, Remark 7.4(3), and
Proposition 7.5 proof parts 2--3, printed pages 64--67.  The scheduled
fixed-state kernel of C343 is a finite forward composition.  This module
closes its measure-theoretic s-finiteness obligation from the already proved
s-finiteness of every scheduled atom transition.

The generic induction below follows the list from left to right through
`definition73ForwardKernelComposition_append_singleton`.  Hence an appended
kernel acts last, and the child-before-parent execution direction fixed by
the schedule is unchanged.  The result applies uniformly to every bounded
prefix, including the zero prefix and the maximal prefix; in particular it
also covers a molecule with no atoms.

This production module proves only an s-finiteness statement.  It gives no
normalization,
compatibility support, schedule independence, atom deletion or reindexing,
chronological-window assertion, equation (7.15) selector, or Proposition 7.5
integral identity.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

variable {State : Type*} [MeasurableSpace State]

/-! ## Generic finite forward composition -/

/-- A finite forward composition is s-finite when every kernel in its exact
input list is s-finite.  Reverse list induction matches the frozen successor
equation: the newly appended transition is composed on the left and therefore
executes after the accumulated prefix. -/
theorem isSFiniteKernel_definition73ForwardKernelComposition
    (kernels : List (Kernel State State))
    (hkernels : ∀ kernel ∈ kernels, IsSFiniteKernel kernel) :
    IsSFiniteKernel (definition73ForwardKernelComposition kernels) := by
  induction kernels using List.reverseRecOn with
  | nil =>
      rw [definition73ForwardKernelComposition_nil]
      infer_instance
  | append_singleton kernels next ih =>
      have hprefix : ∀ kernel ∈ kernels, IsSFiniteKernel kernel := by
        intro kernel hkernel
        exact hkernels kernel (List.mem_append_left [next] hkernel)
      have hnext : IsSFiniteKernel next := by
        exact hkernels next (by simp)
      letI : IsSFiniteKernel
          (definition73ForwardKernelComposition kernels) :=
        ih hprefix
      letI : IsSFiniteKernel next := hnext
      rw [definition73ForwardKernelComposition_append_singleton]
      infer_instance

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Scheduled fixed-state specialization -/

/-- Every member of the literal `List.ofFn` schedule list is one of C343's
s-finite atom transitions.  This is the explicit representation bridge used
by both the prefix and full-composition proofs. -/
theorem isSFiniteKernel_of_mem_definition73ScheduledFixedStateKernelList
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (kernel : Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed))
    (hkernel : kernel ∈
      definition73ScheduledFixedStateKernelList presentations hpath schedule
        epsilon zFixed) :
    IsSFiniteKernel kernel := by
  simp only [definition73ScheduledFixedStateKernelList, List.mem_ofFn] at hkernel
  obtain ⟨index, rfl⟩ := hkernel
  exact isSFiniteKernel_definition73ScheduledFixedStateAtomKernel
    presentations hpath schedule epsilon zFixed index

/-- Every bounded scheduled prefix is s-finite.  Membership in `List.take`
is transported back to the exact full schedule list before applying the
pointwise atom theorem.  The statement includes the zero prefix and therefore
does not require the molecule carrier to be nonempty. -/
theorem isSFiniteKernel_definition73ScheduledFixedStatePrefixKernel
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1)) :
    IsSFiniteKernel
      (definition73ScheduledFixedStatePrefixKernel presentations hpath
        schedule epsilon zFixed count) := by
  unfold definition73ScheduledFixedStatePrefixKernel
  apply isSFiniteKernel_definition73ForwardKernelComposition
  intro kernel hkernel
  exact isSFiniteKernel_of_mem_definition73ScheduledFixedStateKernelList
    presentations hpath schedule epsilon zFixed kernel
      (List.mem_of_mem_take hkernel)

/-- The full child-before-parent scheduled fixed-state kernel is s-finite.
The proof uses the same literal list and does not change its execution order. -/
theorem isSFiniteKernel_definition73ScheduledFixedStateKernel
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    IsSFiniteKernel
      (definition73ScheduledFixedStateKernel presentations hpath schedule
        epsilon zFixed) := by
  unfold definition73ScheduledFixedStateKernel
  apply isSFiniteKernel_definition73ForwardKernelComposition
  intro kernel hkernel
  exact isSFiniteKernel_of_mem_definition73ScheduledFixedStateKernelList
    presentations hpath schedule epsilon zFixed kernel hkernel

end RawIncidence

end

end Boltzmann.Molecule
