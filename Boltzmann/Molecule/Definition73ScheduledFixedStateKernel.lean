module

public import Boltzmann.Molecule.Definition73FixedStateMutation

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Definition 7.3: scheduled composition on the fixed phase--time state

Locked source: arXiv:2408.07818v3, Definition 7.3, Remark 7.4(3), and
Proposition 7.5 proof parts 2--3, printed pages 64--67.  The paper temporarily
chooses a total atom order extending the child-before-parent order and then
removes the smallest atom first.  This production module supplies the
corresponding finite list of state-only kernels in the explicit order selected
by a `Definition73AtomLinearization`.

A complete branch-presentation family and `LinePathWellFormed` are explicit
inputs.  The latter is needed by every compatible fixed-state mutation.  The
list uses `schedule.atomAt 0`, then `schedule.atomAt 1`, and so on; C336 proves
that every proper descendant has the smaller index.  C338's forward
composition therefore executes descendants before parents.

The compatible local-output restriction remains present at every step and
may lose mass.  No compatibility-support, normalization, Markov,
schedule-independence, `Delta_n`, equation (7.15), or Proposition 7.5 claim is
made here.  In particular, every prefix still uses the original molecule and
state carrier: this file does not implement the atom deletion/reindexing in
the induction proof, and it does not restrict generated times to a
chronological sector or a layer window.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence

variable {M : RawIncidence}

/-! ## The state-only transition at one scheduled atom -/

/-- The compatible fixed-state transition belonging to one literal schedule
index.  The common state carrier is what permits kernels with atom-dependent
compatible-output subtypes to be composed after those outputs are discarded.
-/
def definition73ScheduledFixedStateAtomKernel {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed) :=
  (presentations (schedule.atomAt index)).definition73CompatibleAtomStateUpdateKernel
    hpath epsilon zFixed

/-- Selecting the unique schedule index of an atom recovers exactly that
atom's presentation-dependent transition. -/
@[simp]
theorem definition73ScheduledFixedStateAtomKernel_indexOf {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (atom : M.Atom) :
    definition73ScheduledFixedStateAtomKernel presentations hpath schedule
        epsilon zFixed (schedule.indexOf atom) =
      (presentations atom).definition73CompatibleAtomStateUpdateKernel
        hpath epsilon zFixed := by
  rw [definition73ScheduledFixedStateAtomKernel,
    schedule.atomAt_indexOf]

/-- Every scheduled atom transition is s-finite. -/
theorem isSFiniteKernel_definition73ScheduledFixedStateAtomKernel {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    IsSFiniteKernel
      (definition73ScheduledFixedStateAtomKernel presentations hpath schedule
        epsilon zFixed index) := by
  exact (presentations (schedule.atomAt index))
    |>.isSFiniteKernel_definition73CompatibleAtomStateUpdateKernel
      hpath epsilon zFixed

/-! ## The literal child-to-parent kernel list -/

/-- Enumerate the state-only atom transitions in increasing schedule index.
`List.ofFn` fixes the representation bridge from the explicit `Fin`
enumeration to the list consumed by C338's forward composition. -/
def definition73ScheduledFixedStateKernelList {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    List (Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed)) :=
  List.ofFn fun index ↦
    definition73ScheduledFixedStateAtomKernel presentations hpath schedule
      epsilon zFixed index

@[simp]
theorem definition73ScheduledFixedStateKernelList_length {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    (definition73ScheduledFixedStateKernelList presentations hpath schedule
      epsilon zFixed).length = M.atomCount := by
  simp [definition73ScheduledFixedStateKernelList]

/-- The kernel at list position `index` is literally the transition selected
by `schedule.atomAt index`. -/
@[simp]
theorem definition73ScheduledFixedStateKernelList_get {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin
      (definition73ScheduledFixedStateKernelList presentations hpath schedule
        epsilon zFixed).length) :
    (definition73ScheduledFixedStateKernelList presentations hpath schedule
      epsilon zFixed).get index =
      definition73ScheduledFixedStateAtomKernel presentations hpath schedule
        epsilon zFixed
          ⟨index.1, by
            simpa using index.2⟩ := by
  simp [definition73ScheduledFixedStateKernelList]

/-! ## Prefixes and the full scheduled composition -/

/-- Execute the first `prefix` entries of the explicit scheduled kernel
list.  The prefix carrier `Fin (atomCount + 1)` includes both zero and the
full length while preventing an out-of-range cut. -/
def definition73ScheduledFixedStatePrefixKernel {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1)) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed) :=
  definition73ForwardKernelComposition
    ((definition73ScheduledFixedStateKernelList presentations hpath schedule
      epsilon zFixed).take count.1)

/-- The zero prefix executes no atom transition. -/
@[simp]
theorem definition73ScheduledFixedStatePrefixKernel_zero {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition73ScheduledFixedStatePrefixKernel presentations hpath schedule
        epsilon zFixed (0 : Fin (M.atomCount + 1)) = Kernel.id := by
  simp [definition73ScheduledFixedStatePrefixKernel]

/-- Advancing from the prefix before `index` to the prefix after it appends
exactly that atom transition.  C338's composition convention makes the
appended transition execute last. -/
theorem definition73ScheduledFixedStatePrefixKernel_succ {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    definition73ScheduledFixedStatePrefixKernel presentations hpath schedule
        epsilon zFixed index.succ =
      definition73ScheduledFixedStateAtomKernel presentations hpath schedule
          epsilon zFixed index ∘ₖ
        definition73ScheduledFixedStatePrefixKernel presentations hpath
          schedule epsilon zFixed index.castSucc := by
  let kernels := definition73ScheduledFixedStateKernelList presentations
    hpath schedule epsilon zFixed
  have hindex : index.1 < kernels.length := by
    unfold kernels
    rw [definition73ScheduledFixedStateKernelList_length]
    exact index.2
  have htake :
      kernels.take index.1 ++ [kernels[index.1]] =
        kernels.take (index.1 + 1) :=
    List.take_concat_get' kernels index.1 hindex
  have hget :
      kernels[index.1] =
        definition73ScheduledFixedStateAtomKernel presentations hpath schedule
          epsilon zFixed index := by
    simp [kernels, definition73ScheduledFixedStateKernelList]
  rw [definition73ScheduledFixedStatePrefixKernel,
    definition73ScheduledFixedStatePrefixKernel]
  change definition73ForwardKernelComposition
      (kernels.take (index.1 + 1)) = _
  rw [← htake,
    definition73ForwardKernelComposition_append_singleton, hget]
  rfl

/-- Exact successor fiber: first execute the earlier schedule prefix, then
bind the state transition at `index`. -/
theorem definition73ScheduledFixedStatePrefixKernel_succ_apply {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition73ScheduledFixedStatePrefixKernel presentations hpath schedule
        epsilon zFixed index.succ state =
      (definition73ScheduledFixedStatePrefixKernel presentations hpath
        schedule epsilon zFixed index.castSucc state).bind
          (definition73ScheduledFixedStateAtomKernel presentations hpath
            schedule epsilon zFixed index) := by
  rw [definition73ScheduledFixedStatePrefixKernel_succ,
    Kernel.comp_apply]

/-- The successor nonnegative-integral formula records the same execution
direction: integrate the new atom transition inside and the earlier prefix
outside. -/
theorem lintegral_definition73ScheduledFixedStatePrefixKernel_succ {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    {Q : Definition73FixedPhaseTimeState d M zFixed → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ final, Q final
        ∂definition73ScheduledFixedStatePrefixKernel presentations hpath
          schedule epsilon zFixed index.succ state =
      ∫⁻ middle,
        ∫⁻ final, Q final
          ∂definition73ScheduledFixedStateAtomKernel presentations hpath
            schedule epsilon zFixed index middle
        ∂definition73ScheduledFixedStatePrefixKernel presentations hpath
          schedule epsilon zFixed index.castSucc state := by
  rw [definition73ScheduledFixedStatePrefixKernel_succ,
    Kernel.lintegral_comp
      (definition73ScheduledFixedStateAtomKernel presentations hpath schedule
        epsilon zFixed index)
      (definition73ScheduledFixedStatePrefixKernel presentations hpath
        schedule epsilon zFixed index.castSucc) state hQ]

/-- The full scheduled kernel executes every entry of the explicit list. -/
def definition73ScheduledFixedStateKernel {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed) :=
  definition73ForwardKernelComposition
    (definition73ScheduledFixedStateKernelList presentations hpath schedule
      epsilon zFixed)

/-- The full scheduled kernel is the maximal valid prefix. -/
theorem definition73ScheduledFixedStateKernel_eq_lastPrefix {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (epsilon : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition73ScheduledFixedStateKernel presentations hpath schedule
        epsilon zFixed =
      definition73ScheduledFixedStatePrefixKernel presentations hpath schedule
        epsilon zFixed (Fin.last M.atomCount) := by
  unfold definition73ScheduledFixedStateKernel
    definition73ScheduledFixedStatePrefixKernel
  let kernels := definition73ScheduledFixedStateKernelList presentations
    hpath schedule epsilon zFixed
  change definition73ForwardKernelComposition kernels =
    definition73ForwardKernelComposition (kernels.take M.atomCount)
  have hlength : kernels.length = M.atomCount := by
    exact definition73ScheduledFixedStateKernelList_length presentations
      hpath schedule epsilon zFixed
  rw [← hlength, List.take_length]

end RawIncidence

end

end Boltzmann.Molecule
