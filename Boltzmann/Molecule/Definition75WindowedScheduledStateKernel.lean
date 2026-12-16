module

public import Boltzmann.Molecule.Definition73ScheduledKernelSFinite
public import Boltzmann.Molecule.Definition75WindowedAtomStateKernel

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Proposition 7.5 boundary: scheduled closed-window fixed-state kernels

Locked source: arXiv:2408.07818v3, Definition 7.3, equations
(7.13)--(7.15), Remark 7.4(3), and Proposition 7.5 proof parts 2--3,
printed pages 64--67.  This module places C345's literal closed-window
state-only transition at every index of C336's child-before-parent atom
schedule and composes the resulting exact `List.ofFn` in C338's forward
direction.

Every transition retains the same explicit molecule, branch-presentation
family, line-path witness, layer data, positive layer width, lower endpoint,
hard-sphere scale, and fixed nonempty-end configuration.  In
particular, the time restriction at schedule index `i` is exactly
`definition75ClosedInductionTimeWindow layers tau (schedule.atomAt i) tMin`.
No endpoint is silently changed and the closed window is not replaced by an
ambient almost-everywhere strict window.

This is deliberately not the recursive construction in the paper.  The
paper's induction deletes the selected atom, reindexes the remaining
molecule, and updates the lower time endpoint.  Here `tMin` is fixed across
the whole list, the original state carrier is retained, and there is no
physical-event selector.  Consequently this module asserts no physical
`1_col` identification, dynamic-`tMin` recursion, deletion or reindexing,
normalization, Markov property, schedule independence, full equation (7.15),
or Proposition 7.5.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence

variable {M : RawIncidence}

/-! ## One literal closed-window transition at a schedule index -/

/-- The closed-window fixed-state transition belonging to one literal
schedule index.  The schedule supplies the atom; all analytic and geometric
parameters are retained explicitly and unchanged. -/
def definition75WindowedScheduledFixedStateAtomKernel {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed) :=
  (presentations (schedule.atomAt index))
    |>.definition75WindowedCompatibleAtomStateUpdateKernel
      hpath layers tau tMin epsilon zFixed

/-- Selecting the unique schedule index of an atom recovers exactly that
atom's closed-window state transition, including its atom-dependent literal
closed interval and collision/overlap kind. -/
@[simp]
theorem definition75WindowedScheduledFixedStateAtomKernel_indexOf {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (atom : M.Atom) :
    definition75WindowedScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed (schedule.indexOf atom) =
      (presentations atom).definition75WindowedCompatibleAtomStateUpdateKernel
          hpath layers tau tMin epsilon zFixed := by
  rw [definition75WindowedScheduledFixedStateAtomKernel,
    schedule.atomAt_indexOf]

/-- Every literal scheduled closed-window atom transition is s-finite. -/
theorem isSFiniteKernel_definition75WindowedScheduledFixedStateAtomKernel
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    IsSFiniteKernel
      (definition75WindowedScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index) := by
  exact (presentations (schedule.atomAt index))
    |>.isSFiniteKernel_definition75WindowedCompatibleAtomStateUpdateKernel
      hpath layers tau tMin epsilon zFixed

/-! ## Exact child-before-parent list representation -/

/-- Enumerate the closed-window state transitions in increasing schedule
index.  This `List.ofFn` is the explicit bridge from the finite atom schedule
to the list consumed by forward kernel composition. -/
def definition75WindowedScheduledFixedStateKernelList {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    List (Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed)) :=
  List.ofFn fun index ↦
    definition75WindowedScheduledFixedStateAtomKernel presentations hpath
      schedule layers tau tMin epsilon zFixed index

@[simp]
theorem definition75WindowedScheduledFixedStateKernelList_length {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    (definition75WindowedScheduledFixedStateKernelList presentations hpath
      schedule layers tau tMin epsilon zFixed).length = M.atomCount := by
  simp [definition75WindowedScheduledFixedStateKernelList]

/-- The kernel at list position `index` is literally the windowed transition
for `schedule.atomAt index`. -/
@[simp]
theorem definition75WindowedScheduledFixedStateKernelList_get {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin
      (definition75WindowedScheduledFixedStateKernelList presentations hpath
        schedule layers tau tMin epsilon zFixed).length) :
    (definition75WindowedScheduledFixedStateKernelList presentations hpath
      schedule layers tau tMin epsilon zFixed).get index =
      definition75WindowedScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed
          ⟨index.1, by simpa using index.2⟩ := by
  simp [definition75WindowedScheduledFixedStateKernelList]

/-- Every member of the exact windowed schedule list is one of the s-finite
atom transitions above.  This is the representation bridge used by the
prefix and full-composition proofs. -/
theorem isSFiniteKernel_of_mem_definition75WindowedScheduledFixedStateKernelList
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (kernel : Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed))
    (hkernel : kernel ∈
      definition75WindowedScheduledFixedStateKernelList presentations hpath
        schedule layers tau tMin epsilon zFixed) :
    IsSFiniteKernel kernel := by
  simp only [definition75WindowedScheduledFixedStateKernelList,
    List.mem_ofFn] at hkernel
  obtain ⟨index, rfl⟩ := hkernel
  exact
    isSFiniteKernel_definition75WindowedScheduledFixedStateAtomKernel
      presentations hpath schedule layers tau tMin epsilon zFixed index

/-! ## Bounded prefixes -/

/-- Execute the first `count` entries of the exact windowed schedule list.
The `Fin (atomCount + 1)` carrier contains both the empty prefix and the full
prefix while making an out-of-range cut impossible. -/
def definition75WindowedScheduledFixedStatePrefixKernel {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1)) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed) :=
  definition73ForwardKernelComposition
    ((definition75WindowedScheduledFixedStateKernelList presentations hpath
      schedule layers tau tMin epsilon zFixed).take count.1)

/-- The zero prefix executes no atom transition. -/
@[simp]
theorem definition75WindowedScheduledFixedStatePrefixKernel_zero {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition75WindowedScheduledFixedStatePrefixKernel presentations hpath
        schedule layers tau tMin epsilon zFixed
        (0 : Fin (M.atomCount + 1)) = Kernel.id := by
  simp [definition75WindowedScheduledFixedStatePrefixKernel]

/-- Advancing one prefix position appends exactly the closed-window
transition at `index`.  C338's convention makes that appended transition act
after the earlier prefix, preserving child-before-parent execution. -/
theorem definition75WindowedScheduledFixedStatePrefixKernel_succ {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    definition75WindowedScheduledFixedStatePrefixKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index.succ =
      definition75WindowedScheduledFixedStateAtomKernel presentations hpath
          schedule layers tau tMin epsilon zFixed index ∘ₖ
        definition75WindowedScheduledFixedStatePrefixKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index.castSucc := by
  let kernels :=
    definition75WindowedScheduledFixedStateKernelList presentations hpath
      schedule layers tau tMin epsilon zFixed
  have hindex : index.1 < kernels.length := by
    unfold kernels
    rw [definition75WindowedScheduledFixedStateKernelList_length]
    exact index.2
  have htake :
      kernels.take index.1 ++ [kernels[index.1]] =
        kernels.take (index.1 + 1) :=
    List.take_concat_get' kernels index.1 hindex
  have hget :
      kernels[index.1] =
        definition75WindowedScheduledFixedStateAtomKernel presentations hpath
          schedule layers tau tMin epsilon zFixed index := by
    simp [kernels, definition75WindowedScheduledFixedStateKernelList]
  rw [definition75WindowedScheduledFixedStatePrefixKernel,
    definition75WindowedScheduledFixedStatePrefixKernel]
  change definition73ForwardKernelComposition
      (kernels.take (index.1 + 1)) = _
  rw [← htake,
    definition73ForwardKernelComposition_append_singleton, hget]
  rfl

/-- Exact successor fiber: first execute the earlier child-before-parent
prefix, then bind the closed-window transition at `index`. -/
theorem definition75WindowedScheduledFixedStatePrefixKernel_succ_apply
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75WindowedScheduledFixedStatePrefixKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index.succ state =
      (definition75WindowedScheduledFixedStatePrefixKernel presentations
        hpath schedule layers tau tMin epsilon zFixed index.castSucc state).bind
          (definition75WindowedScheduledFixedStateAtomKernel presentations
            hpath schedule layers tau tMin epsilon zFixed index) := by
  rw [definition75WindowedScheduledFixedStatePrefixKernel_succ,
    Kernel.comp_apply]

/-- The successor nonnegative-integral formula freezes the same execution
direction: the newly appended atom transition is integrated inside and the
earlier prefix outside. -/
theorem lintegral_definition75WindowedScheduledFixedStatePrefixKernel_succ
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    {Q : Definition73FixedPhaseTimeState d M zFixed → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ final, Q final
        ∂definition75WindowedScheduledFixedStatePrefixKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index.succ state =
      ∫⁻ middle,
        ∫⁻ final, Q final
          ∂definition75WindowedScheduledFixedStateAtomKernel presentations
            hpath schedule layers tau tMin epsilon zFixed index middle
        ∂definition75WindowedScheduledFixedStatePrefixKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index.castSucc state := by
  rw [definition75WindowedScheduledFixedStatePrefixKernel_succ,
    Kernel.lintegral_comp
      (definition75WindowedScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index)
      (definition75WindowedScheduledFixedStatePrefixKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index.castSucc) state hQ]

/-- Every bounded prefix of the exact windowed schedule list is s-finite. -/
theorem isSFiniteKernel_definition75WindowedScheduledFixedStatePrefixKernel
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1)) :
    IsSFiniteKernel
      (definition75WindowedScheduledFixedStatePrefixKernel presentations hpath
        schedule layers tau tMin epsilon zFixed count) := by
  unfold definition75WindowedScheduledFixedStatePrefixKernel
  apply isSFiniteKernel_definition73ForwardKernelComposition
  intro kernel hkernel
  exact
    isSFiniteKernel_of_mem_definition75WindowedScheduledFixedStateKernelList
      presentations hpath schedule layers tau tMin epsilon zFixed kernel
        (List.mem_of_mem_take hkernel)

/-! ## Full fixed-parameter scheduled composition -/

/-- Execute every closed-window state transition in the exact
child-before-parent schedule list. -/
def definition75WindowedScheduledFixedStateKernel {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed) :=
  definition73ForwardKernelComposition
    (definition75WindowedScheduledFixedStateKernelList presentations hpath
      schedule layers tau tMin epsilon zFixed)

/-- The full fixed-parameter scheduled kernel is the maximal valid prefix. -/
theorem definition75WindowedScheduledFixedStateKernel_eq_lastPrefix {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition75WindowedScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed =
      definition75WindowedScheduledFixedStatePrefixKernel presentations hpath
        schedule layers tau tMin epsilon zFixed (Fin.last M.atomCount) := by
  unfold definition75WindowedScheduledFixedStateKernel
    definition75WindowedScheduledFixedStatePrefixKernel
  let kernels :=
    definition75WindowedScheduledFixedStateKernelList presentations hpath
      schedule layers tau tMin epsilon zFixed
  change definition73ForwardKernelComposition kernels =
    definition73ForwardKernelComposition (kernels.take M.atomCount)
  have hlength : kernels.length = M.atomCount := by
    exact definition75WindowedScheduledFixedStateKernelList_length
      presentations hpath schedule layers tau tMin epsilon zFixed
  rw [← hlength, List.take_length]

/-- The full fixed-parameter child-before-parent windowed scheduled kernel is
s-finite. -/
theorem isSFiniteKernel_definition75WindowedScheduledFixedStateKernel
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    IsSFiniteKernel
      (definition75WindowedScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed) := by
  unfold definition75WindowedScheduledFixedStateKernel
  apply isSFiniteKernel_definition73ForwardKernelComposition
  intro kernel hkernel
  exact
    isSFiniteKernel_of_mem_definition75WindowedScheduledFixedStateKernelList
      presentations hpath schedule layers tau tMin epsilon zFixed kernel hkernel

end RawIncidence

end

end Boltzmann.Molecule
