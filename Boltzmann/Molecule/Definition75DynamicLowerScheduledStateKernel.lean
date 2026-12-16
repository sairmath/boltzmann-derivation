module

public import Boltzmann.Molecule.Definition75DynamicLowerStateKernel
public import Boltzmann.Molecule.Definition73ScheduledKernelSFinite
public import Boltzmann.Molecule.Definition75ScheduledDynamicLowerTime

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Proposition 7.5 boundary: scheduled dynamic-lower fixed-state kernels

Locked source: arXiv:2408.07818v3, Definition 7.3, equations
(7.13)--(7.15), Remark 7.4(3), and Proposition 7.5 proof parts 2--3,
printed pages 64--67.  C352 couples a measurable state-dependent lower
endpoint to one exact compatible atom-output/state mutation.  C678 supplies
the ambient-schedule lower endpoint: the first index reads `tMin`, while each
positive index reads the stored time of its immediate predecessor.  This
module instantiates those kernels at every schedule index and composes the
state-only kernels in the explicit child-before-parent order.

The output-kernel family retains its atom-dependent compatible carrier.  The
state-only family forgets that output only after C340's exact mutation and
therefore has one common fixed phase--time carrier suitable for `List.ofFn`
and forward composition.  The first-index bridge is an exact kernel equality
with the fixed-window implementation; no such equality is asserted at later
indices.

The scheduled lower endpoint here is still evaluated on the original fixed
ambient state carrier.  This module does not prove support propagation, does
not update `ellMin`, and performs no molecule deletion or reindexing.  It also
asserts no normalization, Markov property, physical selector, strict/closed
almost-everywhere bridge, full equation (7.15), or Proposition 7.5.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Dynamic compatible output at one schedule index -/

/-- The compatible atom-output kernel at one schedule index, restricted by
the literal closed window whose lower endpoint is read from C678's measurable
scheduled-lower function. -/
def definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      ((presentations (schedule.atomAt index)).Definition73CompatibleLocalPhaseTimeOutput
        zFixed) :=
  definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel
    (schedule.atomAt index) (presentations (schedule.atomAt index)) layers tau
      epsilon zFixed
      (definition75ScheduledDynamicLowerTime schedule tMin index)
      (measurable_definition75ScheduledDynamicLowerTime schedule tMin index)

/-- Selecting the unique schedule index of an atom recovers its exact
presentation and the scheduled lower function at that index.  The equality
is heterogeneous only because the compatible-output carrier is indexed by
the atom; `schedule.atomAt_indexOf` identifies those indices exactly. -/
@[simp]
theorem definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel_indexOf
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (atom : M.Atom) :
    HEq (definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel
        presentations schedule layers tau tMin epsilon zFixed
          (schedule.indexOf atom))
      (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        (presentations atom) layers tau epsilon zFixed
          (definition75ScheduledDynamicLowerTime schedule tMin
            (schedule.indexOf atom))
          (measurable_definition75ScheduledDynamicLowerTime schedule tMin
            (schedule.indexOf atom))) := by
  rw [definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel,
    schedule.atomAt_indexOf]

/-- At a first schedule index, C678's lower function is constant and the
dynamic output kernel is exactly C345's fixed-window output kernel. -/
theorem definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel_eq_fixed_of_val_eq_zero
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) (hzero : index.1 = 0) :
    definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel
        presentations schedule layers tau tMin epsilon zFixed index =
      (presentations (schedule.atomAt index)).definition75WindowedCompatibleAtomPhaseTimeKernel
        layers tau tMin
          epsilon zFixed := by
  unfold definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel
  ext state
  rw [definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_apply,
    (presentations (schedule.atomAt index)).definition75WindowedCompatibleAtomPhaseTimeKernel_apply,
    definition75ScheduledDynamicLowerTime_eq_tMin_of_val_eq_zero schedule tMin
      index state hzero]

/-- Exact dynamic-output fiber: the original compatible atom fiber is
restricted by the literal closed set with the scheduled lower endpoint
evaluated at the supplied state. -/
theorem definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel_apply
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel
        presentations schedule layers tau tMin epsilon zFixed index state =
      ((presentations (schedule.atomAt index)).definition73CompatibleAtomPhaseTimeKernel
        epsilon zFixed state).restrict
            ((presentations (schedule.atomAt index)).definition75ClosedInductionCompatibleOutputSet
              zFixed layers
                tau
                (definition75ScheduledDynamicLowerTime schedule tMin index
                  state)) := by
  exact
    definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_apply
      (schedule.atomAt index) (presentations (schedule.atomAt index)) layers
        tau epsilon zFixed
        (definition75ScheduledDynamicLowerTime schedule tMin index)
        (measurable_definition75ScheduledDynamicLowerTime schedule tMin index)
        state

/-- Exact nonnegative integral against the dynamic compatible output at one
schedule index. -/
theorem lintegral_definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (Q : (presentations (schedule.atomAt index)).Definition73CompatibleLocalPhaseTimeOutput
      zFixed → ℝ≥0∞) :
    ∫⁻ output, Q output
        ∂definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel
          presentations schedule layers tau tMin epsilon zFixed index state =
      ∫⁻ output in
          (presentations (schedule.atomAt index)).definition75ClosedInductionCompatibleOutputSet
            zFixed layers tau
              (definition75ScheduledDynamicLowerTime schedule tMin index
                state),
        Q output
        ∂(presentations (schedule.atomAt index)).definition73CompatibleAtomPhaseTimeKernel
          epsilon zFixed state := by
  exact
    lintegral_definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel
      (schedule.atomAt index) (presentations (schedule.atomAt index)) layers
        tau epsilon zFixed
        (definition75ScheduledDynamicLowerTime schedule tMin index)
        (measurable_definition75ScheduledDynamicLowerTime schedule tMin index)
        state Q

/-- Every schedule-indexed dynamic compatible output kernel is s-finite. -/
theorem isSFiniteKernel_definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    IsSFiniteKernel
      (definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel
        presentations schedule layers tau tMin epsilon zFixed index) := by
  exact
    isSFiniteKernel_definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel
      (schedule.atomAt index) (presentations (schedule.atomAt index)) layers
        tau epsilon zFixed
        (definition75ScheduledDynamicLowerTime schedule tMin index)
        (measurable_definition75ScheduledDynamicLowerTime schedule tMin index)

/-! ## Dynamic state-only update at one schedule index -/

/-- Apply C340's exact mutation to the dynamic compatible output at one
schedule index and then discard that local output. -/
def definition75DynamicLowerScheduledFixedStateAtomKernel {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed) :=
  definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel
    (schedule.atomAt index) (presentations (schedule.atomAt index)) hpath
      layers tau epsilon zFixed
      (definition75ScheduledDynamicLowerTime schedule tMin index)
      (measurable_definition75ScheduledDynamicLowerTime schedule tMin index)

/-- Selecting an atom's unique schedule index recovers its exact
dynamic-lower state-only update. -/
@[simp]
theorem definition75DynamicLowerScheduledFixedStateAtomKernel_indexOf
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (atom : M.Atom) :
    definition75DynamicLowerScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed (schedule.indexOf atom) =
      definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel atom
        (presentations atom) hpath layers tau epsilon zFixed
          (definition75ScheduledDynamicLowerTime schedule tMin
            (schedule.indexOf atom))
          (measurable_definition75ScheduledDynamicLowerTime schedule tMin
            (schedule.indexOf atom)) := by
  rw [definition75DynamicLowerScheduledFixedStateAtomKernel,
    schedule.atomAt_indexOf]

/-- At a first schedule index, the state-only dynamic update is exactly
C345's fixed-window state-only update. -/
theorem definition75DynamicLowerScheduledFixedStateAtomKernel_eq_fixed_of_val_eq_zero
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) (hzero : index.1 = 0) :
    definition75DynamicLowerScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index =
      (presentations (schedule.atomAt index)).definition75WindowedCompatibleAtomStateUpdateKernel
        hpath layers tau
          tMin epsilon zFixed := by
  unfold definition75DynamicLowerScheduledFixedStateAtomKernel
  ext state
  rw [definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel_apply,
    (presentations (schedule.atomAt index)).definition75WindowedCompatibleAtomStateUpdateKernel_apply,
    definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_apply,
    (presentations (schedule.atomAt index)).definition75WindowedCompatibleAtomPhaseTimeKernel_apply,
    definition75ScheduledDynamicLowerTime_eq_tMin_of_val_eq_zero schedule tMin
      index state hzero]

/-- Exact state-only fiber map at one schedule index.  The dynamic compatible
output is discarded only after the exact fixed-state mutation. -/
theorem definition75DynamicLowerScheduledFixedStateAtomKernel_apply {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index state =
      (definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel
        presentations schedule layers tau tMin epsilon zFixed index state).map
          (fun output ↦
            (presentations (schedule.atomAt index)).definition73UpdateFixedPhaseTimeState
              hpath zFixed
                (state, output)) := by
  exact
    definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel_apply
      (schedule.atomAt index) (presentations (schedule.atomAt index)) hpath
        layers tau epsilon zFixed
        (definition75ScheduledDynamicLowerTime schedule tMin index)
        (measurable_definition75ScheduledDynamicLowerTime schedule tMin index)
        state

/-- Exact nonnegative-integral formula for one schedule-indexed dynamic
state-only update. -/
theorem lintegral_definition75DynamicLowerScheduledFixedStateAtomKernel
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
    ∫⁻ next, Q next
        ∂definition75DynamicLowerScheduledFixedStateAtomKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index state =
      ∫⁻ output,
        Q ((presentations (schedule.atomAt index)).definition73UpdateFixedPhaseTimeState
          hpath zFixed
            (state, output))
        ∂definition75DynamicLowerScheduledCompatibleAtomPhaseTimeKernel
          presentations schedule layers tau tMin epsilon zFixed index state := by
  exact
    lintegral_definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel
      (schedule.atomAt index) (presentations (schedule.atomAt index)) hpath
        layers tau epsilon zFixed
        (definition75ScheduledDynamicLowerTime schedule tMin index)
        (measurable_definition75ScheduledDynamicLowerTime schedule tMin index)
        state hQ

/-- Every schedule-indexed dynamic state-only update is s-finite. -/
theorem isSFiniteKernel_definition75DynamicLowerScheduledFixedStateAtomKernel
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    IsSFiniteKernel
      (definition75DynamicLowerScheduledFixedStateAtomKernel presentations
        hpath schedule layers tau tMin epsilon zFixed index) := by
  exact
    isSFiniteKernel_definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel
      (schedule.atomAt index) (presentations (schedule.atomAt index)) hpath
        layers tau epsilon zFixed
        (definition75ScheduledDynamicLowerTime schedule tMin index)
        (measurable_definition75ScheduledDynamicLowerTime schedule tMin index)

/-! ## Exact child-before-parent list representation -/

/-- Enumerate the dynamic-lower state transitions in increasing schedule
index.  This `List.ofFn` is the exact representation bridge from the finite
atom schedule to C338's forward kernel composition. -/
def definition75DynamicLowerScheduledFixedStateKernelList {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    List (Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed)) :=
  List.ofFn fun index ↦
    definition75DynamicLowerScheduledFixedStateAtomKernel presentations hpath
      schedule layers tau tMin epsilon zFixed index

@[simp]
theorem definition75DynamicLowerScheduledFixedStateKernelList_length {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    (definition75DynamicLowerScheduledFixedStateKernelList presentations hpath
      schedule layers tau tMin epsilon zFixed).length = M.atomCount := by
  simp [definition75DynamicLowerScheduledFixedStateKernelList]

/-- The kernel at list position `index` is literally the dynamic-lower
transition for `schedule.atomAt index`, with all ambient data unchanged. -/
@[simp]
theorem definition75DynamicLowerScheduledFixedStateKernelList_get {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin
      (definition75DynamicLowerScheduledFixedStateKernelList presentations
        hpath schedule layers tau tMin epsilon zFixed).length) :
    (definition75DynamicLowerScheduledFixedStateKernelList presentations hpath
      schedule layers tau tMin epsilon zFixed).get index =
      definition75DynamicLowerScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed
          ⟨index.1, by simpa using index.2⟩ := by
  simp [definition75DynamicLowerScheduledFixedStateKernelList]

/-- Every member of the exact dynamic-lower schedule list is one of the
s-finite atom transitions above.  No termwise fact is inferred from an
aggregate identity. -/
theorem isSFiniteKernel_of_mem_definition75DynamicLowerScheduledFixedStateKernelList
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
      definition75DynamicLowerScheduledFixedStateKernelList presentations
        hpath schedule layers tau tMin epsilon zFixed) :
    IsSFiniteKernel kernel := by
  simp only [definition75DynamicLowerScheduledFixedStateKernelList,
    List.mem_ofFn] at hkernel
  obtain ⟨index, rfl⟩ := hkernel
  exact
    isSFiniteKernel_definition75DynamicLowerScheduledFixedStateAtomKernel
      presentations hpath schedule layers tau tMin epsilon zFixed index

/-! ## Bounded dynamic-lower prefixes -/

/-- Execute the first `count` entries of the exact dynamic-lower schedule
list.  The bounded count carrier includes both the empty and full prefixes. -/
def definition75DynamicLowerScheduledFixedStatePrefixKernel {d : ℕ}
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
    ((definition75DynamicLowerScheduledFixedStateKernelList presentations
      hpath schedule layers tau tMin epsilon zFixed).take count.1)

/-- The zero prefix executes no atom transition. -/
@[simp]
theorem definition75DynamicLowerScheduledFixedStatePrefixKernel_zero {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
        hpath schedule layers tau tMin epsilon zFixed
        (0 : Fin (M.atomCount + 1)) = Kernel.id := by
  simp [definition75DynamicLowerScheduledFixedStatePrefixKernel]

/-- Advancing one prefix position appends exactly the dynamic-lower
transition at `index`.  The appended current transition acts after the
earlier prefix, preserving child-before-parent schedule execution. -/
theorem definition75DynamicLowerScheduledFixedStatePrefixKernel_succ {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount) :
    definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
        hpath schedule layers tau tMin epsilon zFixed index.succ =
      definition75DynamicLowerScheduledFixedStateAtomKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index ∘ₖ
        definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index.castSucc := by
  let kernels :=
    definition75DynamicLowerScheduledFixedStateKernelList presentations hpath
      schedule layers tau tMin epsilon zFixed
  have hindex : index.1 < kernels.length := by
    unfold kernels
    rw [definition75DynamicLowerScheduledFixedStateKernelList_length]
    exact index.2
  have htake :
      kernels.take index.1 ++ [kernels[index.1]] =
        kernels.take (index.1 + 1) :=
    List.take_concat_get' kernels index.1 hindex
  have hget :
      kernels[index.1] =
        definition75DynamicLowerScheduledFixedStateAtomKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index := by
    simp [kernels,
      definition75DynamicLowerScheduledFixedStateKernelList]
  rw [definition75DynamicLowerScheduledFixedStatePrefixKernel,
    definition75DynamicLowerScheduledFixedStatePrefixKernel]
  change definition73ForwardKernelComposition
      (kernels.take (index.1 + 1)) = _
  rw [← htake,
    definition73ForwardKernelComposition_append_singleton, hget]
  rfl

/-- Exact successor fiber: first execute the earlier child-before-parent
prefix, then bind the current dynamic-lower transition. -/
theorem definition75DynamicLowerScheduledFixedStatePrefixKernel_succ_apply
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
        hpath schedule layers tau tMin epsilon zFixed index.succ state =
      (definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
        hpath schedule layers tau tMin epsilon zFixed index.castSucc state).bind
          (definition75DynamicLowerScheduledFixedStateAtomKernel presentations
            hpath schedule layers tau tMin epsilon zFixed index) := by
  rw [definition75DynamicLowerScheduledFixedStatePrefixKernel_succ,
    Kernel.comp_apply]

/-- The successor nonnegative-integral formula records the same direction:
the current transition is integrated inside and the earlier prefix outside. -/
theorem lintegral_definition75DynamicLowerScheduledFixedStatePrefixKernel_succ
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
        ∂definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index.succ state =
      ∫⁻ middle,
        ∫⁻ final, Q final
          ∂definition75DynamicLowerScheduledFixedStateAtomKernel presentations
            hpath schedule layers tau tMin epsilon zFixed index middle
        ∂definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index.castSucc state := by
  rw [definition75DynamicLowerScheduledFixedStatePrefixKernel_succ,
    Kernel.lintegral_comp
      (definition75DynamicLowerScheduledFixedStateAtomKernel presentations
        hpath schedule layers tau tMin epsilon zFixed index)
      (definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
        hpath schedule layers tau tMin epsilon zFixed index.castSucc) state hQ]

/-- Every bounded prefix of the exact dynamic-lower schedule list is
s-finite. -/
theorem isSFiniteKernel_definition75DynamicLowerScheduledFixedStatePrefixKernel
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1)) :
    IsSFiniteKernel
      (definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
        hpath schedule layers tau tMin epsilon zFixed count) := by
  unfold definition75DynamicLowerScheduledFixedStatePrefixKernel
  apply isSFiniteKernel_definition73ForwardKernelComposition
  intro kernel hkernel
  exact
    isSFiniteKernel_of_mem_definition75DynamicLowerScheduledFixedStateKernelList
      presentations hpath schedule layers tau tMin epsilon zFixed kernel
        (List.mem_of_mem_take hkernel)

/-! ## Full dynamic-lower scheduled composition -/

/-- Execute every dynamic-lower state transition in the exact
child-before-parent schedule list. -/
def definition75DynamicLowerScheduledFixedStateKernel {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed) :=
  definition73ForwardKernelComposition
    (definition75DynamicLowerScheduledFixedStateKernelList presentations hpath
      schedule layers tau tMin epsilon zFixed)

/-- The full dynamic-lower scheduled kernel is the maximal valid prefix. -/
theorem definition75DynamicLowerScheduledFixedStateKernel_eq_lastPrefix
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed =
      definition75DynamicLowerScheduledFixedStatePrefixKernel presentations
        hpath schedule layers tau tMin epsilon zFixed
          (Fin.last M.atomCount) := by
  unfold definition75DynamicLowerScheduledFixedStateKernel
    definition75DynamicLowerScheduledFixedStatePrefixKernel
  let kernels :=
    definition75DynamicLowerScheduledFixedStateKernelList presentations hpath
      schedule layers tau tMin epsilon zFixed
  change definition73ForwardKernelComposition kernels =
    definition73ForwardKernelComposition (kernels.take M.atomCount)
  have hlength : kernels.length = M.atomCount := by
    exact definition75DynamicLowerScheduledFixedStateKernelList_length
      presentations hpath schedule layers tau tMin epsilon zFixed
  rw [← hlength, List.take_length]

/-- The full child-before-parent dynamic-lower scheduled kernel is s-finite. -/
theorem isSFiniteKernel_definition75DynamicLowerScheduledFixedStateKernel
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    IsSFiniteKernel
      (definition75DynamicLowerScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed) := by
  unfold definition75DynamicLowerScheduledFixedStateKernel
  apply isSFiniteKernel_definition73ForwardKernelComposition
  intro kernel hkernel
  exact
    isSFiniteKernel_of_mem_definition75DynamicLowerScheduledFixedStateKernelList
      presentations hpath schedule layers tau tMin epsilon zFixed kernel hkernel

end RawIncidence

end

end Boltzmann.Molecule
