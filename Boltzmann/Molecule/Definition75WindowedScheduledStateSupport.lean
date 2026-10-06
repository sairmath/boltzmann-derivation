module

public import Boltzmann.Molecule.Definition75WindowedAtomStateSupport
public import Boltzmann.Molecule.Definition75WindowedPrefixStateInvariant
public import Boltzmann.Molecule.Definition75WindowedScheduledStateKernel

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Proposition 7.5 boundary: support of fixed-parameter scheduled window kernels

Locked source: arXiv:2408.07818v3, Definition 7.3, equations
(7.13)--(7.15), Remark 7.4(3), and Proposition 7.5 proof parts 2--3,
printed pages 64--67.  This production module combines the fixed-parameter
scheduled kernels
with the exact prefix-state invariant.  At each successor, the current atom's
window support comes from the one-atom support theorem, while preservation of
every earlier coordinate is proved through the pointwise mutation theorem for
the preceding prefix.  The two facts are combined only after the exact
successor-set decomposition; no termwise conclusion is inferred from an
aggregate measure identity.

The induction then proves that every bounded scheduled prefix is concentrated
on its corresponding stored-time invariant.  The maximal prefix is identified
with the set on which every schedule atom, equivalently every actual atom, has
its stored time in its own literal closed induction window.

Every statement keeps the original fixed phase--time carrier and one common
lower endpoint `tMin`.  The support masses equal the corresponding full fiber
masses, but those masses are not asserted to be one: compatibility and window
restriction may lose mass.  There is no Markov or normalization claim, no
physical event selector, no dynamic atom deletion or reindexing, no schedule
independence, and no equation (7.15) or Proposition 7.5 conclusion.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence

open Definition73AtomBranchPresentation

variable {M : RawIncidence}

/-! ## Support of one scheduled successor transition -/

/-- C673's one-atom support theorem, transported through the exact scheduled
atom-kernel wrapper.  It controls only the newly processed atom coordinate. -/
theorem definition75WindowedScheduledFixedStateAtomKernel_apply_compl_storedAtomTimeWindowSet
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75WindowedScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index state
      (definition75StoredAtomTimeWindowSet layers tau
        (schedule.atomAt index) tMin zFixed)ᶜ = 0 := by
  unfold definition75WindowedScheduledFixedStateAtomKernel
  exact
    (presentations (schedule.atomAt index))
      |>.definition75WindowedCompatibleAtomStateUpdateKernel_apply_compl_storedAtomTimeWindowSet
        hpath layers tau tMin epsilon zFixed state

/-- If the input already satisfies the earlier schedule prefix, then the
one-atom transition gives zero mass to states violating that same prefix.
For each retained compatible output, C674's pointwise successor theorem first
proves the full successor invariant; its old-prefix component is then read
off explicitly.  The windowed output restriction is used at the measure level. -/
theorem definition75WindowedScheduledFixedStateAtomKernel_apply_compl_oldPrefix_of_mem
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (hstate : state ∈
      definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed index.castSucc) :
    definition75WindowedScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index state
      (definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed index.castSucc)ᶜ = 0 := by
  let presentation := presentations (schedule.atomAt index)
  let oldSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
    definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
      tMin zFixed index.castSucc
  let outputSet : Set
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :=
    presentation.definition75ClosedInductionCompatibleOutputSet
      zFixed layers tau tMin
  let update :
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed →
        Definition73FixedPhaseTimeState d M zFixed :=
    fun output ↦
      presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
        (state, output)
  have hold : MeasurableSet oldSet :=
    measurableSet_definition75WindowedScheduledFixedStatePrefixSet
      schedule layers tau tMin zFixed index.castSucc
  have houtput : MeasurableSet outputSet :=
    presentation.measurableSet_definition75ClosedInductionCompatibleOutputSet
      zFixed layers tau tMin
  have hupdate : Measurable update :=
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed).comp (measurable_const.prodMk measurable_id)
  have hpreimage : MeasurableSet (update ⁻¹' oldSetᶜ) :=
    hold.compl.preimage hupdate
  have hempty : (update ⁻¹' oldSetᶜ) ∩ outputSet = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro output hmember
    have hnotOld : update output ∉ oldSet := hmember.1
    have houtputTime : output.1.2 ∈
        definition75ClosedInductionTimeWindow layers tau
          (schedule.atomAt index) tMin := by
      exact
        (presentation.mem_definition75ClosedInductionCompatibleOutputSet_iff).mp
          hmember.2
    have hsucc : update output ∈
        definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
          tMin zFixed index.succ := by
      exact
        definition73UpdateFixedPhaseTimeState_mem_windowedScheduledPrefix_succ
          presentations hpath schedule layers tau tMin zFixed index state
            output hstate houtputTime
    have hpreserved : update output ∈ oldSet := by
      exact
        (mem_definition75WindowedScheduledFixedStatePrefixSet_succ_iff
          schedule layers tau tMin zFixed index (update output)).mp hsucc |>.1
    exact hnotOld hpreserved
  change
    presentation.definition75WindowedCompatibleAtomStateUpdateKernel
        hpath layers tau tMin epsilon zFixed state oldSetᶜ = 0
  rw [presentation.definition75WindowedCompatibleAtomStateUpdateKernel_apply
      hpath layers tau tMin epsilon zFixed state,
    Measure.map_apply hupdate hold.compl,
    presentation.definition75WindowedCompatibleAtomPhaseTimeKernel_apply
      layers tau tMin epsilon zFixed state,
    Measure.restrict_apply hpreimage]
  change
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed state)
      ((update ⁻¹' oldSetᶜ) ∩ outputSet) = 0
  rw [hempty, measure_empty]

/-- One scheduled atom transition carries a state satisfying the old prefix
into a measure concentrated on the exact successor prefix.  The proof combines
the independently established old-prefix and current-coordinate supports via
C674's literal successor-set intersection. -/
theorem definition75WindowedScheduledFixedStateAtomKernel_apply_compl_prefixSet_succ_of_mem
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (index : Fin M.atomCount)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (hstate : state ∈
      definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed index.castSucc) :
    definition75WindowedScheduledFixedStateAtomKernel presentations hpath
        schedule layers tau tMin epsilon zFixed index state
      (definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed index.succ)ᶜ = 0 := by
  rw [definition75WindowedScheduledFixedStatePrefixSet_succ,
    compl_inter]
  exact measure_union_null
    (definition75WindowedScheduledFixedStateAtomKernel_apply_compl_oldPrefix_of_mem
      presentations hpath schedule layers tau tMin epsilon zFixed index state
        hstate)
    (definition75WindowedScheduledFixedStateAtomKernel_apply_compl_storedAtomTimeWindowSet
      presentations hpath schedule layers tau tMin epsilon zFixed index state)

/-! ## Exact concentration of every bounded prefix -/

/-- Every bounded fixed-parameter scheduled prefix is concentrated on the
states whose already processed atom coordinates lie in their own literal
closed windows.  The proof follows `Fin.induction`: the prefix support supplies
the old invariant almost everywhere, then the one-step theorem supplies the
successor invariant fiberwise. -/
theorem definition75WindowedScheduledFixedStatePrefixKernel_apply_compl_prefixSet
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1))
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75WindowedScheduledFixedStatePrefixKernel presentations hpath
        schedule layers tau tMin epsilon zFixed count state
      (definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed count)ᶜ = 0 := by
  induction count using Fin.induction with
  | zero =>
      rw [definition75WindowedScheduledFixedStatePrefixKernel_zero,
        definition75WindowedScheduledFixedStatePrefixSet_zero]
      simp
  | succ index ih =>
      let oldKernel :=
        definition75WindowedScheduledFixedStatePrefixKernel presentations
          hpath schedule layers tau tMin epsilon zFixed index.castSucc
      let nextKernel :=
        definition75WindowedScheduledFixedStateAtomKernel presentations hpath
          schedule layers tau tMin epsilon zFixed index
      let oldSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
        definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
          tMin zFixed index.castSucc
      let nextSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
        definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
          tMin zFixed index.succ
      have hnext : MeasurableSet nextSet :=
        measurableSet_definition75WindowedScheduledFixedStatePrefixSet
          schedule layers tau tMin zFixed index.succ
      have holdAE : ∀ᵐ middle ∂oldKernel state, middle ∈ oldSet := by
        exact mem_ae_iff.mpr ih
      rw [definition75WindowedScheduledFixedStatePrefixKernel_succ_apply,
        Measure.bind_apply hnext.compl (Kernel.aemeasurable _),
        lintegral_eq_zero_iff (Kernel.measurable_coe nextKernel hnext.compl)]
      filter_upwards [holdAE] with middle hmiddle
      exact
        definition75WindowedScheduledFixedStateAtomKernel_apply_compl_prefixSet_succ_of_mem
          presentations hpath schedule layers tau tMin epsilon zFixed index
            middle hmiddle

/-- The mass of every prefix fiber on its exact prefix invariant equals its
full mass.  The common value is not asserted to be one. -/
theorem definition75WindowedScheduledFixedStatePrefixKernel_apply_prefixSet_eq_univ
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (count : Fin (M.atomCount + 1))
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75WindowedScheduledFixedStatePrefixKernel presentations hpath
        schedule layers tau tMin epsilon zFixed count state
      (definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed count) =
      definition75WindowedScheduledFixedStatePrefixKernel presentations hpath
        schedule layers tau tMin epsilon zFixed count state univ := by
  let kernelMeasure :=
    definition75WindowedScheduledFixedStatePrefixKernel presentations hpath
      schedule layers tau tMin epsilon zFixed count state
  let prefixSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
    definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
      tMin zFixed count
  have hprefix : MeasurableSet prefixSet :=
    measurableSet_definition75WindowedScheduledFixedStatePrefixSet
      schedule layers tau tMin zFixed count
  have hcompl : kernelMeasure prefixSetᶜ = 0 :=
    definition75WindowedScheduledFixedStatePrefixKernel_apply_compl_prefixSet
      presentations hpath schedule layers tau tMin epsilon zFixed count state
  calc
    kernelMeasure prefixSet =
        kernelMeasure prefixSet + kernelMeasure prefixSetᶜ := by
      rw [hcompl, add_zero]
    _ = kernelMeasure (prefixSet ∪ prefixSetᶜ) :=
      (measure_union disjoint_compl_right hprefix.compl).symm
    _ = kernelMeasure univ := by rw [union_compl_self]

/-! ## The maximal all-atom window support -/

/-- States whose stored time at every literal schedule position lies in that
position's atom-dependent closed window. -/
def definition75WindowedScheduledFixedStateSet {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Set (Definition73FixedPhaseTimeState d M zFixed) :=
  ⋂ index : Fin M.atomCount,
    definition75StoredAtomTimeWindowSet layers tau
      (schedule.atomAt index) tMin zFixed

/-- Membership in the maximal support is the exact condition at every
schedule position. -/
theorem mem_definition75WindowedScheduledFixedStateSet_iff
    {d : ℕ}
    {schedule : M.Definition73AtomLinearization}
    {layers : LayerData M} {tau : PositiveLayerWidth} {tMin : ℝ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    {state : Definition73FixedPhaseTimeState d M zFixed} :
    state ∈ definition75WindowedScheduledFixedStateSet schedule layers tau
        tMin zFixed ↔
      ∀ index : Fin M.atomCount,
        state.2 (schedule.atomAt index) ∈
          definition75ClosedInductionTimeWindow layers tau
            (schedule.atomAt index) tMin := by
  simp [definition75WindowedScheduledFixedStateSet,
    definition75StoredAtomTimeWindowSet]

/-- Because the schedule is an exact equivalence, the maximal schedule-index
condition is equivalent to the corresponding condition at every actual atom. -/
theorem mem_definition75WindowedScheduledFixedStateSet_iff_forall_atom
    {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    state ∈ definition75WindowedScheduledFixedStateSet schedule layers tau
        tMin zFixed ↔
      ∀ atom : M.Atom,
        state.2 atom ∈
          definition75ClosedInductionTimeWindow layers tau atom tMin := by
  rw [mem_definition75WindowedScheduledFixedStateSet_iff]
  constructor
  · intro hstate atom
    simpa using hstate (schedule.indexOf atom)
  · intro hstate index
    exact hstate (schedule.atomAt index)

/-- The maximal all-schedule-atom window support is measurable. -/
theorem measurableSet_definition75WindowedScheduledFixedStateSet
    {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    MeasurableSet
      (definition75WindowedScheduledFixedStateSet schedule layers tau
        tMin zFixed) := by
  unfold definition75WindowedScheduledFixedStateSet
  apply MeasurableSet.iInter
  intro index
  exact measurableSet_definition75StoredAtomTimeWindowSet layers tau
    (schedule.atomAt index) tMin zFixed

/-- The maximal support is exactly C674's invariant at the maximal bounded
prefix.  The `Fin.last` value is the full schedule length. -/
theorem definition75WindowedScheduledFixedStateSet_eq_lastPrefix
    {d : ℕ}
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition75WindowedScheduledFixedStateSet schedule layers tau tMin
        zFixed =
      definition75WindowedScheduledFixedStatePrefixSet schedule layers tau
        tMin zFixed (Fin.last M.atomCount) := by
  ext state
  rw [mem_definition75WindowedScheduledFixedStateSet_iff,
    mem_definition75WindowedScheduledFixedStatePrefixSet_iff]
  constructor
  · intro hstate index _
    exact hstate index
  · intro hstate index
    exact hstate index (by simp)

/-! ## Support of the full fixed-parameter scheduled kernel -/

/-- The full fixed-parameter scheduled kernel is concentrated on states whose
stored time at every schedule atom lies in that atom's literal closed window. -/
theorem definition75WindowedScheduledFixedStateKernel_apply_compl_fixedStateSet
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75WindowedScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed state
      (definition75WindowedScheduledFixedStateSet schedule layers tau tMin
        zFixed)ᶜ = 0 := by
  rw [definition75WindowedScheduledFixedStateKernel_eq_lastPrefix,
    definition75WindowedScheduledFixedStateSet_eq_lastPrefix]
  exact
    definition75WindowedScheduledFixedStatePrefixKernel_apply_compl_prefixSet
      presentations hpath schedule layers tau tMin epsilon zFixed
        (Fin.last M.atomCount) state

/-- The full kernel's mass on the exact all-atom window support equals its
entire mass.  This equality deliberately retains any mass loss. -/
theorem definition75WindowedScheduledFixedStateKernel_apply_fixedStateSet_eq_univ
    {d : ℕ}
    (presentations : M.Definition73AtomBranchPresentationFamily)
    (hpath : M.LinePathWellFormed)
    (schedule : M.Definition73AtomLinearization)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75WindowedScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed state
      (definition75WindowedScheduledFixedStateSet schedule layers tau tMin
        zFixed) =
      definition75WindowedScheduledFixedStateKernel presentations hpath
        schedule layers tau tMin epsilon zFixed state univ := by
  let kernelMeasure :=
    definition75WindowedScheduledFixedStateKernel presentations hpath schedule
      layers tau tMin epsilon zFixed state
  let fullSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
    definition75WindowedScheduledFixedStateSet schedule layers tau tMin zFixed
  have hfull : MeasurableSet fullSet :=
    measurableSet_definition75WindowedScheduledFixedStateSet schedule layers
      tau tMin zFixed
  have hcompl : kernelMeasure fullSetᶜ = 0 :=
    definition75WindowedScheduledFixedStateKernel_apply_compl_fixedStateSet
      presentations hpath schedule layers tau tMin epsilon zFixed state
  calc
    kernelMeasure fullSet = kernelMeasure fullSet + kernelMeasure fullSetᶜ := by
      rw [hcompl, add_zero]
    _ = kernelMeasure (fullSet ∪ fullSetᶜ) :=
      (measure_union disjoint_compl_right hfull.compl).symm
    _ = kernelMeasure univ := by rw [union_compl_self]

end RawIncidence

end

end Boltzmann.Molecule
