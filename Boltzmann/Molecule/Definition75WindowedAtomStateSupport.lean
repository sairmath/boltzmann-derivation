module

public import Boltzmann.Molecule.Definition75WindowedAtomStateKernel

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Proposition 7.5 boundary: exact closed-window support after one state mutation

The one-atom transition of `Definition75WindowedAtomStateKernel` is restricted
on the compatible local output's actual time coordinate.  This production
module transports
that restriction through the exact fixed-state mutation: the stored time of the
updated atom lies in the same literal closed induction window.  The transport
uses the own-time readback theorem from `Definition73FixedStateMutation`, so no
representation-level implication is left implicit.

The resulting support statements are exact measure identities.  In particular,
the state-only and retained-output fibers give zero mass to the complements of
their displayed measurable support sets, and their masses on those sets equal
their masses on `Set.univ`.  These conclusions do not say that the latter mass
is one: the compatible restriction and the closed-window restriction may both
lose mass.

No physical event or selector is introduced here.  There is also no Markov or
normalization assertion, no schedule or fold, no strict-versus-closed
almost-everywhere replacement, and no equation (7.15) or Proposition 7.5 claim.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-! ## The literal stored-time window on the fixed state -/

/-- Fixed phase--time states whose stored coordinate at the actual atom lies
in its literal closed induction window.  No condition is imposed on any other
atom's stored time. -/
def definition75StoredAtomTimeWindowSet {d : ℕ}
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom)
    (tMin : ℝ) (zFixed : Definition73FixedPhaseConfiguration d M) :
    Set (Definition73FixedPhaseTimeState d M zFixed) :=
  (fun state ↦ state.2 atom) ⁻¹'
    definition75ClosedInductionTimeWindow layers tau atom tMin

theorem mem_definition75StoredAtomTimeWindowSet_iff
    {d : ℕ} {layers : LayerData M} {tau : PositiveLayerWidth}
    {atom : M.Atom} {tMin : ℝ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    {state : Definition73FixedPhaseTimeState d M zFixed} :
    state ∈ definition75StoredAtomTimeWindowSet
        layers tau atom tMin zFixed ↔
      state.2 atom ∈
        definition75ClosedInductionTimeWindow layers tau atom tMin :=
  Iff.rfl

/-- The exact stored-time window is measurable on the fixed state. -/
theorem measurableSet_definition75StoredAtomTimeWindowSet
    {d : ℕ} (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    MeasurableSet
      (definition75StoredAtomTimeWindowSet
        layers tau atom tMin zFixed) :=
  (measurableSet_definition75ClosedInductionTimeWindow
    layers tau atom tMin).preimage
      ((measurable_pi_apply atom).comp measurable_snd)

/-! ## Exact transport through the one-atom mutation -/

/-- The updated state belongs to the stored-time window exactly when the
compatible local output belongs to the output-time window.  This is the
explicit representation bridge supplied by the mutation's own-time readback. -/
theorem definition73UpdateFixedPhaseTimeState_mem_storedAtomTimeWindowSet_iff
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (output : presentation.Definition73CompatibleLocalPhaseTimeOutput
      zFixed) :
    presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
        (state, output) ∈
      definition75StoredAtomTimeWindowSet
        layers tau atom tMin zFixed ↔
      output ∈
        presentation.definition75ClosedInductionCompatibleOutputSet
          zFixed layers tau tMin := by
  change
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
        (state, output)).2 atom ∈
          definition75ClosedInductionTimeWindow layers tau atom tMin ↔
      output.1.2 ∈
        definition75ClosedInductionTimeWindow layers tau atom tMin
  rw [presentation.definition73UpdateFixedPhaseTimeState_time_self]

/-! ## State-only support -/

/-- The state-only closed-window transition gives zero mass to states whose
stored time at the updated atom lies outside the literal closed window. -/
theorem definition75WindowedCompatibleAtomStateUpdateKernel_apply_compl_storedAtomTimeWindowSet
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition75WindowedCompatibleAtomStateUpdateKernel
        hpath layers tau tMin epsilon zFixed state
      (definition75StoredAtomTimeWindowSet
        layers tau atom tMin zFixed)ᶜ = 0 := by
  let storedSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
    definition75StoredAtomTimeWindowSet layers tau atom tMin zFixed
  let outputSet : Set
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :=
    presentation.definition75ClosedInductionCompatibleOutputSet
      zFixed layers tau tMin
  have hstored : MeasurableSet storedSet :=
    measurableSet_definition75StoredAtomTimeWindowSet
      layers tau atom tMin zFixed
  have houtput : MeasurableSet outputSet :=
    presentation.measurableSet_definition75ClosedInductionCompatibleOutputSet
      zFixed layers tau tMin
  have hupdate : Measurable
      (fun output :
          presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ↦
        presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
          (state, output)) :=
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed).comp (measurable_const.prodMk measurable_id)
  have hpreimage :
      (fun output :
          presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ↦
        presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
          (state, output)) ⁻¹' storedSetᶜ = outputSetᶜ := by
    ext output
    simp only [mem_preimage, mem_compl_iff]
    exact not_congr
      (presentation.definition73UpdateFixedPhaseTimeState_mem_storedAtomTimeWindowSet_iff
        hpath layers tau tMin zFixed state output)
  rw [presentation.definition75WindowedCompatibleAtomStateUpdateKernel_apply
      hpath layers tau tMin epsilon zFixed state,
    Measure.map_apply hupdate hstored.compl, hpreimage,
    presentation.definition75WindowedCompatibleAtomPhaseTimeKernel_apply
      layers tau tMin epsilon zFixed state,
    Measure.restrict_apply houtput.compl]
  change
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed state)
      (outputSetᶜ ∩ outputSet) = 0
  rw [compl_inter_self, measure_empty]

/-- The state-only fiber's mass on the exact stored-time support equals its
entire mass.  Neither side is asserted to equal one. -/
theorem definition75WindowedCompatibleAtomStateUpdateKernel_apply_storedAtomTimeWindowSet_eq_univ
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition75WindowedCompatibleAtomStateUpdateKernel
        hpath layers tau tMin epsilon zFixed state
      (definition75StoredAtomTimeWindowSet
        layers tau atom tMin zFixed) =
      presentation.definition75WindowedCompatibleAtomStateUpdateKernel
        hpath layers tau tMin epsilon zFixed state univ := by
  let kernelMeasure :=
    presentation.definition75WindowedCompatibleAtomStateUpdateKernel
      hpath layers tau tMin epsilon zFixed state
  let storedSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
    definition75StoredAtomTimeWindowSet layers tau atom tMin zFixed
  have hstored : MeasurableSet storedSet :=
    measurableSet_definition75StoredAtomTimeWindowSet
      layers tau atom tMin zFixed
  have hcompl : kernelMeasure storedSetᶜ = 0 :=
    presentation.definition75WindowedCompatibleAtomStateUpdateKernel_apply_compl_storedAtomTimeWindowSet
      hpath layers tau tMin epsilon zFixed state
  calc
    kernelMeasure storedSet = kernelMeasure storedSet + kernelMeasure storedSetᶜ := by
      rw [hcompl, add_zero]
    _ = kernelMeasure (storedSet ∪ storedSetᶜ) :=
      (measure_union disjoint_compl_right hstored.compl).symm
    _ = kernelMeasure univ := by rw [union_compl_self]

/-! ## Retained-output support of the updated state component -/

/-- Joint output/state pairs whose updated-state component stores the actual
atom time in the literal closed induction window. -/
def definition75WindowedAtomJointStoredTimeSupportSet {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Set (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ×
      Definition73FixedPhaseTimeState d M zFixed) :=
  Prod.snd ⁻¹'
    definition75StoredAtomTimeWindowSet layers tau atom tMin zFixed

theorem mem_definition75WindowedAtomJointStoredTimeSupportSet_iff
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    {layers : LayerData M} {tau : PositiveLayerWidth} {tMin : ℝ}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    {pair : presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ×
      Definition73FixedPhaseTimeState d M zFixed} :
    pair ∈ presentation.definition75WindowedAtomJointStoredTimeSupportSet
        layers tau tMin zFixed ↔
      pair.2 ∈ definition75StoredAtomTimeWindowSet
        layers tau atom tMin zFixed :=
  Iff.rfl

/-- The retained-output support condition on the updated state component is
measurable. -/
theorem measurableSet_definition75WindowedAtomJointStoredTimeSupportSet
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    MeasurableSet
      (presentation.definition75WindowedAtomJointStoredTimeSupportSet
        layers tau tMin zFixed) :=
  (measurableSet_definition75StoredAtomTimeWindowSet
    layers tau atom tMin zFixed).preimage measurable_snd

/-- A graph point of the exact mutation lies in the joint stored-time support
exactly when its compatible local output lies in the output-time window. -/
theorem definition73UpdateFixedPhaseTimeState_graph_mem_jointStoredTimeSupportSet_iff
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (output : presentation.Definition73CompatibleLocalPhaseTimeOutput
      zFixed) :
    (output,
        presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
          (state, output)) ∈
      presentation.definition75WindowedAtomJointStoredTimeSupportSet
        layers tau tMin zFixed ↔
      output ∈
        presentation.definition75ClosedInductionCompatibleOutputSet
          zFixed layers tau tMin := by
  exact
    presentation.definition73UpdateFixedPhaseTimeState_mem_storedAtomTimeWindowSet_iff
      hpath layers tau tMin zFixed state output

/-- The retained-output transition gives zero mass to pairs whose updated
state stores an atom time outside the literal closed window. -/
theorem definition75WindowedCompatibleAtomStateUpdateJointKernel_apply_compl_jointStoredTimeSupportSet
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition75WindowedCompatibleAtomStateUpdateJointKernel
        hpath layers tau tMin epsilon zFixed state
      (presentation.definition75WindowedAtomJointStoredTimeSupportSet
        layers tau tMin zFixed)ᶜ = 0 := by
  let jointSet : Set
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ×
        Definition73FixedPhaseTimeState d M zFixed) :=
    presentation.definition75WindowedAtomJointStoredTimeSupportSet
      layers tau tMin zFixed
  let outputSet : Set
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :=
    presentation.definition75ClosedInductionCompatibleOutputSet
      zFixed layers tau tMin
  have hjoint : MeasurableSet jointSet :=
    presentation.measurableSet_definition75WindowedAtomJointStoredTimeSupportSet
      layers tau tMin zFixed
  have houtput : MeasurableSet outputSet :=
    presentation.measurableSet_definition75ClosedInductionCompatibleOutputSet
      zFixed layers tau tMin
  have hgraph : Measurable
      (fun output :
          presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ↦
        (output,
          presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
            (state, output))) :=
    measurable_id.prodMk
      ((presentation.measurable_definition73UpdateFixedPhaseTimeState
        hpath zFixed).comp (measurable_const.prodMk measurable_id))
  have hpreimage :
      (fun output :
          presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ↦
        (output,
          presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
            (state, output))) ⁻¹' jointSetᶜ = outputSetᶜ := by
    ext output
    simp only [mem_preimage, mem_compl_iff]
    exact not_congr
      (presentation.definition73UpdateFixedPhaseTimeState_graph_mem_jointStoredTimeSupportSet_iff
        hpath layers tau tMin zFixed state output)
  rw [presentation.definition75WindowedCompatibleAtomStateUpdateJointKernel_apply
      hpath layers tau tMin epsilon zFixed state,
    Measure.map_apply hgraph hjoint.compl, hpreimage,
    presentation.definition75WindowedCompatibleAtomPhaseTimeKernel_apply
      layers tau tMin epsilon zFixed state,
    Measure.restrict_apply houtput.compl]
  change
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed state)
      (outputSetᶜ ∩ outputSet) = 0
  rw [compl_inter_self, measure_empty]

/-- The retained-output fiber's mass on the exact joint stored-time support
equals its entire mass.  This remains a possibly subprobability mass. -/
theorem definition75WindowedCompatibleAtomStateUpdateJointKernel_apply_jointStoredTimeSupportSet_eq_univ
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition75WindowedCompatibleAtomStateUpdateJointKernel
        hpath layers tau tMin epsilon zFixed state
      (presentation.definition75WindowedAtomJointStoredTimeSupportSet
        layers tau tMin zFixed) =
      presentation.definition75WindowedCompatibleAtomStateUpdateJointKernel
        hpath layers tau tMin epsilon zFixed state univ := by
  let kernelMeasure :=
    presentation.definition75WindowedCompatibleAtomStateUpdateJointKernel
      hpath layers tau tMin epsilon zFixed state
  let jointSet : Set
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ×
        Definition73FixedPhaseTimeState d M zFixed) :=
    presentation.definition75WindowedAtomJointStoredTimeSupportSet
      layers tau tMin zFixed
  have hjoint : MeasurableSet jointSet :=
    presentation.measurableSet_definition75WindowedAtomJointStoredTimeSupportSet
      layers tau tMin zFixed
  have hcompl : kernelMeasure jointSetᶜ = 0 :=
    presentation.definition75WindowedCompatibleAtomStateUpdateJointKernel_apply_compl_jointStoredTimeSupportSet
      hpath layers tau tMin epsilon zFixed state
  calc
    kernelMeasure jointSet = kernelMeasure jointSet + kernelMeasure jointSetᶜ := by
      rw [hcompl, add_zero]
    _ = kernelMeasure (jointSet ∪ jointSetᶜ) :=
      (measure_union disjoint_compl_right hjoint.compl).symm
    _ = kernelMeasure univ := by rw [union_compl_self]

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
