module

public import Boltzmann.Molecule.Definition75DynamicLowerWindowKernel
public import Boltzmann.Molecule.Definition75WindowedAtomStateSupport

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Proposition 7.5 boundary: dynamic-lower exact fixed-state mutation kernels

Locked source: arXiv:2408.07818v3, Definition 7.3, equations
(7.13)--(7.15), Remark 7.4(3), and Proposition 7.5 proof parts 2--3,
printed pages 64--67.  C676 supplies a compatible atom-output kernel whose
literal closed-window lower endpoint is an arbitrary measurable function of
the current fixed phase--time state.  This module couples that output to
C340's exact fixed-state mutation, both while retaining the local output and
after discarding it.

For each input `source`, the support conclusions keep the endpoint
`lower source` literally in their target sets.  The bridge from output time
to the updated state's stored atom time is C348's exact own-time readback;
there is no replacement by a global fixed endpoint or by an aggregate
support assertion.  Constant lower endpoints are proved to recover C345's
retained-output and state-only kernels by exact kernel equality.

These kernels may lose mass through compatibility and window restriction.
No normalization, Markov property, physical event selector, atom deletion or
reindexing, scheduled composition, full equation (7.15), or Proposition 7.5
claim is made here.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence

open Definition73AtomBranchPresentation

variable {M : RawIncidence}

/-! ## Dynamic-lower retained-output and state-only mutations -/

/-- Retain the compatible dynamic-window output together with the exact
fixed state obtained by inserting its phase pair and writing its time at the
actual atom. -/
def definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ×
        Definition73FixedPhaseTimeState d M zFixed) :=
  definition73StateUpdateJointKernel
    (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
      presentation layers tau epsilon zFixed lower hmeas)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed)

/-- Discard the local dynamic-window output after applying the same exact
fixed-state mutation. -/
def definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed) :=
  definition73StateUpdateKernel
    (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
      presentation layers tau epsilon zFixed lower hmeas)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed)

/-! ## Exact fibers and nonnegative integrals -/

/-- The retained-output fiber is the pushforward of the dynamic-window
output fiber by the exact output/update graph. -/
theorem definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel_apply
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel atom
        presentation hpath layers tau epsilon zFixed lower hmeas state =
      (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        presentation layers tau epsilon zFixed lower hmeas state).map
          (fun output ↦
            (output,
              presentation.definition73UpdateFixedPhaseTimeState hpath
                zFixed (state, output))) := by
  letI : IsSFiniteKernel
      (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        presentation layers tau epsilon zFixed lower hmeas) :=
    isSFiniteKernel_definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel
      atom presentation layers tau epsilon zFixed lower hmeas
  exact definition73StateUpdateJointKernel_apply
    (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
      presentation layers tau epsilon zFixed lower hmeas)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed) state

/-- The state-only fiber is the pushforward of the same dynamic-window
output fiber by the exact fixed-state mutation. -/
theorem definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel_apply
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel atom
        presentation hpath layers tau epsilon zFixed lower hmeas state =
      (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        presentation layers tau epsilon zFixed lower hmeas state).map
          (fun output ↦
            presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
              (state, output)) := by
  letI : IsSFiniteKernel
      (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        presentation layers tau epsilon zFixed lower hmeas) :=
    isSFiniteKernel_definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel
      atom presentation layers tau epsilon zFixed lower hmeas
  exact definition73StateUpdateKernel_apply
    (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
      presentation layers tau epsilon zFixed lower hmeas)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed) state

/-- Exact nonnegative-integral formula for the retained-output dynamic-lower
mutation. -/
theorem lintegral_definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    {Q : presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ×
        Definition73FixedPhaseTimeState d M zFixed → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ pair, Q pair
        ∂definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel
          atom presentation hpath layers tau epsilon zFixed lower hmeas
            state =
      ∫⁻ output,
        Q (output,
          presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
            (state, output))
        ∂definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
          presentation layers tau epsilon zFixed lower hmeas state := by
  letI : IsSFiniteKernel
      (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        presentation layers tau epsilon zFixed lower hmeas) :=
    isSFiniteKernel_definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel
      atom presentation layers tau epsilon zFixed lower hmeas
  exact lintegral_definition73StateUpdateJointKernel
    (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
      presentation layers tau epsilon zFixed lower hmeas)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed) state hQ

/-- Exact nonnegative-integral formula for the state-only dynamic-lower
mutation. -/
theorem lintegral_definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    {Q : Definition73FixedPhaseTimeState d M zFixed → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ next, Q next
        ∂definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel atom
          presentation hpath layers tau epsilon zFixed lower hmeas state =
      ∫⁻ output,
        Q (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
          (state, output))
        ∂definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
          presentation layers tau epsilon zFixed lower hmeas state := by
  letI : IsSFiniteKernel
      (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        presentation layers tau epsilon zFixed lower hmeas) :=
    isSFiniteKernel_definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel
      atom presentation layers tau epsilon zFixed lower hmeas
  exact lintegral_definition73StateUpdateKernel
    (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
      presentation layers tau epsilon zFixed lower hmeas)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed) state hQ

/-! ## S-finiteness -/

/-- The retained-output dynamic-lower state-update kernel is s-finite. -/
theorem isSFiniteKernel_definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower) :
    IsSFiniteKernel
      (definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel
        atom presentation hpath layers tau epsilon zFixed lower hmeas) := by
  letI : IsSFiniteKernel
      (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        presentation layers tau epsilon zFixed lower hmeas) :=
    isSFiniteKernel_definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel
      atom presentation layers tau epsilon zFixed lower hmeas
  exact isSFiniteKernel_definition73StateUpdateJointKernel
    (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
      presentation layers tau epsilon zFixed lower hmeas)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed)

/-- The state-only dynamic-lower state-update kernel is s-finite. -/
theorem isSFiniteKernel_definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower) :
    IsSFiniteKernel
      (definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel atom
        presentation hpath layers tau epsilon zFixed lower hmeas) := by
  letI : IsSFiniteKernel
      (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        presentation layers tau epsilon zFixed lower hmeas) :=
    isSFiniteKernel_definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel
      atom presentation layers tau epsilon zFixed lower hmeas
  exact isSFiniteKernel_definition73StateUpdateKernel
    (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
      presentation layers tau epsilon zFixed lower hmeas)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed)

/-! ## Source-dependent stored-time support -/

/-- The state-only fiber at `source` gives zero mass to states whose stored
time at `atom` lies outside the literal closed window with the unchanged
source-dependent endpoint `lower source`. -/
theorem definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel_apply_compl_storedAtomTimeWindowSet
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower)
    (source : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel atom
        presentation hpath layers tau epsilon zFixed lower hmeas source
      (definition75StoredAtomTimeWindowSet layers tau atom (lower source)
        zFixed)ᶜ = 0 := by
  let storedSet : Set (Definition73FixedPhaseTimeState d M zFixed) :=
    definition75StoredAtomTimeWindowSet layers tau atom (lower source) zFixed
  let outputSet : Set
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :=
    presentation.definition75ClosedInductionCompatibleOutputSet zFixed
      layers tau (lower source)
  have hstored : MeasurableSet storedSet :=
    measurableSet_definition75StoredAtomTimeWindowSet layers tau atom
      (lower source) zFixed
  have houtput : MeasurableSet outputSet :=
    presentation.measurableSet_definition75ClosedInductionCompatibleOutputSet
      zFixed layers tau (lower source)
  have hupdate : Measurable
      (fun output :
          presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ↦
        presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
          (source, output)) :=
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed).comp (measurable_const.prodMk measurable_id)
  have hpreimage :
      (fun output :
          presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ↦
        presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
          (source, output)) ⁻¹' storedSetᶜ = outputSetᶜ := by
    ext output
    simp only [mem_preimage, mem_compl_iff]
    exact not_congr
      (presentation.definition73UpdateFixedPhaseTimeState_mem_storedAtomTimeWindowSet_iff
        hpath layers tau (lower source) zFixed source output)
  rw [definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel_apply,
    Measure.map_apply hupdate hstored.compl, hpreimage]
  exact
    definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_apply_compl
      atom presentation layers tau epsilon zFixed lower hmeas source

/-- The retained-output fiber at `source` gives zero mass to graph pairs
whose updated-state component violates the same literal window with endpoint
`lower source`. -/
theorem definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel_apply_compl_jointStoredTimeSupportSet
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower)
    (source : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel atom
        presentation hpath layers tau epsilon zFixed lower hmeas source
      (presentation.definition75WindowedAtomJointStoredTimeSupportSet layers
        tau (lower source) zFixed)ᶜ = 0 := by
  let jointSet : Set
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ×
        Definition73FixedPhaseTimeState d M zFixed) :=
    presentation.definition75WindowedAtomJointStoredTimeSupportSet layers tau
      (lower source) zFixed
  let outputSet : Set
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :=
    presentation.definition75ClosedInductionCompatibleOutputSet zFixed
      layers tau (lower source)
  have hjoint : MeasurableSet jointSet :=
    presentation.measurableSet_definition75WindowedAtomJointStoredTimeSupportSet
      layers tau (lower source) zFixed
  have hgraph : Measurable
      (fun output :
          presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ↦
        (output,
          presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
            (source, output))) :=
    measurable_id.prodMk
      ((presentation.measurable_definition73UpdateFixedPhaseTimeState
        hpath zFixed).comp (measurable_const.prodMk measurable_id))
  have hpreimage :
      (fun output :
          presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ↦
        (output,
          presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
            (source, output))) ⁻¹' jointSetᶜ = outputSetᶜ := by
    ext output
    simp only [mem_preimage, mem_compl_iff]
    exact not_congr
      (presentation.definition73UpdateFixedPhaseTimeState_graph_mem_jointStoredTimeSupportSet_iff
        hpath layers tau (lower source) zFixed source output)
  rw [definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel_apply,
    Measure.map_apply hgraph hjoint.compl, hpreimage]
  exact
    definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_apply_compl
      atom presentation layers tau epsilon zFixed lower hmeas source

/-! ## Constant-lower implementation bridges -/

/-- A constant dynamic lower endpoint recovers exactly C345's retained-
output closed-window state-update kernel. -/
theorem definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel_const
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel atom
        presentation hpath layers tau epsilon zFixed
          (fun _ : Definition73FixedPhaseTimeState d M zFixed ↦ tMin)
          measurable_const =
      presentation.definition75WindowedCompatibleAtomStateUpdateJointKernel
        hpath layers tau tMin epsilon zFixed := by
  unfold definition75DynamicLowerWindowedCompatibleAtomStateUpdateJointKernel
    Definition73AtomBranchPresentation.definition75WindowedCompatibleAtomStateUpdateJointKernel
  rw [definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_const]

/-- A constant dynamic lower endpoint recovers exactly C345's state-only
closed-window update kernel. -/
theorem definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel_const
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel atom
        presentation hpath layers tau epsilon zFixed
          (fun _ : Definition73FixedPhaseTimeState d M zFixed ↦ tMin)
          measurable_const =
      presentation.definition75WindowedCompatibleAtomStateUpdateKernel hpath
        layers tau tMin epsilon zFixed := by
  unfold definition75DynamicLowerWindowedCompatibleAtomStateUpdateKernel
    Definition73AtomBranchPresentation.definition75WindowedCompatibleAtomStateUpdateKernel
  rw [definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_const]

end RawIncidence

end

end Boltzmann.Molecule
