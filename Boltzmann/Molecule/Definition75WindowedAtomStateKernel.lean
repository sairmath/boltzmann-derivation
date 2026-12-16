module

public import Boltzmann.Molecule.Definition73CompatibleKernelFullness
public import Boltzmann.Molecule.Definition73FixedStateMutation
public import Boltzmann.Molecule.Definition715LocalContactIdentity

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Proposition 7.5 boundary: one closed-window atom transition on the fixed state

This module restricts the exact fixed-compatible local output kernel at one
atom to the literal closed time window used in equation (7.15).  The time
restriction is imposed on the output's actual time coordinate, after the
explicit phase-before-time representation bridge.  It is a measurable kernel
restriction and not an ambient-Lebesgue almost-everywhere replacement by the
strict window.

The restricted output is then coupled to the exact fixed-state mutation from
Definition 7.3.  Both the retained-output kernel and the state-only kernel use
`Kernel.compProd` through the existing generic update construction; neither is
an independently normalized Markov kernel.  Under the explicit integrated-top-
edge premise, a supplied strict-incoming affine contact in the closed window
gives the exact Dirac output and updated state.

This is one state-dependent atom transition only.  It does not identify the
paper's physical `1_col` or its O-atom overlap analogue, select a physical
event time, compose a chronological schedule, prove schedule independence, or
assert equation (7.15) or Proposition 7.5.  It also leaves `tMin` explicit
rather than packaging the dynamic lower endpoint through
`Definition75AuxiliaryTimeParameters`.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence.Definition73AtomBranchPresentation

variable {M : RawIncidence} {atom : M.Atom}

/-! ## Literal closed-window output sets -/

/-- The ambient phase-before-time outputs whose actual time coordinate lies
in the literal closed induction window for `atom`. -/
def definition75ClosedInductionPhaseTimeOutputSet {d : ℕ}
    (layers : LayerData M) (tau : PositiveLayerWidth) (atom : M.Atom)
    (tMin : ℝ) : Set (Definition73LocalPhaseTimeOutput d) :=
  Prod.snd ⁻¹'
    definition75ClosedInductionTimeWindow layers tau atom tMin

theorem mem_definition75ClosedInductionPhaseTimeOutputSet_iff
    {d : ℕ} {layers : LayerData M} {tau : PositiveLayerWidth}
    {atom : M.Atom} {tMin : ℝ}
    {output : Definition73LocalPhaseTimeOutput d} :
    output ∈ definition75ClosedInductionPhaseTimeOutputSet
        layers tau atom tMin ↔
      output.2 ∈
        definition75ClosedInductionTimeWindow layers tau atom tMin :=
  Iff.rfl

/-- The ambient phase-before-time closed-window locus is measurable. -/
theorem measurableSet_definition75ClosedInductionPhaseTimeOutputSet
    {d : ℕ} (layers : LayerData M) (tau : PositiveLayerWidth)
    (atom : M.Atom) (tMin : ℝ) :
    MeasurableSet
      (definition75ClosedInductionPhaseTimeOutputSet
        (d := d) layers tau atom tMin) :=
  (measurableSet_definition75ClosedInductionTimeWindow
    layers tau atom tMin).preimage measurable_snd

/-- The same literal closed-window locus on the exact compatible local-output
subtype.  The compatibility proof and the time condition are both retained. -/
def definition75ClosedInductionCompatibleOutputSet {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ) :
    Set (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :=
  Subtype.val ⁻¹'
    definition75ClosedInductionPhaseTimeOutputSet
      layers tau atom tMin

theorem mem_definition75ClosedInductionCompatibleOutputSet_iff
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    {zFixed : Definition73FixedPhaseConfiguration d M}
    {layers : LayerData M} {tau : PositiveLayerWidth} {tMin : ℝ}
    {output : presentation.Definition73CompatibleLocalPhaseTimeOutput
      zFixed} :
    output ∈ presentation.definition75ClosedInductionCompatibleOutputSet
        zFixed layers tau tMin ↔
      output.1.2 ∈
        definition75ClosedInductionTimeWindow layers tau atom tMin :=
  Iff.rfl

/-- The closed-window locus remains measurable after retaining the exact
fixed-end compatibility proof. -/
theorem measurableSet_definition75ClosedInductionCompatibleOutputSet
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin : ℝ) :
    MeasurableSet
      (presentation.definition75ClosedInductionCompatibleOutputSet
        zFixed layers tau tMin) :=
  (measurableSet_definition75ClosedInductionPhaseTimeOutputSet
    (d := d) layers tau atom tMin).preimage measurable_subtype_coe

/-! ## Closed-window compatible atom-output kernel -/

/-- Restrict the compatible atom-output kernel by the literal closed time
window on its output coordinate.  This loses mass outside the window and does
not renormalize the remaining fiber. -/
def definition75WindowedCompatibleAtomPhaseTimeKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :=
  (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
    zFixed).restrict
      (presentation.measurableSet_definition75ClosedInductionCompatibleOutputSet
        zFixed layers tau tMin)

/-- Every windowed compatible output fiber is the literal restriction of the
unwindowed compatible fiber. -/
theorem definition75WindowedCompatibleAtomPhaseTimeKernel_apply
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
        layers tau tMin epsilon zFixed state =
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed state).restrict
          (presentation.definition75ClosedInductionCompatibleOutputSet
            zFixed layers tau tMin) := by
  rw [definition75WindowedCompatibleAtomPhaseTimeKernel,
    Kernel.restrict_apply]

/-- Mapping away the compatibility proof commutes exactly with closed-window
restriction.  The right side still exposes the unwindowed compatible kernel;
no support or fullness premise is hidden. -/
theorem definition75WindowedCompatibleAtomPhaseTimeKernel_map_val
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed).map Subtype.val =
      ((presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed).map Subtype.val).restrict
          (measurableSet_definition75ClosedInductionPhaseTimeOutputSet
            (d := d) layers tau atom tMin) := by
  ext state
  rw [Kernel.map_apply _ measurable_subtype_coe,
    definition75WindowedCompatibleAtomPhaseTimeKernel,
    Kernel.restrict_apply, Kernel.restrict_apply,
    Kernel.map_apply _ measurable_subtype_coe,
    Measure.restrict_map measurable_subtype_coe
      (measurableSet_definition75ClosedInductionPhaseTimeOutputSet
        (d := d) layers tau atom tMin)]
  rfl

/-- After forgetting the compatibility proof, the windowed kernel is exactly
the raw fixed-state atom kernel restricted simultaneously to the closed time
window and the fixed-output compatibility locus. -/
theorem definition75WindowedCompatibleAtomPhaseTimeKernel_map_val_eq_raw_restrict
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed).map Subtype.val =
      (presentation.definition73RawFixedAtomPhaseTimeKernel epsilon
        zFixed).restrict
          ((measurableSet_definition75ClosedInductionPhaseTimeOutputSet
              (d := d) layers tau atom tMin).inter
            (presentation.measurableSet_compatibleLocalPhaseTimeOutputSet
              zFixed)) := by
  rw [presentation.definition75WindowedCompatibleAtomPhaseTimeKernel_map_val
    layers tau tMin epsilon zFixed,
    presentation.definition73CompatibleAtomPhaseTimeKernel_map_val
      epsilon zFixed]
  ext state
  rw [Kernel.restrict_apply, Kernel.restrict_apply, Kernel.restrict_apply,
    Measure.restrict_restrict
      (measurableSet_definition75ClosedInductionPhaseTimeOutputSet
        (d := d) layers tau atom tMin)]

/-- Nonnegative integration against the windowed output kernel is precisely
set integration over the compatible subtype's closed-window locus. -/
theorem lintegral_definition75WindowedCompatibleAtomPhaseTimeKernel
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (Q : presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed →
      ℝ≥0∞) :
    ∫⁻ output, Q output
        ∂presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
          layers tau tMin epsilon zFixed state =
      ∫⁻ output in
          presentation.definition75ClosedInductionCompatibleOutputSet
            zFixed layers tau tMin,
        Q output
        ∂presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
          zFixed state := by
  exact Kernel.lintegral_restrict
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed)
    (presentation.measurableSet_definition75ClosedInductionCompatibleOutputSet
      zFixed layers tau tMin) state Q

/-- Literal closed-window restriction preserves s-finiteness. -/
theorem isSFiniteKernel_definition75WindowedCompatibleAtomPhaseTimeKernel
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    IsSFiniteKernel
      (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
        layers tau tMin epsilon zFixed) := by
  letI : IsSFiniteKernel
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed) :=
    presentation.isSFiniteKernel_definition73CompatibleAtomPhaseTimeKernel
      epsilon zFixed
  unfold definition75WindowedCompatibleAtomPhaseTimeKernel
  infer_instance

/-! ## Retained-output and state-only closed-window updates -/

/-- Retain the compatible closed-window output together with the exact
mutated fixed state. -/
def definition75WindowedCompatibleAtomStateUpdateJointKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ×
        Definition73FixedPhaseTimeState d M zFixed) :=
  definition73StateUpdateJointKernel
    (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed)

/-- Discard the local output after performing the exact closed-window fixed-
state mutation. -/
def definition75WindowedCompatibleAtomStateUpdateKernel {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (Definition73FixedPhaseTimeState d M zFixed) :=
  definition73StateUpdateKernel
    (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed)

/-- Exact fiber map for the retained-output closed-window transition. -/
theorem definition75WindowedCompatibleAtomStateUpdateJointKernel_apply
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition75WindowedCompatibleAtomStateUpdateJointKernel
        hpath layers tau tMin epsilon zFixed state =
      (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
        layers tau tMin epsilon zFixed state).map
          (fun output ↦
            (output,
              presentation.definition73UpdateFixedPhaseTimeState hpath
                zFixed (state, output))) := by
  letI : IsSFiniteKernel
      (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
        layers tau tMin epsilon zFixed) :=
    presentation.isSFiniteKernel_definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed
  exact definition73StateUpdateJointKernel_apply
    (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed) state

/-- Exact fiber map for the state-only closed-window transition. -/
theorem definition75WindowedCompatibleAtomStateUpdateKernel_apply
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    presentation.definition75WindowedCompatibleAtomStateUpdateKernel
        hpath layers tau tMin epsilon zFixed state =
      (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
        layers tau tMin epsilon zFixed state).map
          (fun output ↦
            presentation.definition73UpdateFixedPhaseTimeState hpath
              zFixed (state, output)) := by
  letI : IsSFiniteKernel
      (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
        layers tau tMin epsilon zFixed) :=
    presentation.isSFiniteKernel_definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed
  exact definition73StateUpdateKernel_apply
    (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed) state

/-- Exact nonnegative-integral law for the retained-output closed-window
transition. -/
theorem lintegral_definition75WindowedCompatibleAtomStateUpdateJointKernel
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    {Q : presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed ×
        Definition73FixedPhaseTimeState d M zFixed → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ pair, Q pair
        ∂presentation.definition75WindowedCompatibleAtomStateUpdateJointKernel
          hpath layers tau tMin epsilon zFixed state =
      ∫⁻ output,
        Q (output,
          presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
            (state, output))
        ∂presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
          layers tau tMin epsilon zFixed state := by
  letI : IsSFiniteKernel
      (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
        layers tau tMin epsilon zFixed) :=
    presentation.isSFiniteKernel_definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed
  exact lintegral_definition73StateUpdateJointKernel
    (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed) state hQ

/-- Exact nonnegative-integral law for the state-only closed-window
transition. -/
theorem lintegral_definition75WindowedCompatibleAtomStateUpdateKernel
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    {Q : Definition73FixedPhaseTimeState d M zFixed → ℝ≥0∞}
    (hQ : Measurable Q) :
    ∫⁻ next, Q next
        ∂presentation.definition75WindowedCompatibleAtomStateUpdateKernel
          hpath layers tau tMin epsilon zFixed state =
      ∫⁻ output,
        Q (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
          (state, output))
        ∂presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
          layers tau tMin epsilon zFixed state := by
  letI : IsSFiniteKernel
      (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
        layers tau tMin epsilon zFixed) :=
    presentation.isSFiniteKernel_definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed
  exact lintegral_definition73StateUpdateKernel
    (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed) state hQ

/-- The retained-output closed-window transition is s-finite. -/
theorem isSFiniteKernel_definition75WindowedCompatibleAtomStateUpdateJointKernel
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    IsSFiniteKernel
      (presentation.definition75WindowedCompatibleAtomStateUpdateJointKernel
        hpath layers tau tMin epsilon zFixed) := by
  letI : IsSFiniteKernel
      (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
        layers tau tMin epsilon zFixed) :=
    presentation.isSFiniteKernel_definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed
  exact isSFiniteKernel_definition73StateUpdateJointKernel
    (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed)

/-- The state-only closed-window transition is s-finite. -/
theorem isSFiniteKernel_definition75WindowedCompatibleAtomStateUpdateKernel
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    IsSFiniteKernel
      (presentation.definition75WindowedCompatibleAtomStateUpdateKernel
        hpath layers tau tMin epsilon zFixed) := by
  letI : IsSFiniteKernel
      (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
        layers tau tMin epsilon zFixed) :=
    presentation.isSFiniteKernel_definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed
  exact isSFiniteKernel_definition73StateUpdateKernel
    (presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
      layers tau tMin epsilon zFixed)
    (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed)
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed)

/-! ## Supplied closed-window affine contacts -/

/-- Under integrated top edges, place the exact serial C/O phase--time output
in the compatible subtype through C342's explicit measurable equivalence. -/
def definition75CompatibleSerialPhaseTimeOutputOfTopEdgesIntegrated
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (epsilon time : ℝ) (incoming : PhasePoint d × PhasePoint d) :
    presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed :=
  presentation.topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible
    hintegrated zFixed
      (definition73SerialOutput (M.atomKind atom) epsilon (time, incoming),
        time)

@[simp]
theorem definition75CompatibleSerialPhaseTimeOutputOfTopEdgesIntegrated_val
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (epsilon time : ℝ) (incoming : PhasePoint d × PhasePoint d) :
    (presentation.definition75CompatibleSerialPhaseTimeOutputOfTopEdgesIntegrated
      hintegrated zFixed epsilon time incoming).1 =
        (definition73SerialOutput (M.atomKind atom) epsilon
          (time, incoming), time) :=
  rfl

/-- The compatible serial output belongs to the subtype closed-window locus
exactly when its unchanged event-time coordinate belongs to the literal
closed interval. -/
theorem definition75CompatibleSerialPhaseTimeOutput_mem_closedWindow_iff
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon time : ℝ)
    (incoming : PhasePoint d × PhasePoint d) :
    presentation.definition75CompatibleSerialPhaseTimeOutputOfTopEdgesIntegrated
        hintegrated zFixed epsilon time incoming ∈
      presentation.definition75ClosedInductionCompatibleOutputSet
        zFixed layers tau tMin ↔
      time ∈ definition75ClosedInductionTimeWindow
        layers tau atom tMin :=
  Iff.rfl

/-- At a supplied strict-incoming affine contact in the literal closed
window, the windowed compatible atom-output fiber is the exact Dirac mass at
the serial C/O output and the same time.  Integrated top edges are explicit;
without them the compatibility restriction can lose this atom. -/
theorem definition75WindowedCompatibleAtomPhaseTimeKernel_apply_eq_dirac_of_topEdgesIntegrated
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    {time : ℝ}
    (hwindow : time ∈
      definition75ClosedInductionTimeWindow layers tau atom tMin)
    (hincoming : time ∈ definition73IncomingTimes
      ((presentation.incomingPhasePair state.1.1).1.1 -
        (presentation.incomingPhasePair state.1.1).2.1)
      ((presentation.incomingPhasePair state.1.1).1.2 -
        (presentation.incomingPhasePair state.1.1).2.2))
    (hcontact :
      ‖(presentation.incomingPhasePair state.1.1).1.1 -
          (presentation.incomingPhasePair state.1.1).2.1 +
        time • ((presentation.incomingPhasePair state.1.1).1.2 -
          (presentation.incomingPhasePair state.1.1).2.2)‖ = epsilon) :
    presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
        layers tau tMin epsilon zFixed state =
      Measure.dirac
        (presentation.definition75CompatibleSerialPhaseTimeOutputOfTopEdgesIntegrated
          hintegrated zFixed epsilon time
            (presentation.incomingPhasePair state.1.1)) := by
  let output :=
    presentation.definition75CompatibleSerialPhaseTimeOutputOfTopEdgesIntegrated
      hintegrated zFixed epsilon time
        (presentation.incomingPhasePair state.1.1)
  have houtputWindow : output ∈
      presentation.definition75ClosedInductionCompatibleOutputSet
        zFixed layers tau tMin := by
    exact hwindow
  rw [definition75WindowedCompatibleAtomPhaseTimeKernel,
    Kernel.restrict_apply,
    ← presentation.definition73RawFixedAtomPhaseTimeKernel_map_equiv_eq_compatible_of_topEdgesIntegrated
      hintegrated epsilon zFixed,
    Kernel.map_apply _
      (presentation.topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible
        hintegrated zFixed).measurable,
    presentation.definition73RawFixedAtomPhaseTimeKernel_apply,
    presentation.definition73RawAtomPhaseTimeKernel_apply]
  simp only [definition73ForgetFixedPhaseTimeState]
  rw [
    definition73PhaseTimeRegularContactKernel_eq_dirac
      (M.atomKind atom) (presentation.incomingPhasePair state.1.1)
        hincoming hcontact,
    Measure.map_dirac'
      (presentation.topEdgesIntegratedLocalPhaseTimeMeasurableEquivCompatible
        hintegrated zFixed).measurable,
    restrict_dirac'
      (presentation.measurableSet_definition75ClosedInductionCompatibleOutputSet
        zFixed layers tau tMin)]
  exact ite_eq_left houtputWindow

/-- Nonnegative-test evaluation of the same supplied local contact.  The
output order is `(compatible phase pair, time)` and no measurability premise
on the test is needed after the exact Dirac identification. -/
theorem lintegral_definition75WindowedCompatibleAtomPhaseTimeKernel_of_contact
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    {time : ℝ}
    (hwindow : time ∈
      definition75ClosedInductionTimeWindow layers tau atom tMin)
    (hincoming : time ∈ definition73IncomingTimes
      ((presentation.incomingPhasePair state.1.1).1.1 -
        (presentation.incomingPhasePair state.1.1).2.1)
      ((presentation.incomingPhasePair state.1.1).1.2 -
        (presentation.incomingPhasePair state.1.1).2.2))
    (hcontact :
      ‖(presentation.incomingPhasePair state.1.1).1.1 -
          (presentation.incomingPhasePair state.1.1).2.1 +
        time • ((presentation.incomingPhasePair state.1.1).1.2 -
          (presentation.incomingPhasePair state.1.1).2.2)‖ = epsilon)
    (Q : presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed →
      ℝ≥0∞) :
    ∫⁻ output, Q output
        ∂presentation.definition75WindowedCompatibleAtomPhaseTimeKernel
          layers tau tMin epsilon zFixed state =
      Q (presentation.definition75CompatibleSerialPhaseTimeOutputOfTopEdgesIntegrated
        hintegrated zFixed epsilon time
          (presentation.incomingPhasePair state.1.1)) := by
  rw [presentation.definition75WindowedCompatibleAtomPhaseTimeKernel_apply_eq_dirac_of_topEdgesIntegrated
      hintegrated layers tau tMin epsilon zFixed state hwindow hincoming
        hcontact,
    lintegral_dirac]

/-- At the same supplied contact, the retained-output transition is a Dirac
mass at the compatible local output paired with its exact fixed-state
mutation. -/
theorem definition75WindowedCompatibleAtomStateUpdateJointKernel_apply_eq_dirac_of_contact
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    {time : ℝ}
    (hwindow : time ∈
      definition75ClosedInductionTimeWindow layers tau atom tMin)
    (hincoming : time ∈ definition73IncomingTimes
      ((presentation.incomingPhasePair state.1.1).1.1 -
        (presentation.incomingPhasePair state.1.1).2.1)
      ((presentation.incomingPhasePair state.1.1).1.2 -
        (presentation.incomingPhasePair state.1.1).2.2))
    (hcontact :
      ‖(presentation.incomingPhasePair state.1.1).1.1 -
          (presentation.incomingPhasePair state.1.1).2.1 +
        time • ((presentation.incomingPhasePair state.1.1).1.2 -
          (presentation.incomingPhasePair state.1.1).2.2)‖ = epsilon) :
    let output :=
      presentation.definition75CompatibleSerialPhaseTimeOutputOfTopEdgesIntegrated
        hintegrated zFixed epsilon time
          (presentation.incomingPhasePair state.1.1)
    presentation.definition75WindowedCompatibleAtomStateUpdateJointKernel
        hpath layers tau tMin epsilon zFixed state =
      Measure.dirac
        (output,
          presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
            (state, output)) := by
  dsimp only
  rw [presentation.definition75WindowedCompatibleAtomStateUpdateJointKernel_apply
      hpath layers tau tMin epsilon zFixed state,
    presentation.definition75WindowedCompatibleAtomPhaseTimeKernel_apply_eq_dirac_of_topEdgesIntegrated
      hintegrated layers tau tMin epsilon zFixed state hwindow hincoming
        hcontact]
  have hgraph : Measurable
      (fun output : presentation.Definition73CompatibleLocalPhaseTimeOutput
          zFixed ↦
        (output,
          presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
            (state, output))) :=
    measurable_id.prodMk
      ((presentation.measurable_definition73UpdateFixedPhaseTimeState
        hpath zFixed).comp (measurable_const.prodMk measurable_id))
  rw [Measure.map_dirac' hgraph]

/-- At the same supplied contact, discarding the retained output leaves the
Dirac mass at the exact mutated fixed state. -/
theorem definition75WindowedCompatibleAtomStateUpdateKernel_apply_eq_dirac_of_contact
    {d : ℕ}
    (presentation : M.Definition73AtomBranchPresentation atom)
    (hintegrated : presentation.Definition73TopEdgesIntegrated)
    (hpath : M.LinePathWellFormed)
    (layers : LayerData M) (tau : PositiveLayerWidth) (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    {time : ℝ}
    (hwindow : time ∈
      definition75ClosedInductionTimeWindow layers tau atom tMin)
    (hincoming : time ∈ definition73IncomingTimes
      ((presentation.incomingPhasePair state.1.1).1.1 -
        (presentation.incomingPhasePair state.1.1).2.1)
      ((presentation.incomingPhasePair state.1.1).1.2 -
        (presentation.incomingPhasePair state.1.1).2.2))
    (hcontact :
      ‖(presentation.incomingPhasePair state.1.1).1.1 -
          (presentation.incomingPhasePair state.1.1).2.1 +
        time • ((presentation.incomingPhasePair state.1.1).1.2 -
          (presentation.incomingPhasePair state.1.1).2.2)‖ = epsilon) :
    let output :=
      presentation.definition75CompatibleSerialPhaseTimeOutputOfTopEdgesIntegrated
        hintegrated zFixed epsilon time
          (presentation.incomingPhasePair state.1.1)
    presentation.definition75WindowedCompatibleAtomStateUpdateKernel
        hpath layers tau tMin epsilon zFixed state =
      Measure.dirac
        (presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
          (state, output)) := by
  dsimp only
  rw [presentation.definition75WindowedCompatibleAtomStateUpdateKernel_apply
      hpath layers tau tMin epsilon zFixed state,
    presentation.definition75WindowedCompatibleAtomPhaseTimeKernel_apply_eq_dirac_of_topEdgesIntegrated
      hintegrated layers tau tMin epsilon zFixed state hwindow hincoming
        hcontact]
  have hupdate : Measurable
      (fun output : presentation.Definition73CompatibleLocalPhaseTimeOutput
          zFixed ↦
        presentation.definition73UpdateFixedPhaseTimeState hpath zFixed
          (state, output)) :=
    (presentation.measurable_definition73UpdateFixedPhaseTimeState
      hpath zFixed).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_dirac' hupdate]

end RawIncidence.Definition73AtomBranchPresentation

end

end Boltzmann.Molecule
