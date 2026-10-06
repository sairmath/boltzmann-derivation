module

public import Boltzmann.Molecule.Definition75WindowedAtomStateKernel
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-!
# Proposition 7.5 boundary: a measurable dynamic-lower closed-window kernel

Locked source: arXiv:2408.07818v3, Definition 7.3, equations
(7.13)--(7.15), Remark 7.4(3), and Proposition 7.5 proof parts 2--3,
printed pages 64--67.  C345 restricts one compatible atom-output kernel by a
literal closed induction window with a fixed lower endpoint.  This module
allows that endpoint to be an arbitrary measurable real-valued function of
the current fixed phase--time state.

The construction is genuinely state dependent.  It uses a jointly
measurable zero--one density on state times compatible output, rather than a
kernel restriction by one fixed output set.  Every fiber is nevertheless
proved equal to the original compatible atom kernel restricted by the exact
closed set with endpoint `lower state`.  The constant-lower theorem gives an
explicit kernel equality back to C345's implementation.

This module does not select a physical collision or overlap event and does
not compose the dynamic kernels along a schedule.  In particular, it asserts
no deletion or reindexing, normalization, Markov property, schedule
independence, full equation (7.15), or Proposition 7.5 conclusion.
-/

namespace Boltzmann.Molecule

open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RawIncidence

variable {M : RawIncidence}

/-! ## Joint state--output window and its zero--one weight -/

/-- State--compatible-output pairs for which the output's actual time lies
in the atom's literal closed induction window with state-dependent lower
endpoint `lower state`. -/
def definition75DynamicLowerClosedWindowJointSet {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ) :
    Set (Definition73FixedPhaseTimeState d M zFixed ×
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :=
  {source |
    source.2 ∈ presentation.definition75ClosedInductionCompatibleOutputSet
      zFixed layers tau (lower source.1)}

/-- Exact pointwise interpretation of the joint dynamic-lower window. -/
theorem mem_definition75DynamicLowerClosedWindowJointSet_iff {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    {layers : LayerData M} {tau : PositiveLayerWidth}
    {zFixed : Definition73FixedPhaseConfiguration d M}
    {lower : Definition73FixedPhaseTimeState d M zFixed → ℝ}
    {source : Definition73FixedPhaseTimeState d M zFixed ×
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed} :
    source ∈ definition75DynamicLowerClosedWindowJointSet atom presentation
        layers tau zFixed lower ↔
      source.2.1.2 ∈ definition75ClosedInductionTimeWindow layers tau atom
        (lower source.1) :=
  Iff.rfl

/-- The dynamic-lower joint window is measurable when the lower endpoint is
measurable on the exact fixed-state carrier. -/
theorem measurableSet_definition75DynamicLowerClosedWindowJointSet {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower) :
    MeasurableSet
      (definition75DynamicLowerClosedWindowJointSet atom presentation layers
        tau zFixed lower) := by
  let outputTime :
      Definition73FixedPhaseTimeState d M zFixed ×
          presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed → ℝ :=
    fun source ↦ source.2.1.2
  have houtputTime : Measurable outputTime :=
    measurable_snd.comp (measurable_subtype_coe.comp measurable_snd)
  change MeasurableSet
    {source |
      ((definition75AtomLayerLowerTime layers tau atom ≤ outputTime source ∧
          outputTime source ≤
            definition75AtomLayerUpperTime layers tau atom) ∧
        lower source.1 ≤ outputTime source)}
  exact
    ((measurableSet_le measurable_const houtputTime).inter
      (measurableSet_le houtputTime measurable_const)).inter
        (measurableSet_le (hmeas.comp measurable_fst) houtputTime)

/-- The jointly measurable zero--one weight implementing the dynamic closed
window.  Its section at `state` is the indicator of precisely the compatible
output set with lower endpoint `lower state`. -/
def definition75DynamicLowerClosedWindowWeight {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ) :
    Definition73FixedPhaseTimeState d M zFixed →
      presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed →
        ℝ≥0∞ :=
  fun state output ↦
    (presentation.definition75ClosedInductionCompatibleOutputSet zFixed
      layers tau (lower state)).indicator 1 output

@[simp]
theorem definition75DynamicLowerClosedWindowWeight_apply {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (output : presentation.Definition73CompatibleLocalPhaseTimeOutput
      zFixed) :
    definition75DynamicLowerClosedWindowWeight atom presentation layers tau
        zFixed lower state output =
      (presentation.definition75ClosedInductionCompatibleOutputSet zFixed
        layers tau (lower state)).indicator 1 output :=
  rfl

/-- At a fixed state, the curried dynamic weight is exactly the indicator of
the corresponding fixed compatible-output window. -/
theorem definition75DynamicLowerClosedWindowWeight_fiber {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerClosedWindowWeight atom presentation layers tau
        zFixed lower state =
      (presentation.definition75ClosedInductionCompatibleOutputSet zFixed
        layers tau (lower state)).indicator 1 := by
  funext output
  rfl

/-- Joint measurability required by `Kernel.withDensity`; this is not merely
separate measurability of its state sections. -/
theorem measurable_uncurry_definition75DynamicLowerClosedWindowWeight
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower) :
    Measurable
      (Function.uncurry
        (definition75DynamicLowerClosedWindowWeight atom presentation layers
          tau zFixed lower)) := by
  change Measurable
    ((definition75DynamicLowerClosedWindowJointSet atom presentation layers
      tau zFixed lower).indicator 1)
  exact measurable_const.indicator
    (measurableSet_definition75DynamicLowerClosedWindowJointSet atom
      presentation layers tau zFixed lower hmeas)

/-! ## The state-dependent compatible atom-output kernel -/

/-- Weight the original compatible atom-output kernel by the jointly
measurable indicator of the literal window with lower endpoint evaluated at
the current state.  The measurability witness remains an explicit input. -/
def definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (_hmeas : Measurable lower) :
    Kernel (Definition73FixedPhaseTimeState d M zFixed)
      (presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed) :=
  letI : IsSFiniteKernel
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed) :=
    presentation.isSFiniteKernel_definition73CompatibleAtomPhaseTimeKernel
      epsilon zFixed
  Kernel.withDensity
    (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed)
      (definition75DynamicLowerClosedWindowWeight atom presentation layers
        tau zFixed lower)

/-- Every dynamic-lower fiber is exactly the original compatible atom fiber
restricted to the literal closed output set with endpoint `lower state`. -/
theorem definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_apply
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        presentation layers tau epsilon zFixed lower hmeas state =
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed
        state).restrict
          (presentation.definition75ClosedInductionCompatibleOutputSet
            zFixed layers tau (lower state)) := by
  letI : IsSFiniteKernel
      (presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
        zFixed) :=
    presentation.isSFiniteKernel_definition73CompatibleAtomPhaseTimeKernel
      epsilon zFixed
  have hweight :=
    measurable_uncurry_definition75DynamicLowerClosedWindowWeight atom
      presentation layers tau zFixed lower hmeas
  rw [definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel,
    Kernel.withDensity_apply _ hweight,
    definition75DynamicLowerClosedWindowWeight_fiber,
    MeasureTheory.withDensity_indicator_one
      (presentation.measurableSet_definition75ClosedInductionCompatibleOutputSet
        zFixed layers tau (lower state))]

/-- Nonnegative integration against a dynamic-lower fiber is exactly set
integration over its state-dependent literal closed compatible-output set. -/
theorem lintegral_definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower)
    (state : Definition73FixedPhaseTimeState d M zFixed)
    (Q : presentation.Definition73CompatibleLocalPhaseTimeOutput zFixed →
      ℝ≥0∞) :
    ∫⁻ output, Q output
        ∂definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
          presentation layers tau epsilon zFixed lower hmeas state =
      ∫⁻ output in
          presentation.definition75ClosedInductionCompatibleOutputSet
            zFixed layers tau (lower state),
        Q output
        ∂presentation.definition73CompatibleAtomPhaseTimeKernel epsilon
          zFixed state := by
  rw [definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_apply]

/-- The dynamic-lower compatible atom-output kernel is s-finite.  The
indicator density is everywhere either zero or one and hence never top. -/
theorem isSFiniteKernel_definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower) :
    IsSFiniteKernel
      (definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        presentation layers tau epsilon zFixed lower hmeas) := by
  let base :=
    presentation.definition73CompatibleAtomPhaseTimeKernel epsilon zFixed
  letI : IsSFiniteKernel base :=
    presentation.isSFiniteKernel_definition73CompatibleAtomPhaseTimeKernel
      epsilon zFixed
  change IsSFiniteKernel
    (base.withDensity
      (definition75DynamicLowerClosedWindowWeight atom presentation layers
        tau zFixed lower))
  apply ProbabilityTheory.Kernel.IsSFiniteKernel.withDensity
  intro state output
  by_cases houtput : output ∈
      presentation.definition75ClosedInductionCompatibleOutputSet zFixed
        layers tau (lower state)
  · simp [definition75DynamicLowerClosedWindowWeight, houtput]
  · simp [definition75DynamicLowerClosedWindowWeight, houtput]

/-- A dynamic-lower fiber gives zero mass to the complement of its exact
state-dependent literal closed output set. -/
theorem definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_apply_compl
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth) (epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M)
    (lower : Definition73FixedPhaseTimeState d M zFixed → ℝ)
    (hmeas : Measurable lower)
    (state : Definition73FixedPhaseTimeState d M zFixed) :
    definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        presentation layers tau epsilon zFixed lower hmeas state
      (presentation.definition75ClosedInductionCompatibleOutputSet zFixed
        layers tau (lower state))ᶜ = 0 := by
  rw [definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_apply,
    Measure.restrict_apply
      (presentation.measurableSet_definition75ClosedInductionCompatibleOutputSet
        zFixed layers tau (lower state)).compl]
  simp

/-! ## Constant-lower implementation bridge -/

/-- When the measurable lower endpoint is constant, the dynamic-density
implementation is exactly C345's fixed-window kernel, not merely fiberwise
almost everywhere equal to it. -/
theorem definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_const
    {d : ℕ}
    (atom : M.Atom)
    (presentation : M.Definition73AtomBranchPresentation atom)
    (layers : LayerData M) (tau : PositiveLayerWidth)
    (tMin epsilon : ℝ)
    (zFixed : Definition73FixedPhaseConfiguration d M) :
    definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel atom
        presentation layers tau epsilon zFixed
          (fun _ : Definition73FixedPhaseTimeState d M zFixed ↦ tMin)
          measurable_const =
      presentation.definition75WindowedCompatibleAtomPhaseTimeKernel layers
        tau tMin epsilon zFixed := by
  ext state
  rw [definition75DynamicLowerWindowedCompatibleAtomPhaseTimeKernel_apply,
    presentation.definition75WindowedCompatibleAtomPhaseTimeKernel_apply]

end RawIncidence

end

end Boltzmann.Molecule
