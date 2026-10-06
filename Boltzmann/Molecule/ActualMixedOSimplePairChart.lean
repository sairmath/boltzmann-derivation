module

public import Boltzmann.Molecule.IsolatedOSimplePairPhaseCharts
public import Boltzmann.Molecule.ActualOneAtomMixedOFixedEvaluation
public import Boltzmann.Molecule.Definition73RegularContactSupport

/-!
# The actual mixed O fiber under one simple-pair convention change


Remark 7.7 and Definitions 7.3/8.2, printed pages 64--70. The source is the
EXISTING original TOP0/BOTTOM1 mixed-fixed O kernel at each supplied fixed
tuple. Its raw atom support proves the actual fixed readback and TOP0 =
BOTTOM0 copy simultaneously, including the zero-contact fibers. No support
or contact equation is supplied by the caller.

The original star/time marginal is then pushed through the scalar-one
simple-pair chart, with every signed clock unchanged. Gluing the transported
fixed parameter recovers exactly the SAME original complete-state measure
and hence the SAME measurable joint test. This does not identify the image
with an independently constructed target kernel, condition an arbitrary
mixed-fixed source, or claim the unrestricted Delta/cut-operator identity.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ActualMixedOSimplePairChart

open Classical MeasureTheory ProbabilityTheory
open ActualFullOneAtomSource ActualOneAtomMixedOFixedSource
open ActualOneAtomMixedOFixedEvaluation IsolatedOSimplePairOrientation
open IsolatedOSimplePairPhaseCharts
open scoped ENNReal

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable {M : RawIncidence} {d : ℕ}
variable (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
  (presentations : M.Definition73AtomBranchPresentationFamily)
  (one : M.atomCount = 1)
  (bottom_shape : ∀ edge : M.Edge, M.IsBottomEnd edge ↔
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 0 ∨
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
  (fixed_shape : ∀ edge : M.Edge, edge ∈ M.fixedEndEdges ↔
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).topEdgeAtSlot 0 ∨
    edge = (presentations (schedule.atomAt
      (Fin.cast one.symm (0 : Fin 1)))).bottomEdgeAtSlot 1)
  (hO : M.atomKind (schedule.atomAt (Fin.cast one.symm (0 : Fin 1))) = .O)
  (epsilon : ℝ)

local notation "Raw" => Definition73AllEdgeRealAssociatedVariables d M
local notation "Fixed" => Definition73FixedPhaseConfiguration d M
local notation "atom" => schedule.atomAt (Fin.cast one.symm (0 : Fin 1))
local notation "p" => presentations (atom)
local notation "pairChart" => fixedPairChart d hpath (p) fixed_shape
local notation "source" => mixedFixedKernel schedule hpath presentations one
  bottom_shape fixed_shape epsilon
local notation "Switched" => exchange M
  (RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot (p) 0)
  (RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot (p) 0)
local notation "fixedChart" => fixedPhaseChart d M
  (RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot (p) 0)
  (RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot (p) 0)
local notation "starChart" => starPhaseChart d M
  (RawIncidence.Definition73AtomBranchPresentation.topEdgeAtSlot (p) 0)
  (RawIncidence.Definition73AtomBranchPresentation.bottomEdgeAtSlot (p) 0)

include hO in
/-- Both readbacks hold on the actual kernel at EVERY original fixed tuple,
not merely almost everywhere in the tuple or under ambient phase volume. -/
theorem ae_mixedFixedKernel_fixed_and_serial (fixed : Fixed) :
    ∀ᵐ state ∂(source) fixed,
      definition73RestrictFixedPhase d M state.1 = fixed ∧
        state.1 ((p).topEdgeAtSlot 0) = state.1 ((p).bottomEdgeAtSlot 0) := by
  let seed : Raw := definition73BottomSeed
    ((bottomPairChart d hpath (p) bottom_shape).symm ((pairChart) fixed))
  have seedIncoming : (p).incomingPhasePair seed.1 = (pairChart) fixed :=
    bottomPairChart_symm_incoming d hpath (p) bottom_shape ((pairChart) fixed)
  change ∀ᵐ state ∂(p).definition73RawAtomStateKernel epsilon seed,
    definition73RestrictFixedPhase d M state.1 = fixed ∧
      state.1 ((p).topEdgeAtSlot 0) = state.1 ((p).bottomEdgeAtSlot 0)
  filter_upwards [schedule.ae_definition73RawAtomStateKernel_self_support
    hpath presentations epsilon (atom) seed] with state support
  have incoming : (p).incomingPhasePair state.1 = (pairChart) fixed :=
    support.1.trans seedIncoming
  have serial : (p).outgoingPhasePair state.1 = (p).incomingPhasePair state.1 := by
    simpa only [hO, definition73SerialOutput] using support.2.2.2
  have firstTop : state.1 ((p).topEdgeAtSlot 0) = ((pairChart) fixed).1 :=
    congrArg Prod.fst (serial.trans incoming)
  have secondBottom : state.1 ((p).bottomEdgeAtSlot 1) = ((pairChart) fixed).2 :=
    congrArg Prod.snd incoming
  refine ⟨?_, firstTop.trans (congrArg Prod.fst incoming).symm⟩
  apply (pairChart).injective
  rw [fixedPairChart_restrict]
  exact Prod.ext firstTop secondBottom

private theorem glue_restrict_of_fixed (fixed : Fixed) (state : Raw)
    (agrees : definition73RestrictFixedPhase d M state.1 = fixed) :
    definition73GlueFixedPhase d M fixed
      (definition73RestrictStarPhase d M state.1) = state.1 := by
  let point : Definition73FixedPhaseFiber d M fixed :=
    ⟨state.1, (definition73AgreesWithFixed_iff_restrictFixedPhase_eq
      d M fixed state.1).mpr agrees⟩
  exact congrArg Subtype.val
    ((definition73StarPhaseFixedFiberMeasurableEquiv d M fixed).apply_symm_apply point)

include hO in
/-- The pushed ORIGINAL star/time marginal, glued to the transported original
fixed tuple, is exactly the original mixed kernel as a complete-state measure.
The atom carrier and every signed time remain literally unchanged. -/
theorem map_mixedFixedKernel_starClockChart_glue (fixed : Fixed) :
    let restrict : Raw → Definition73RealAssociatedVariables d M :=
      fun state => (definition73RestrictStarPhase d M state.1, state.2)
    let chart : Definition73RealAssociatedVariables d M ≃ᵐ
        Definition73RealAssociatedVariables d (Switched) :=
      (starChart).prodCongr (MeasurableEquiv.refl (Definition73RealAtomTimes M))
    let glue : Definition73RealAssociatedVariables d (Switched) → Raw :=
      fun input => (definition73GlueFixedPhase d (Switched)
        ((fixedChart) fixed) input.1, input.2)
    ((((source) fixed).map restrict).map chart).map glue = (source) fixed := by
  let restrict : Raw → Definition73RealAssociatedVariables d M :=
    fun state => (definition73RestrictStarPhase d M state.1, state.2)
  let chart : Definition73RealAssociatedVariables d M ≃ᵐ
      Definition73RealAssociatedVariables d (Switched) :=
    (starChart).prodCongr (MeasurableEquiv.refl (Definition73RealAtomTimes M))
  let glue : Definition73RealAssociatedVariables d (Switched) → Raw :=
    fun input => (definition73GlueFixedPhase d (Switched)
      ((fixedChart) fixed) input.1, input.2)
  have hrestrict : Measurable restrict :=
    ((measurable_definition73RestrictStarPhase d M).comp measurable_fst).prodMk
      measurable_snd
  have hglue : Measurable glue :=
    ((measurable_definition73GlueFixedPhase d (Switched)
      ((fixedChart) fixed)).comp measurable_fst).prodMk measurable_snd
  change ((((source) fixed).map restrict).map chart).map glue = (source) fixed
  rw [Measure.map_map hglue chart.measurable,
    Measure.map_map (hglue.comp chart.measurable) hrestrict]
  calc
    _ = ((source) fixed).map id := by
      apply Measure.map_congr
      filter_upwards [ae_mixedFixedKernel_fixed_and_serial schedule hpath presentations
        one bottom_shape fixed_shape hO epsilon fixed] with state support
      have originalGlue := glue_restrict_of_fixed fixed state support.1
      have copy : definition73GlueFixedPhase d M fixed
          (definition73RestrictStarPhase d M state.1) ((p).topEdgeAtSlot 0) =
        definition73GlueFixedPhase d M fixed
          (definition73RestrictStarPhase d M state.1) ((p).bottomEdgeAtSlot 0) := by
        rw [originalGlue]
        exact support.2
      apply Prod.ext
      · exact (glue_charts_of_copy d M ((p).topEdgeAtSlot 0) ((p).bottomEdgeAtSlot 0)
          fixed (definition73RestrictStarPhase d M state.1) copy).trans originalGlue
      · rfl
    _ = (source) fixed := Measure.map_id

include hO in
/-- SAME-Q change of the actual mixed fiber, including all signed clocks.
No source factorization or independently specified target conditional law
appears on either side. -/
theorem lintegral_mixedFixedKernel_starClockChart (fixed : Fixed)
    {Q : Raw → ℝ≥0∞} (hQ : Measurable Q) :
    let restrict : Raw → Definition73RealAssociatedVariables d M :=
      fun state => (definition73RestrictStarPhase d M state.1, state.2)
    let chart : Definition73RealAssociatedVariables d M ≃ᵐ
        Definition73RealAssociatedVariables d (Switched) :=
      (starChart).prodCongr (MeasurableEquiv.refl (Definition73RealAtomTimes M))
    (∫⁻ input, Q (definition73GlueFixedPhase d (Switched)
        ((fixedChart) fixed) input.1, input.2)
      ∂(((source) fixed).map restrict).map chart) =
        ∫⁻ state, Q state ∂(source) fixed := by
  let restrict : Raw → Definition73RealAssociatedVariables d M :=
    fun state => (definition73RestrictStarPhase d M state.1, state.2)
  let chart : Definition73RealAssociatedVariables d M ≃ᵐ
      Definition73RealAssociatedVariables d (Switched) :=
    (starChart).prodCongr (MeasurableEquiv.refl (Definition73RealAtomTimes M))
  let glue : Definition73RealAssociatedVariables d (Switched) → Raw :=
    fun input => (definition73GlueFixedPhase d (Switched)
      ((fixedChart) fixed) input.1, input.2)
  have hglue : Measurable glue :=
    ((measurable_definition73GlueFixedPhase d (Switched)
      ((fixedChart) fixed)).comp measurable_fst).prodMk measurable_snd
  have same := map_mixedFixedKernel_starClockChart_glue schedule hpath presentations
    one bottom_shape fixed_shape hO epsilon fixed
  change ((((source) fixed).map restrict).map chart).map glue = (source) fixed at same
  change (∫⁻ input, Q (glue input) ∂(((source) fixed).map restrict).map chart) = _
  rw [← lintegral_map hQ hglue, same]

end

end Boltzmann.Molecule.ActualMixedOSimplePairChart
