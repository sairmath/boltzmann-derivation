module

public import Boltzmann.Estimates.ActualNormalOSectorTrace
public import Boltzmann.Estimates.ActualCSectorTrace
public import Boltzmann.Estimates.ActualLiteralCapEvent

/-!
# C855's actual capped literal sector consumes the kept C/O spatial bounds

The actual original spatial producers and kept-C/O bounds are applied
below to the literal capped input. No private declaration is accessed.

The source test is literally C855's compensated input with the original
event intersected with `fullAllEdgeVelocityCap`. Its unit test is proved
pointwise equal to the actual original graph/sector/clock/cap/dyadic/event
indicator used by C2488 and C2489. Both kept-constructor bounds then apply
to that SAME native trace, original chart, dyadic labels and lattice sector.

This is a capped-event result. It does not remove the cap from an arbitrary
original input, infer an all-edge cap from dyadic radii, transfer source AE
support, or assert that the remaining boxed trace is finite.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualCappedSectorConsumer

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open MoleculeData.GeneralCutData MoleculeData.GeneralCutComponents
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedNormalAngularPrefix ActualMixedUnweightedTrace
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualGeneralFreeFullness ActualLiteralCapEvent
open ActualBottomLocalizationWeights ActualBottomSectorTrace ActualFreeOriginalPositionTube
open scoped ENNReal BigOperators

noncomputable section

/-- The exact original whole set in the released kept-C/O consumer APIs. -/
def originalCappedSector {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    {tree : CutTree data wf} (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection)
    (theta : Angles selection d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (n : ↥data.incidence.endEdges → ℕ) (L : ℝ) :
    Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  {output | (parameterProjection selection d theta, output) ∈
      readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations ∧
    output ∈ originalBottomCellSector ctx data lowest alpha ∧
    output.2 ∈ definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau ∧
    (∀ edge : data.incidence.Edge, ‖(output.1 edge).2‖ ≤ L) ∧
    (∀ edge : ↥data.incidence.endEdges, ‖(output.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge) ∧
    (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm output ∈ event}

/-- C855's literal compensated test with ONLY its original event replaced
by its intersection with the measurable ORIGINAL all-edge cap. -/
def cappedSectorLiteralTest {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ)) (gamma : ℝ)
    {tree : CutTree data wf} (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection)
    (theta : Angles selection d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (n : ↥data.incidence.endEdges → ℕ) (L : ℝ) :
    ℝ≥0∞ × Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞ :=
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let base := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
    (definition73FullLiteralEquation78Input full lowest labels
      ctx.parameters.tau ctx.data.fA initialLinks) input)
  let radiusSector := {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
    ∀ edge : ↥data.incidence.endEdges, ‖(state.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge} ∩
      originalBottomCellSector ctx data lowest alpha
  fun obs => if (parameterProjection selection d theta, obs.2) ∈
      readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
    then radiusSector.indicator
      (fun state => (event ∩ fullAllEdgeVelocityCap full d L).indicator base (chart.symm state) *
        ENNReal.ofReal (Real.exp (2 * gamma *
          ∑ bottom ∈ data.incidence.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2))) obs.2
    else 0

/-- Literal pointwise equality of C855's capped-event unit test and the
released kept-step whole indicator. The full-real chart keeps signed clocks
unchanged and reads EVERY original edge cap exactly. No AE premise occurs. -/
theorem capped_sector_unit_indicator_eq {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    {tree : CutTree data wf} (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection)
    (theta : Angles selection d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (n : ↥data.incidence.endEdges → ℕ) (L : ℝ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let radiusSector := {original : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ∀ edge : ↥data.incidence.endEdges, ‖(original.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge} ∩
        originalBottomCellSector ctx data lowest alpha
    (if (parameterProjection selection d theta, state) ∈
        readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
      then radiusSector.indicator (fun original =>
        if chart.symm original ∈ event ∩ fullAllEdgeVelocityCap full d L ∧
            (chart.symm original).2 ∈
              definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau
        then (1 : ℝ≥0∞) else 0) state else 0) =
      (originalCappedSector ctx data wf full lowest alpha selection choices orientations theta
        presentations event n L).indicator (fun _ => (1 : ℝ≥0∞)) state := by
  intro chart radiusSector
  have capRead : chart.symm state ∈ fullAllEdgeVelocityCap full d L ↔
      ∀ edge : data.incidence.Edge, ‖(state.1 edge).2‖ ≤ L := by
    change (∀ edge : data.incidence.Edge, ‖((chart (chart.symm state)).1 edge).2‖ ≤ L) ↔ _
    rw [chart.apply_symm_apply]
  have timeRead : (chart.symm state).2 = state.2 := rfl
  let whole := originalCappedSector ctx data wf full lowest alpha selection choices
    orientations theta presentations event n L
  by_cases onGraph : (parameterProjection selection d theta, state) ∈
      readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
  · rw [ite_eq_left onGraph]
    by_cases inRadius : state ∈ radiusSector
    · rw [Set.indicator_of_mem inRadius]
      by_cases inUnit : chart.symm state ∈ event ∩ fullAllEdgeVelocityCap full d L ∧
          (chart.symm state).2 ∈ definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau
      · have member : state ∈ whole := ⟨onGraph, inRadius.2,
          (by simpa only [timeRead] using inUnit.2), capRead.mp inUnit.1.2,
          inRadius.1, inUnit.1.1⟩
        rw [ite_eq_left inUnit, Set.indicator_of_mem member]
      · have outside : state ∉ whole := by
          intro member
          apply inUnit
          exact ⟨⟨member.2.2.2.2.2, capRead.mpr member.2.2.2.1⟩,
            (by simpa only [timeRead] using member.2.2.1)⟩
        rw [ite_eq_right inUnit, Set.indicator_of_notMem outside]
    · have outside : state ∉ whole := by
        intro member
        exact inRadius ⟨member.2.2.2.2.1, member.2.1⟩
      rw [Set.indicator_of_notMem inRadius, Set.indicator_of_notMem outside]
  · have outside : state ∉ whole := by
      intro member
      exact onGraph member.1
    rw [ite_eq_right onGraph, Set.indicator_of_notMem outside]

/-- Direct application of C855 to the capped original event, with its unit
test IDENTIFIED pointwise, not replaced by an assumed source/acceptance law.
The coefficient's hypotheses and its original scalar are unchanged. -/
theorem capped_sector_trace_le_coefficient_mul_whole_trace {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (ell : ℕ) (highest : data.layers.bounds.ellHi ≤ ell)
    (layer : ell ≤ ctx.layerCount)
    (h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (bolConstant horizonTime : ℝ)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta bolConstant horizonTime ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ horizonTime)
    {tree : CutTree data wf} (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection)
    (theta : Angles selection d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (n : ↥data.incidence.endEdges → ℕ) (L : ℝ) :
    normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        (cappedSectorLiteralTest ctx data wf full lowest labels initialLinks alpha gamma
          selection choices orientations theta presentations event n L) ≤
      bottomLocalizationCoefficient ctx data lowest alpha *
        normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
          (fun obs => (originalCappedSector ctx data wf full lowest alpha selection
            choices orientations theta presentations event n L).indicator
              (fun _ => (1 : ℝ≥0∞)) obs.2) := by
  let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
  let radiusSector := {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
    ∀ edge : ↥data.incidence.endEdges, ‖(state.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge} ∩
      originalBottomCellSector ctx data lowest alpha
  let unitTest := fun obs : ℝ≥0∞ ×
      Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    if (parameterProjection selection d theta, obs.2) ∈
        readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
    then radiusSector.indicator (fun state =>
      if chart.symm state ∈ event ∩ fullAllEdgeVelocityCap full d L ∧
          (chart.symm state).2 ∈ definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau
      then (1 : ℝ≥0∞) else 0) obs.2 else 0
  have unitEq : unitTest = fun obs =>
      (originalCappedSector ctx data wf full lowest alpha selection choices orientations
        theta presentations event n L).indicator (fun _ => (1 : ℝ≥0∞)) obs.2 := by
    funext obs
    exact capped_sector_unit_indicator_eq ctx data wf full lowest alpha selection
      choices orientations theta presentations event n L obs.2
  have compensated := sector_trace_le_coefficient_mul_unit_trace ctx data wf full
    lowest labels initialLinks alpha gamma comparison ell highest layer h61 bolConstant
    horizonTime gradientBound standing horizon tree selection choices orientations theta
    presentations (event ∩ fullAllEdgeVelocityCap full d L) n
  dsimp only at compensated
  have compensated' : normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
      (cappedSectorLiteralTest ctx data wf full lowest labels initialLinks alpha gamma
        selection choices orientations theta presentations event n L) ≤
    bottomLocalizationCoefficient ctx data lowest alpha *
      normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        unitTest := by
    convert compensated using 1
    congr 2
    apply congrArg (fun test => bottomLocalizationCoefficient ctx data lowest alpha *
      normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta test)
    funext obs
    simp only [unitTest, chart, radiusSector, Set.indicator_apply]
    split_ifs <;> rfl
  rw [unitEq] at compensated'
  exact compensated'

section Normal

variable {source target : MoleculeData} (deletion : ODeletion source target)

local notation "wf" => deletion.sourceWellFormed
local notation "S" => (Finset.univ.erase deletion.site.atom)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- The actual capped literal source passes through C855 compensation and
the genuine kept-O bound into the SAME next graph/box/clock/cap trace. -/
theorem normalKeep_capped_literal_sector_bound {d : ℕ}
    (ctx : MainEstimateCommonContext d)
    (full : source.IsFull) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : source.incidence.BottomEnd → (Fin d → ℤ))
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (ell : ℕ) (highest : source.layers.bounds.ellHi ≤ ell) (layer : ell ≤ ctx.layerCount)
    (h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (bolConstant horizonTime : ℝ)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta bolConstant horizonTime ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ horizonTime)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (choices : Choices next) (orientations : Orientations next)
    (hd : 0 < d) (he : 0 < ctx.parameters.epsilon)
    (n : ↥source.incidence.endEdges → ℕ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (childPresentations : (A).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (L : ℝ) (hL : 0 ≤ L) (theta : Angles next d) :
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
      {state | (parameterProjection next d theta, state) ∈
          readbackGraph next choices orientations (generalCutOutput_free_isFull source wf S full)
            d ctx.parameters.epsilon childPresentations ∧
        state ∈ freeOriginalPositionBox source wf S full ctx alpha L ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A).layers ctx.parameters.tau ∧
        ∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L}
    normalizedUnweightedTracePairing (.normalKeep deletion shape free next)
        choices full d ctx.parameters.epsilon theta
        (cappedSectorLiteralTest ctx source wf full lowest labels initialLinks alpha gamma
          (.normalKeep deletion shape free next) choices orientations theta presentations event n L) ≤
      bottomLocalizationCoefficient ctx source lowest alpha *
        ((ENNReal.ofReal (2 * L) * ENNReal.ofReal (ctx.parameters.tau.1 : ℝ) *
          HardSphere.collisionSphereMeasure d Set.univ *
          volume (Metric.closedBall (0 : Velocity d) L)) *
        normalizedUnweightedTracePairing next choices
          (generalCutOutput_free_isFull source wf S full) d ctx.parameters.epsilon theta
          (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2)) := by
  intro inherited
  have compensated := capped_sector_trace_le_coefficient_mul_whole_trace
    ctx source wf full lowest labels initialLinks alpha gamma comparison ell highest layer
    h61 bolConstant horizonTime gradientBound standing horizon
    (.normalKeep deletion shape free next) choices orientations theta presentations event n L
  have kept := ActualNormalOSectorTrace.normalKeep_original_sector_graph_bound
    deletion ctx full lowest shape free next choices orientations hd he alpha n
    presentations childPresentations event L hL theta
  exact compensated.trans (mul_le_mul_right kept
    (bottomLocalizationCoefficient ctx source lowest alpha))

end Normal

section Collision

variable (source : MoleculeData) (wf : source.WellFormed) (site : source.incidence.Atom)

local notation "S" => (Finset.univ.erase site)
local notation "A" => generalCutOutputData source wf S true
local notation "B" => generalCutOutputData source wf S false
local notation "awf" => generalCutOutputData_wellFormed source wf S true

/-- The SAME actual capped literal sector consumes the genuine kept-C bound,
for either FIRST/LAST geometry, retaining the original scalar and next trace. -/
theorem collisionKeep_capped_literal_sector_bound {d : ℕ}
    (ctx : MainEstimateCommonContext d)
    (full : source.IsFull) (lowest : 1 ≤ source.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling source.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : source.incidence.BottomEnd → (Fin d → ℤ))
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (ell : ℕ) (highest : source.layers.bounds.ellHi ≤ ell) (layer : ell ≤ ctx.layerCount)
    (h61 : ∀ previous : ℕ, previous < ell → CommonProposition61At ctx previous)
    (bolConstant horizonTime : ℝ)
    (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta bolConstant horizonTime ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ horizonTime)
    (kind : source.incidence.atomKind site = .C)
    (shape : (B).incidence.PieceIsThree Finset.univ Finset.univ)
    (free : CutTree (A) (awf)) (next : Selection free)
    (geometry : CGeometry source site) (choices : Choices next)
    (orientations : Orientations next) (hd : 0 < d) (he : 0 < ctx.parameters.epsilon)
    (n : ↥source.incidence.endEdges → ℕ)
    (presentations : source.incidence.Definition73AtomBranchPresentationFamily)
    (childPresentations : (A).incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d source.incidence))
    (L : ℝ) (hL : 0 ≤ L) (theta : Angles next d) :
    let inherited : Set (Definition73AllEdgeRealAssociatedVariables d (A).incidence) :=
      {state | (parameterProjection next d theta, state) ∈
          readbackGraph next choices orientations (generalCutOutput_free_isFull source wf S full)
            d ctx.parameters.epsilon childPresentations ∧
        state ∈ freeOriginalPositionBox source wf S full ctx alpha L ∧
        state.2 ∈ definition73RealAssociatedTimeDomain (A).layers ctx.parameters.tau ∧
        ∀ edge : (A).incidence.Edge, ‖(state.1 edge).2‖ ≤ L}
    normalizedUnweightedTracePairing (.collisionKeep wf site kind shape free next)
        (geometry, choices) full d ctx.parameters.epsilon theta
        (cappedSectorLiteralTest ctx source wf full lowest labels initialLinks alpha gamma
          (.collisionKeep wf site kind shape free next) (geometry, choices) orientations theta
          presentations event n L) ≤
      bottomLocalizationCoefficient ctx source lowest alpha *
        ((ENNReal.ofReal (2 * L) * ENNReal.ofReal (ctx.parameters.tau.1 : ℝ) *
          HardSphere.collisionSphereMeasure d Set.univ *
          volume (Metric.closedBall (0 : Velocity d) L)) *
        normalizedUnweightedTracePairing next choices
          (generalCutOutput_free_isFull source wf S full) d ctx.parameters.epsilon theta
          (fun obs => inherited.indicator (fun _ => (1 : ℝ≥0∞)) obs.2)) := by
  intro inherited
  have compensated := capped_sector_trace_le_coefficient_mul_whole_trace
    ctx source wf full lowest labels initialLinks alpha gamma comparison ell highest layer
    h61 bolConstant horizonTime gradientBound standing horizon
    (.collisionKeep wf site kind shape free next) (geometry, choices) orientations theta
    presentations event n L
  have kept := ActualCSectorTrace.collisionKeep_original_sector_graph_bound
    source wf site ctx full lowest kind shape free next geometry choices orientations
    hd he alpha n presentations childPresentations event L hL theta
  exact compensated.trans (mul_le_mul_right kept
    (bottomLocalizationCoefficient ctx source lowest alpha))

end Collision

end

end Boltzmann.Estimates.ActualCappedSectorConsumer
