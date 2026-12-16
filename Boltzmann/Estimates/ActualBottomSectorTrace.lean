module

public import Boltzmann.Estimates.ActualBottomGaussianCompensation
public import Boltzmann.Molecule.Definition73LiteralRealInputHistory
public import Boltzmann.Molecule.ActualMixedCommonScalar
public import Boltzmann.Molecule.ActualUnweightedFluxDomination

/-!
# Actual one-sector literal input in the SAME retained native word

Paper (9.63) to (9.77): transport the actual bottom-weight compensation
bound through the full real chart, keeping the complete signed-clock
indicator. On one original radius-sqrt(d) sector, the original compensated
input is dominated by its SAME summable coefficient times the unit test.
No global spatial coverage, source-AE transfer, tail deletion, changed
epsilon normalization, or native local gain is inferred here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualBottomSectorTrace

open Classical MeasureTheory Boltzmann.Kinetic Boltzmann.Molecule
open ActualBottomLocalizationWeights ActualBottomGaussianCompensation
open ActualProfileCutTree ActualMixedSelectedSpine ActualMixedSelectedSource
open ActualMixedParameterReader ActualMixedParameterGraphMajorant
open ActualMixedUnweightedTrace ActualUnweightedFluxDomination ActualMixedCommonScalar
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

/-- The original bottom phases with their literal minus shifts. This is
one measurable sector, not an assertion that these sectors cover space. -/
def originalBottomCellSector {d : ℕ} (ctx : MainEstimateCommonContext d)
    (data : MoleculeData) (lowest : 1 ≤ data.layers.bounds.ellLo)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ)) :
    Set (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  {state | ∀ bottom : data.incidence.BottomEnd,
    associatedInputQMLiteralEquation78Phase lowest ctx.parameters.tau state.1 bottom ∈
      latticeCell d (alpha bottom)}

theorem measurableSet_originalBottomCellSector {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ)) :
    MeasurableSet (originalBottomCellSector ctx data lowest alpha) := by
  unfold originalBottomCellSector
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro bottom
  change MeasurableSet {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
    ‖(state.1 bottom.1).1 -
        (definition73BottomEndStartTime lowest ctx.parameters.tau bottom : ℝ) •
          (state.1 bottom.1).2 - latticePosition (alpha bottom)‖ ≤ Real.sqrt (d : ℝ)}
  apply measurableSet_le _ measurable_const
  fun_prop

/-- Pointwise compensation on the actual full-real carrier, retaining
the original entire real strict-clock domain, including its zero sector. -/
theorem full_real_input_compensation_le_coefficient {d : ℕ}
    (ctx : MainEstimateCommonContext d) (data : MoleculeData)
    (wf : data.WellFormed) (full : data.IsFull)
    (lowest : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wf labels ctx.parameters.epsilon)
    (alpha : data.incidence.BottomEnd → (Fin d → ℤ))
    (gamma : ℝ) (comparison : 2 * gamma ≤ 2 * ctx.beta / 5)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (inside : state ∈ originalBottomCellSector ctx data lowest alpha) :
    ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input full lowest labels
          ctx.parameters.tau ctx.data.fA initialLinks)
        ((definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv full).symm state)) *
      ENNReal.ofReal (Real.exp (2 * gamma *
        ∑ bottom ∈ data.incidence.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2)) ≤
      bottomLocalizationCoefficient ctx data lowest alpha := by
  rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight]
  simp only [MeasurableEquiv.apply_symm_apply]
  split_ifs with inTime
  · have bound := literal_bottomWeight_compensation_le_bottomLocalizationCoefficient
      ctx data wf lowest labels initialLinks alpha
      (definition73BottomEndPhaseRestriction state.1) gamma comparison inside
    have energyEq :
        (∑ bottom ∈ data.incidence.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2) =
          ∑ bottom : data.incidence.BottomEnd, ‖(state.1 bottom.1).2‖ ^ 2 :=
      Finset.sum_subtype data.incidence.bottomEndEdges (fun _ => Iff.rfl)
        (fun edge => ‖(state.1 edge).2‖ ^ 2)
    simpa only [energyEq, definition73BottomEndPhaseRestriction] using bound
  · simp only [ENNReal.ofReal_zero, zero_mul]
    exact bot_le

/-- The actual compensated J in one bottom sector is bounded by the SAME
coefficient times its unit test. Coefficient finiteness is produced from
earlier actual P6.1, not assumed. The graph, dyadic end radii, event, real
clock domain and every native kernel/epsilon factor retain their order. -/
theorem sector_trace_le_coefficient_mul_unit_trace {d : ℕ}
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
    (B T : ℝ) (gradientBound : ℝ → ℝ → ℝ → TimeDependentDensity d → Prop)
    (standing : StandingBolBound ctx.beta B T ctx.solution gradientBound)
    (horizon : ctx.time ctx.layerCount ≤ T)
    (tree : CutTree data wf) (selection : Selection tree)
    (choices : Choices selection) (orientations : Orientations selection)
    (theta : Angles selection d)
    (presentations : data.incidence.Definition73AtomBranchPresentationFamily)
    (event : Set (Definition73RealAssociatedVariables d data.incidence))
    (n : ↥data.incidence.endEdges → ℕ) :
    let chart := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv (d := d) full
    let base := fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input full lowest labels
        ctx.parameters.tau ctx.data.fA initialLinks) input)
    let radiusSector := {state : Definition73AllEdgeRealAssociatedVariables d data.incidence |
      ∀ edge : ↥data.incidence.endEdges, ‖(state.1 edge.1).2‖ ≤ (2 : ℝ) ^ n edge} ∩
        originalBottomCellSector ctx data lowest alpha
    let graph := fun state => (parameterProjection selection d theta, state) ∈
      readbackGraph selection choices orientations full d ctx.parameters.epsilon presentations
    let unitTest := fun obs : ℝ≥0∞ ×
        Definition73AllEdgeRealAssociatedVariables d data.incidence =>
      if graph obs.2 then radiusSector.indicator (fun state =>
        if chart.symm state ∈ event ∧ (chart.symm state).2 ∈
            definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau
        then (1 : ℝ≥0∞) else 0) obs.2 else 0
    normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        (fun obs => if graph obs.2 then radiusSector.indicator
          (fun state => event.indicator base (chart.symm state) *
            ENNReal.ofReal (Real.exp (2 * gamma *
              ∑ bottom ∈ data.incidence.bottomEndEdges, ‖(state.1 bottom).2‖ ^ 2))) obs.2
          else 0) ≤
      bottomLocalizationCoefficient ctx data lowest alpha *
        normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
          unitTest := by
  intro chart base radiusSector graph unitTest
  let coefficient := bottomLocalizationCoefficient ctx data lowest alpha
  have massBound := tsum_bottomLocalizationCoefficient_le_of_earlier ctx data wf lowest
    ell highest layer h61 B T gradientBound standing horizon
  have coefficientFinite : coefficient ≠ ⊤ := by
    apply ne_of_lt
    exact lt_of_le_of_lt ((ENNReal.le_tsum alpha).trans massBound)
      (lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩)))
  calc
    _ ≤ normalizedUnweightedTracePairing selection choices full d ctx.parameters.epsilon theta
        (fun obs => coefficient * unitTest obs) := by
      apply normalizedUnweightedTracePairing_mono selection d ctx.parameters.epsilon
        full choices theta
      intro obs
      by_cases onGraph : graph obs.2
      · simp only [ite_eq_left onGraph, unitTest]
        by_cases inRadius : obs.2 ∈ radiusSector
        · simp only [Set.indicator_of_mem inRadius]
          by_cases member : chart.symm obs.2 ∈ event
          · rw [Set.indicator_of_mem member]
            by_cases inTime : (chart.symm obs.2).2 ∈
                definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau
            · have both : chart.symm obs.2 ∈ event ∧ (chart.symm obs.2).2 ∈
                  definition73RealAssociatedTimeDomain data.layers ctx.parameters.tau :=
                ⟨member, inTime⟩
              simp only [ite_eq_left both, mul_one]
              exact full_real_input_compensation_le_coefficient ctx data wf full lowest
                labels initialLinks alpha gamma comparison obs.2 inRadius.2
            · have vanishes : base (chart.symm obs.2) = 0 := by
                dsimp only [base, chart]
                rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight,
                  ite_eq_right inTime, ENNReal.ofReal_zero]
              rw [vanishes, zero_mul]
              exact bot_le
          · rw [Set.indicator_of_notMem member, zero_mul]
            exact bot_le
        · rw [Set.indicator_of_notMem inRadius]
          exact bot_le
      · simp only [ite_eq_right onGraph]
        exact bot_le
    _ = _ := normalizedUnweightedTracePairing_const_mul selection d ctx.parameters.epsilon
      coefficient coefficientFinite full choices theta unitTest

end

end Boltzmann.Estimates.ActualBottomSectorTrace
