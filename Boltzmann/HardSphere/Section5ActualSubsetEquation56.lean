module

public import Boltzmann.HardSphere.Section5ActualEquation56
public import Boltzmann.HardSphere.Proposition512PartialFlowFiberBridge

/-!
# Actual equation (5.6) on any literal subset with frozen complement

The already proved complete C-class expansion is transported through the
original subset chart. The existing extended-to-partial fiber proof applies
to actual representatives. One ambient output conull set precedes every
full density, including the empty subset and arbitrary frozen coordinates.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace Boltzmann.HardSphere.Section5ActualAE.Topological
open Classical MeasureTheory Boltzmann.Molecule
open scoped NNReal BigOperators
noncomputable section

variable {d N : ℕ} (lambda : Definition51ParticleSubset N)

abbrev actualSubsetParticleCount := Fintype.card (Definition51SubsetLabel lambda)

/-- The literal subset configuration in the existing full physical chart
of its own particle count, with no choice of a new dynamical realization. -/
def actualSubsetPhysicalChart : Definition51PartialConfiguration d lambda ≃
    Definition51FullConfiguration d (actualSubsetParticleCount lambda) :=
  (definition51SubsetConfigurationEquiv d lambda).trans
    (definition51FullConfigurationEquiv d (actualSubsetParticleCount lambda)).symm

variable (hd : 2 ≤ d) {epsilon : ℝ} (positive : 0 < epsilon) (Lambda Gamma : ℕ)

/-- Actual subset dynamics with exactly frozen complementary coordinates. -/
def actualSubsetExtendedFlow (query : ℝ≥0) :
    Definition51FullConfiguration d N → Definition51FullConfiguration d N :=
  definition512ExtendedConfigurationMap lambda
    (fun initial => partialTrajectory hd positive Lambda Gamma lambda initial query)

/-- The original ambient raw fiber is exactly the actual subsystem raw
fiber in its existing finite-particle chart. -/
def actualSubsetRawFiberEquiv (query : ℝ≥0) (output : Definition51FullConfiguration d N) :
    {initial // actualSubsetExtendedFlow lambda hd positive Lambda Gamma query initial = output} ≃
      {initial : Configuration d (actualSubsetParticleCount lambda) //
        (alexanderModifiedDynamicsRegularRealization hd positive
          (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query initial =
            definition51SubsetConfigurationEquiv d lambda (definition51RestrictConfiguration lambda output)} := by
  let first := definition512ExtendedMapPreimageEquiv lambda
    (fun initial => partialTrajectory hd positive Lambda Gamma lambda initial query) output
  let chart := definition51SubsetConfigurationEquiv d lambda
  refine first.trans (chart.subtypeEquiv ?_)
  intro initial
  change chart.symm
    ((alexanderModifiedDynamicsRegularRealization hd positive
      (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query (chart initial)) =
      definition51RestrictConfiguration lambda output ↔ _
  constructor
  · intro equal
    simpa only [Equiv.apply_symm_apply] using congrArg chart equal
  · intro equal
    simpa only [chart, Equiv.symm_apply_apply] using congrArg chart.symm equal

/-- Exact complete fiber-sum transport; no summability or total certificate
is assumed, and every original predecessor is retained. -/
theorem actualSubsetOperator_eq_rawChart (query : ℝ≥0)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) :
    phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma query) density output =
      phaseFiberSumReal
        ((alexanderModifiedDynamicsRegularRealization hd positive
          (section4CausalHistoryGoverning .particleLineCount Lambda Gamma)).flowMap query)
        (fun initial => density (definition51MergeConfiguration lambda
          ((definition51SubsetConfigurationEquiv d lambda).symm initial)
          (definition51RestrictComplementConfiguration lambda output)))
        (definition51SubsetConfigurationEquiv d lambda (definition51RestrictConfiguration lambda output)) := by
  let fibers := actualSubsetRawFiberEquiv lambda hd positive Lambda Gamma query output
  rw [phaseFiberSumReal, phaseFiberSumReal, ← fibers.tsum_eq]
  apply tsum_congr
  intro initial
  change density initial.1 = density (definition51MergeConfiguration lambda
    ((definition51SubsetConfigurationEquiv d lambda).symm
      (definition51SubsetConfigurationEquiv d lambda (definition51RestrictConfiguration lambda initial.1)))
    (definition51RestrictComplementConfiguration lambda output))
  rw [Equiv.symm_apply_apply]
  exact congrArg density (congrArg Subtype.val
    ((definition512ExtendedMapPreimageEquiv lambda
      (fun initial => partialTrajectory hd positive Lambda Gamma lambda initial query) output).symm_apply_apply initial)).symm

omit hd positive Lambda Gamma in
/-- Ambient restriction followed by the exact local physical chart pulls
back null sets, so one local output set works for every frozen complement. -/
theorem actualSubsetPhysicalOutput_quasiMeasurePreserving :
    MeasureTheory.QuasiMeasurePreserving
      (fun output : Definition51FullConfiguration d N =>
        actualSubsetPhysicalChart lambda (definition51RestrictConfiguration lambda output)) volume volume := by
  letI : SigmaFinite (volume : Measure (PhasePoint d)) := by
    change SigmaFinite ((volume : Measure (Position d)).prod (volume : Measure (Velocity d)))
    infer_instance
  letI : SigmaFinite (volume : Measure (Definition51PartialConfiguration d lambda)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  letI : SigmaFinite (volume : Measure (Definition51ComplementConfiguration d lambda)) := by
    rw [volume_pi]
    exact Measure.pi.sigmaFinite _
  have restrict : MeasureTheory.QuasiMeasurePreserving
      (definition51RestrictConfiguration (d := d) lambda) volume volume := by
    have split := (measurePreserving_definition51SplitConfigurationMeasurableEquiv d lambda).quasiMeasurePreserving
    simpa only [Function.comp_def, definition51SplitConfigurationMeasurableEquiv_apply,
      definition51SplitConfiguration, Equiv.coe_fn_mk] using MeasureTheory.QuasiMeasurePreserving.fst split
  have localPreserving := (measurePreserving_definition51FullConfigurationEquiv d (actualSubsetParticleCount lambda)).symm
    (definition51FullConfigurationMeasurableEquiv d (actualSubsetParticleCount lambda))
  exact localPreserving.quasiMeasurePreserving.comp
    ((measurePreserving_definition51SubsetConfigurationEquiv d lambda).quasiMeasurePreserving.comp restrict)

variable {ell : ℕ} (tau : PositiveLayerWidth)

/-- The same original C-class term in the exact subset chart, with the
complement frozen at its output value throughout the full raw fiber. -/
def actualSubsetGeometricCClassOperator
    (cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell Lambda Gamma)
    (density : Definition51FullConfiguration d N → ℝ) (output : Definition51FullConfiguration d N) : ℝ :=
  actualGeometricEdgeClassOperator hd positive tau cls
    (fun initial => density (definition51MergeConfiguration lambda
      ((actualSubsetPhysicalChart lambda).symm initial)
      (definition51RestrictComplementConfiguration lambda output)))
    (actualSubsetPhysicalChart lambda (definition51RestrictConfiguration lambda output))

/-- Actual equation (5.6) on the original literal subset: the full
complement-preserving actual transfer equals its complete actual C-class
sum, with both signed and absolute-density series summable. -/
theorem ae_actualSubsetEquation56 (capPositive : 1 ≤ Lambda) (ellPositive : 1 ≤ ell) :
    ∀ᵐ output : Definition51FullConfiguration d N ∂volume,
      ∀ density : Definition51FullConfiguration d N → ℝ,
        Summable (fun cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell Lambda Gamma =>
          actualSubsetGeometricCClassOperator lambda hd positive Lambda Gamma tau cls (fun initial => |density initial|) output) ∧
        Summable (fun cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell Lambda Gamma =>
          actualSubsetGeometricCClassOperator lambda hd positive Lambda Gamma tau cls density output) ∧
        phaseFiberSumReal (actualSubsetExtendedFlow lambda hd positive Lambda Gamma tau.1) density output =
          ∑' cls : NormalizedPhysicalCClass (actualSubsetParticleCount lambda) ell Lambda Gamma,
            actualSubsetGeometricCClassOperator lambda hd positive Lambda Gamma tau cls density output := by
  filter_upwards [(actualSubsetPhysicalOutput_quasiMeasurePreserving (d := d) lambda).ae
    (ae_actualEquation56 (ell := ell) (Gamma := Gamma) hd positive tau capPositive ellPositive)] with output expansion
  intro density
  let localDensity := fun initial : Definition51FullConfiguration d (actualSubsetParticleCount lambda) =>
    density (definition51MergeConfiguration lambda ((actualSubsetPhysicalChart lambda).symm initial)
      (definition51RestrictComplementConfiguration lambda output))
  obtain ⟨absolute, signed, equal⟩ := expansion localDensity
  refine ⟨absolute, signed, ?_⟩
  rw [actualSubsetOperator_eq_rawChart lambda hd positive Lambda Gamma tau.1 density output]
  simpa only [actualSubsetGeometricCClassOperator, actualSubsetPhysicalChart, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, localDensity] using equal

end
end Boltzmann.HardSphere.Section5ActualAE.Topological
