module

public import Boltzmann.Estimates.ActualFullLeafComponentMeasure
public import Boltzmann.Molecule.ActualMixedUnweightedTrace

/-!
# Exact native full-leaf integration of measurable component products

The SAME normalized actualSource is pushed to the product of its actual
canonical component sources by C2548. Finite-Pi Tonelli then integrates
a supplied product of measurable ENNReal component tests, allowing infinity.
Every actual component and its own epsilon normalization remain.

The second theorem is the literal unweighted .leaf trace, whose observation
is (1, state). No initial-link/event factorization, terminal classification,
finite mass, integrability or sharp whole-word conclusion is assumed.
UNCOMPILED scratch draft; ROOT is the sole compiler.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualFullLeafComponentIntegral

open Classical MeasureTheory Boltzmann.Molecule
open ActualNativeFreeSpine ComponentRestrictionConstruction
open ActualFullLeafComponentMeasure ActualMixedSelectedSpine ActualMixedUnweightedTrace
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable (data : MoleculeData) (wf : data.WellFormed)

local notation "C" => data.incidence.MoleculeComponent
local notation "Part" c => componentRestrictionData data wf {c}
local notation "partWf" c => canonicalRestrictionWellFormed wf {c}
local notation "restriction" c => canonicalComponentRestrictionRealization wf {c}

/-- Integrate a measurable product along the literal component restrictions
against the normalized actual source, with each component normalized once. -/
theorem normalized_actualSource_component_product
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) (he : 0 < epsilon)
    (tests : ∀ c : C,
      Definition73AllEdgeRealAssociatedVariables d (Part c).incidence → ℝ≥0∞)
    (measurableTests : ∀ c, Measurable (tests c)) :
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) *
        (∫⁻ state, ∏ c : C,
          tests c ((restriction c).pullbackAllEdgeRealAssociatedState state)
          ∂actualSource data wf d epsilon) =
      ∏ c : C,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Part c).incidence epsilon) *
          ∫⁻ state, tests c state ∂actualSource (Part c) (partWf c) d epsilon := by
  let mu (c : C) :=
    ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Part c).incidence epsilon) •
      actualSource (Part c) (partWf c) d epsilon
  letI : ∀ c : C, SigmaFinite (actualSource (Part c) (partWf c) d epsilon) := fun c =>
    (canonicalSchedule (partWf c)).sigmaFinite_definition73ScheduledRegularJointMeasure
      (partWf c).linePathWellFormed (canonicalFamily (partWf c)) epsilon
  letI : ∀ c : C, SigmaFinite (mu c) := fun c => by
    dsimp only [mu]
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  let read := fun state : Definition73AllEdgeRealAssociatedVariables d data.incidence =>
    fun c : C => (restriction c).pullbackAllEdgeRealAssociatedState state
  have measurableRead : Measurable read := by
    dsimp only [read, ComponentRestrictionRealization.pullbackAllEdgeRealAssociatedState]
    exact measurable_pi_lambda _ fun c =>
      (measurable_pi_lambda _ fun edge =>
        (measurable_pi_apply ((restriction c).edgeEquiv.symm edge).1).comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun atom =>
        (measurable_pi_apply ((restriction c).atomEquiv.symm atom).1).comp measurable_snd)
  let F : (∀ c : C, Definition73AllEdgeRealAssociatedVariables d (Part c).incidence) →
      ℝ≥0∞ := fun states => ∏ c : C, tests c (states c)
  have measurableF : Measurable F :=
    Finset.measurable_prod Finset.univ
      (fun c _ => (measurableTests c).comp (measurable_pi_apply c))
  have mapEq :
      (ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
        actualSource data wf d epsilon).map read = Measure.pi mu :=
    map_normalized_actualSource_components data wf full d epsilon he
  calc
    _ = ∫⁻ state, F (read state)
        ∂(ENNReal.ofReal (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
          actualSource data wf d epsilon) := by
      rw [lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ states, F states ∂Measure.pi mu := by
      rw [← mapEq]
      exact (lintegral_map measurableF measurableRead).symm
    _ = ∏ c : C, ∫⁻ state, tests c state ∂mu c :=
      FinitePiDensity.lintegral_pi_prod mu tests measurableTests
    _ = _ := by
      simp only [mu, lintegral_smul_measure, smul_eq_mul]

/-- The SAME native .leaf trace of the component-product state test.
The observable's scalar is retained explicitly and evaluates to one at a leaf. -/
theorem normalizedUnweightedTracePairing_leaf_component_product
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) (he : 0 < epsilon)
    (tests : ∀ c : C,
      Definition73AllEdgeRealAssociatedVariables d (Part c).incidence → ℝ≥0∞)
    (measurableTests : ∀ c, Measurable (tests c)) :
    normalizedUnweightedTracePairing (.leaf data wf) PUnit.unit full d epsilon PUnit.unit
        (fun obs => obs.1 * ∏ c : C,
          tests c ((restriction c).pullbackAllEdgeRealAssociatedState obs.2)) =
      ∏ c : C,
        ENNReal.ofReal (definition73AssociatedEpsilonFactor d (Part c).incidence epsilon) *
          ∫⁻ state, tests c state ∂actualSource (Part c) (partWf c) d epsilon := by
  simpa only [normalizedUnweightedTracePairing, one_mul] using
    normalized_actualSource_component_product data wf full d epsilon he tests measurableTests

end

end Boltzmann.Estimates.ActualFullLeafComponentIntegral
