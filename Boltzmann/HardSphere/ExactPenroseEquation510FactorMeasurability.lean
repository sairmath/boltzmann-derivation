module

public import Boltzmann.HardSphere.ExactPenroseEquation529SubdomainL1
public import Boltzmann.HardSphere.Proposition512SubsetConfigurationMeasure

/-!
# Measurability of the certified (5.10) factors from measurable events

Locked source: arXiv:2408.07818v3, Definition 5.3, printed page 38;
equation (5.10), printed page 43.

The three certified (5.10) factors are indicators of events of the
truncated partial dynamics: the reduction event of a cluster, the
interaction event of a joined cluster-edge pair, and the overlap-order
event.  Measurability of those events is a property of the dynamics; from
it every normalized factor is measurable, which is the remaining hypothesis
of CYCLE 341's integrability of the (5.29) output.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory
open scoped NNReal Classical

noncomputable section

variable {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
  {rule : Definition51ModifiedEvolutionRule d N epsilon}

/-- Measurability of the three (5.10) events of the truncated dynamics. -/
structure Definition53TruncatedPartialDynamicsRealization.MeasurableEvents
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule) : Prop where
  cluster : ∀ {ell : ℕ} (M : Definition53OneLayerCMolecule N ell),
    MeasurableSet {z0 | Definition53TruncatedMoleculeEvent truncated M z0}
  pair : ∀ {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (pair : Definition57ExactJoinedClusterEdgePair M),
    MeasurableSet {z0 | Definition57ExactJoinedPairInteractionEvent truncated M boundary z0 pair}
  order : ∀ {ell : ℕ} (M : Definition57OneLayerMolecule ell)
    (ambient : Definition57ExactAmbientRealization N M),
    MeasurableSet {z0 | Definition57ExactCertifiedOverlapOrderEvent truncated M ambient z0}

/-- The indicator of a measurable event is measurable. -/
theorem measurable_definition57PropositionIndicator {α : Type*} [MeasurableSpace α]
    {P : α → Prop} (h : MeasurableSet {x | P x}) :
    Measurable fun x => definition57PropositionIndicator (P x) := by
  have : (fun x => definition57PropositionIndicator (P x)) =
      {x | P x}.indicator fun _ => (1 : ℝ) := by
    funext x
    by_cases hp : P x <;> simp [definition57PropositionIndicator, hp]
  rw [this]
  exact measurable_const.indicator h

theorem measurable_definition53TruncatedMoleculeIndicator
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (hevents : truncated.MeasurableEvents) {ell : ℕ}
    (M : Definition53OneLayerCMolecule N ell) :
    Measurable (definition53TruncatedMoleculeIndicator truncated M) := by
  have : definition53TruncatedMoleculeIndicator truncated M =
      {z0 | Definition53TruncatedMoleculeEvent truncated M z0}.indicator fun _ => (1 : ℝ) := by
    funext z0
    by_cases hp : Definition53TruncatedMoleculeEvent truncated M z0 <;>
      simp [definition53TruncatedMoleculeIndicator, hp]
  rw [this]
  exact measurable_const.indicator (hevents.cluster M)

/-- Every ambient (5.10) factor is measurable when the events are. -/
theorem measurable_definition57ExactEquation510AmbientFactor
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (hevents : truncated.MeasurableEvents) {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (index : Definition57ExactEquation510FactorIndex M) :
    Measurable (definition57ExactEquation510AmbientFactor truncated M boundary index) := by
  rcases index with cluster | pair | u
  · exact measurable_definition53TruncatedMoleculeIndicator truncated hevents _
  · exact measurable_definition57PropositionIndicator (hevents.pair M boundary pair)
  · exact measurable_definition57PropositionIndicator (hevents.order M boundary.ambient)

/-- The chart from the normalized carrier to the ambient partial block is
measurable. -/
theorem measurable_definition57ExactEquation510CarrierChart_symm {ell : ℕ}
    {M : Definition57OneLayerMolecule ell}
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M) :
    Measurable (definition57ExactEquation510CarrierChart (d := d) boundary).symm :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

/-- The merge of a chart image with the zero complement is measurable. -/
theorem measurable_definition57ExactEquation510AmbientLift {ell : ℕ}
    {M : Definition57OneLayerMolecule ell}
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M) :
    Measurable fun z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount =>
      definition51MergeConfiguration boundary.ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d) boundary).symm z) 0 := by
  have hmerge : (fun z : Boltzmann.Configuration d M.molecule.data.incidence.lineCount =>
      definition51MergeConfiguration boundary.ambient.particleSet
        ((definition57ExactEquation510CarrierChart (d := d) boundary).symm z) 0) =
      fun z => (definition51SplitConfigurationMeasurableEquiv d boundary.ambient.particleSet).symm
        ((definition57ExactEquation510CarrierChart (d := d) boundary).symm z, 0) := by
    funext z
    rfl
  rw [hmerge]
  exact (definition51SplitConfigurationMeasurableEquiv d _).symm.measurable.comp
    ((measurable_definition57ExactEquation510CarrierChart_symm boundary).prodMk measurable_const)

/-- **Every normalized certified (5.10) factor is measurable** when the events
are. -/
theorem measurable_definition57ExactEquation510NormalizeAmbientFactor
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (hevents : truncated.MeasurableEvents) {ell : ℕ}
    (M : Definition57OneLayerMolecule ell)
    (boundary : Definition57ExactEquation510CarrierBoundary N ell M)
    (index : Definition57ExactEquation510FactorIndex M) :
    Measurable (definition57ExactEquation510NormalizeAmbientFactor (d := d) boundary
      (definition57ExactEquation510AmbientFactor truncated M boundary index)) :=
  (measurable_definition57ExactEquation510AmbientFactor truncated hevents M boundary index).comp
    (measurable_definition57ExactEquation510AmbientLift boundary)

/-- The measurability hypothesis of CYCLE 341 for the uniform truncated factor
family, discharged by measurable events. -/
theorem measurable_definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
    (truncated : Definition53TruncatedPartialDynamicsRealization
      d N epsilon tau Lambda Gamma rule)
    (hevents : truncated.MeasurableEvents) {ell : ℕ}
    {D : Type} {emb : D → Definition57BoundedOneLayerMolecule N ell}
    (family : Definition57ExactEquation510SubdomainUniformCarrierBoundaryFamily emb)
    (M : D) (i : (definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
      (d := d) truncated family).Index M) :
    Measurable ((definition57ExactEquation510SubdomainUniformTruncatedFactorFamily
      (d := d) truncated family).factor M i) :=
  measurable_definition57ExactEquation510NormalizeAmbientFactor truncated hevents _ (family M) i

end

end Boltzmann.HardSphere
