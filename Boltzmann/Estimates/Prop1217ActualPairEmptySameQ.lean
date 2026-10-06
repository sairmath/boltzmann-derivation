module

public import Boltzmann.Estimates.ActualFullLeafComponentMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The same signed Q on all actual complete components

The actual44 plus empty-spectator consumer needs the original normalized
source and arbitrary signed observable after literal component regrouping.
The existing component-source map theorem supplies the measure law. Its
public carrier ingredients reconstruct the same measurable state chart,
including every original edge and real atom clock.

These transport interfaces do not produce joint L1 or a gain bound. They
introduce neither a product-Q premise nor an integrability premise. Actual
pair-section estimates and finite original empty boxes must still produce
joint integrability before the signed Fubini consumer is invoked.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.ActualPairEmptySameQ

open Classical MeasureTheory Boltzmann.Molecule
open ActualNativeFreeSpine ActualComponentCarrierPartition
open ComponentRestrictionConstruction
open scoped ENNReal BigOperators

noncomputable section

attribute [local instance 2000] Fintype.ofFinite

variable (data : MoleculeData) (wf : data.WellFormed)

local notation "C" => data.incidence.MoleculeComponent
local notation "Part" c => componentRestrictionData data wf {c}
local notation "partWf" c => canonicalRestrictionWellFormed wf {c}
local notation "restriction" c => canonicalComponentRestrictionRealization wf {c}

/-- Literal reassembly of every original edge and real atom clock. -/
def componentStateChart (d : ℕ) :
    Definition73AllEdgeRealAssociatedVariables d data.incidence ≃ᵐ
      (∀ c : C,
        Definition73AllEdgeRealAssociatedVariables d (Part c).incidence) :=
  (MeasurableEquiv.prodCongr
    ((MeasurableEquiv.piCongrLeft
      (fun _ : data.incidence.Edge => PhasePoint d)
      (edgeSigmaEquiv data wf)).symm.trans
        (MeasurableEquiv.piCurry
          (fun c (_ : (Part c).incidence.Edge) => PhasePoint d)))
    (ActualComponentCoordinates.timeMeasurableEquiv data wf)).trans
      (ActualComponentProductCoordinates.dependentPiProdMeasurableEquiv
        (fun c : C =>
          Definition73AllEdgePhaseConfiguration d (Part c).incidence)
        (fun c : C => Definition73RealAtomTimes (Part c).incidence))

/-- The chart reads the canonical restriction's original state literally. -/
theorem componentStateChart_apply (d : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence)
    (c : C) :
    componentStateChart data wf d state c =
      (restriction c).pullbackAllEdgeRealAssociatedState state := rfl

/-- The original source keeps its original associated epsilon factor. -/
abbrev normalizedActualSource (d : ℕ) (epsilon : ℝ) :=
  ENNReal.ofReal
      (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
    actualSource data wf d epsilon

/-- Every actual complete component retains its own epsilon factor. -/
abbrev normalizedComponentSource (d : ℕ) (epsilon : ℝ) (c : C) :=
  ENNReal.ofReal
      (definition73AssociatedEpsilonFactor d (Part c).incidence epsilon) •
    actualSource (Part c) (partWf c) d epsilon

/-- The existing actual-source map law becomes an exact public chart law. -/
theorem measurePreserving_componentStateChart
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) (he : 0 < epsilon) :
    MeasurePreserving (componentStateChart data wf d)
      (normalizedActualSource data wf d epsilon)
      (Measure.pi (normalizedComponentSource data wf d epsilon)) := by
  refine ⟨(componentStateChart data wf d).measurable, ?_⟩
  change
    (ENNReal.ofReal
        (definition73AssociatedEpsilonFactor d data.incidence epsilon) •
      actualSource data wf d epsilon).map
        (fun state c =>
          (restriction c).pullbackAllEdgeRealAssociatedState state) = _
  exact ActualFullLeafComponentMeasure.map_normalized_actualSource_components
    data wf full d epsilon he

/-- The SAME original signed Q, including every empty spectator.
This is total Bochner transport and does not assert joint integrability. -/
theorem integral_sameQ_components
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) (he : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ) :
    (∫ state, Q state ∂normalizedActualSource data wf d epsilon) =
      ∫ components, Q ((componentStateChart data wf d).symm components)
        ∂Measure.pi (normalizedComponentSource data wf d epsilon) := by
  have preserving :=
    measurePreserving_componentStateChart data wf full d epsilon he
  calc
    _ = ∫ state,
        Q ((componentStateChart data wf d).symm
          (componentStateChart data wf d state))
        ∂normalizedActualSource data wf d epsilon := by
      simp only [MeasurableEquiv.symm_apply_apply]
    _ = _ := preserving.integral_comp'
      (fun components => Q ((componentStateChart data wf d).symm components))

/-- This equivalence transports integrability once actual estimates produce it.
Neither direction assumes the integrability statement as a new input. -/
theorem integrable_sameQ_components_iff
    (full : data.IsFull) (d : ℕ) (epsilon : ℝ) (he : 0 < epsilon)
    (Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ) :
    Integrable Q (normalizedActualSource data wf d epsilon) ↔
      Integrable
        (fun components =>
          Q ((componentStateChart data wf d).symm components))
        (Measure.pi (normalizedComponentSource data wf d epsilon)) := by
  have preserving :=
    measurePreserving_componentStateChart data wf full d epsilon he
  have transport :
      Integrable
        ((fun components =>
          Q ((componentStateChart data wf d).symm components)) ∘
            componentStateChart data wf d)
        (normalizedActualSource data wf d epsilon) ↔
      Integrable
        (fun components =>
          Q ((componentStateChart data wf d).symm components))
        (Measure.pi (normalizedComponentSource data wf d epsilon)) :=
    preserving.integrable_comp_emb
      (componentStateChart data wf d).measurableEmbedding
  simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using transport

end

end Boltzmann.Estimates.ActualPairEmptySameQ
