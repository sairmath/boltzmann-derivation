module

public import Boltzmann.Molecule.Definition73RawBottomBoundaryKernel
public import Boltzmann.Molecule.Definition75SmallestAtomTimePhaseBridge

/-!
# Proposition 7.5: the exact conditional phase-time kernel carrier

Locked source: arXiv:2408.07818v3, Definition 7.3 and Proposition 7.5,
printed pages 64--67, especially the conditional variables in (7.13).
All bottom-end phases, including empty ends, are parameters. The remaining
coordinates are precisely the existing nonbottom-edge phase carrier and
one real time at every atom, not the full E_* carrier from (7.6).

The actual all-edge state is measurably equivalent to the bottom boundary
times those integration coordinates. Restriction and gluing are literal
coordinate maps. The proved bottom-boundary kernel pushes forward to the
conditional carrier, and gluing back the supplied boundary reconstructs
its full final-state measure using the actual almost-everywhere boundary
support. No mass is normalized or discarded.

The construction retains the existing fixed schedule, presentation family,
all real radii and natural dimensions. It imposes no chronological window
and does not identify its singular kernel with ordinary phase-time volume.
No different-schedule equality, global Delta distribution, equation (7.6)
operator or physical-indicator conclusion of Proposition 7.5 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

open Classical MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

/-- Split the actual all-edge phase/time state into all bottom phases and
the literal nonbottom phase/time integration coordinates. -/
def definition75BottomIntegrationMeasurableEquiv (d : ℕ) (M : RawIncidence) :
    Definition73AllEdgeRealAssociatedVariables d M ≃ᵐ
      Definition73BottomEndPhaseConfiguration d M ×
        Definition75IntegrationPhaseTimeConfiguration d M :=
  (MeasurableEquiv.prodCongr
    (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : M.Edge ↦ PhasePoint d) M.IsBottomEnd)
    (MeasurableEquiv.refl (Definition73RealAtomTimes M))).trans
      MeasurableEquiv.prodAssoc

variable {M : RawIncidence} {d : ℕ}

/-- Restrict the phases to actual nonbottom edges and retain every real
atom time without reindexing. -/
def definition75RestrictIntegrationPhaseTime
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    Definition75IntegrationPhaseTimeConfiguration d M :=
  (fun edge ↦ state.1 edge.1, state.2)

/-- Both coordinates of the measurable chart are the literal restrictions;
the second block keeps the original complete atom-time function. -/
theorem definition75BottomIntegrationMeasurableEquiv_apply
    (state : Definition73AllEdgeRealAssociatedVariables d M) :
    definition75BottomIntegrationMeasurableEquiv d M state =
      (definition73BottomEndPhaseRestriction state.1,
        definition75RestrictIntegrationPhaseTime state) := rfl

/-- The literal conditional-coordinate restriction is measurable. -/
theorem measurable_definition75RestrictIntegrationPhaseTime :
    Measurable (definition75RestrictIntegrationPhaseTime (d := d) (M := M)) :=
  (definition75BottomIntegrationMeasurableEquiv d M).measurable.snd

/-- Reconstruct the all-edge state by gluing the supplied bottom phases to
the literal nonbottom phase/time coordinates through the exact chart. -/
def definition75GlueBottomIntegration
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (phaseTimes : Definition75IntegrationPhaseTimeConfiguration d M) :
    Definition73AllEdgeRealAssociatedVariables d M :=
  (definition75BottomIntegrationMeasurableEquiv d M).symm (bottom, phaseTimes)

/-- At a fixed bottom boundary, reconstruction is measurable. -/
theorem measurable_definition75GlueBottomIntegration
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    Measurable (definition75GlueBottomIntegration bottom) :=
  (definition75BottomIntegrationMeasurableEquiv d M).symm.measurable.comp
    (measurable_const.prodMk measurable_id)

/-- Gluing recovers the supplied bottom block, all nonbottom phases, and
the entire original atom-time function exactly. -/
theorem definition75GlueBottomIntegration_coordinates
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (phaseTimes : Definition75IntegrationPhaseTimeConfiguration d M) :
    (definition73BottomEndPhaseRestriction
        (definition75GlueBottomIntegration bottom phaseTimes).1,
      definition75RestrictIntegrationPhaseTime
        (definition75GlueBottomIntegration bottom phaseTimes)) =
      (bottom, phaseTimes) :=
  (definition75BottomIntegrationMeasurableEquiv d M).apply_symm_apply (bottom, phaseTimes)

/-- Restriction followed by gluing is actual state equality on the exact
supplied-bottom fiber, not equality modulo unrecorded coordinates. -/
theorem definition75GlueBottomIntegration_restrict
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hbottom : definition73BottomEndPhaseRestriction state.1 = bottom) :
    definition75GlueBottomIntegration bottom
        (definition75RestrictIntegrationPhaseTime state) = state := by
  have hchart : definition75BottomIntegrationMeasurableEquiv d M state =
      (bottom, definition75RestrictIntegrationPhaseTime state) :=
    Prod.ext hbottom rfl
  change (definition75BottomIntegrationMeasurableEquiv d M).symm
    (bottom, definition75RestrictIntegrationPhaseTime state) = state
  rw [← hchart]
  exact (definition75BottomIntegrationMeasurableEquiv d M).symm_apply_apply state

namespace RawIncidence.Definition73AtomLinearization

/-- The actual raw boundary kernel on the precise conditional integration
carrier of (7.13), without interpreting it as ordinary product volume. -/
def definition75ConditionalIntegrationKernel
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (Definition73BottomEndPhaseConfiguration d M)
      (Definition75IntegrationPhaseTimeConfiguration d M) :=
  (schedule.definition73RawBottomBoundaryKernel presentations epsilon).map
    definition75RestrictIntegrationPhaseTime

/-- S-finiteness is inherited from the constructed raw boundary kernel. -/
theorem isSFiniteKernel_definition75ConditionalIntegrationKernel
    (schedule : M.Definition73AtomLinearization)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    IsSFiniteKernel
      (schedule.definition75ConditionalIntegrationKernel (d := d) presentations epsilon) := by
  letI : IsSFiniteKernel
      (schedule.definition73RawBottomBoundaryKernel (d := d) presentations epsilon) :=
    schedule.isSFiniteKernel_definition73RawBottomBoundaryKernel presentations epsilon
  unfold definition75ConditionalIntegrationKernel
  infer_instance

/-- Every actual initial seed extending the same bottom phases gives this
same conditional output measure after the literal complete schedule. -/
theorem definition75ConditionalIntegrationKernel_apply_eq_of_bottomEndAgreement
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M)
    (state : Definition73AllEdgeRealAssociatedVariables d M)
    (hbottom : ∀ edge : M.BottomEnd, state.1 edge.1 = bottom edge) :
    schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom =
      (definition73ForwardKernelComposition
        ((List.ofFn schedule.atomAt).map fun atom ↦
          (presentations atom).definition73RawAtomStateKernel epsilon) state).map
        definition75RestrictIntegrationPhaseTime := by
  rw [definition75ConditionalIntegrationKernel,
    Kernel.map_apply _ measurable_definition75RestrictIntegrationPhaseTime,
    schedule.definition73RawBottomBoundaryKernel_apply_eq_of_bottomEndAgreement
      hpath presentations epsilon bottom state hbottom]

/-- Gluing the fixed bottom phases reconstructs the full actual raw
boundary measure from its conditional output measure. The proof uses the
proved boundary support and retains the original total mass. -/
theorem definition75ConditionalIntegrationKernel_map_glue
    (schedule : M.Definition73AtomLinearization) (hpath : M.LinePathWellFormed)
    (presentations : M.Definition73AtomBranchPresentationFamily) (epsilon : ℝ)
    (bottom : Definition73BottomEndPhaseConfiguration d M) :
    (schedule.definition75ConditionalIntegrationKernel presentations epsilon bottom).map
        (definition75GlueBottomIntegration bottom) =
      schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom := by
  rw [definition75ConditionalIntegrationKernel,
    Kernel.map_apply _ measurable_definition75RestrictIntegrationPhaseTime,
    Measure.map_map (measurable_definition75GlueBottomIntegration bottom)
      measurable_definition75RestrictIntegrationPhaseTime]
  have hagrees :
      (definition75GlueBottomIntegration bottom ∘ definition75RestrictIntegrationPhaseTime) =ᵐ[
        schedule.definition73RawBottomBoundaryKernel presentations epsilon bottom]
      (id : Definition73AllEdgeRealAssociatedVariables d M →
        Definition73AllEdgeRealAssociatedVariables d M) := by
    filter_upwards [schedule.definition73RawBottomBoundaryKernel_ae_bottomEndPhase
      hpath presentations epsilon bottom] with state hstate
    exact definition75GlueBottomIntegration_restrict bottom state hstate
  rw [Measure.map_congr hagrees, Measure.map_id]

end RawIncidence.Definition73AtomLinearization

end

end Boltzmann.Molecule
