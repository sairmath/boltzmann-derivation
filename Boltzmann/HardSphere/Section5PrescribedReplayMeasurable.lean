module

public import Boltzmann.HardSphere.Section15PrescribedFlowMeasurable
public import Boltzmann.HardSphere.Section15PrescribedReplayFlowAgreement

/-!
# The same measurable extension represents the existing Chapter-5 replay flow

Reuse the proved equality of the two computed rules and their actual flows.
The newly proved whole-flow measurability therefore belongs to the existing
Chapter-5 physical replay, not to a second dynamics implementation. This
extends the already available measurability on particular reduction supports
to ordinary initial volume and joint query/input measure. Original geometric
Definition-3.17 identification and support-factorization questions remain
separate; neither is inferred from equality of computed rules.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

/-- The SAME real-query measurable extension agrees with the existing
Chapter-5 replay on one initial conull set before all nonnegative queries. -/
theorem ae_section15PrescribedFlowExtension_eq_section5Replay_allQueries
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume, ∀ query : ℝ≥0,
      section15PrescribedFlowExtension positive labels ((query : ℝ), initial) =
        (alexanderModifiedDynamicsRegularRealization dimension positive
          (section5CausalReplayGoverning labels)).flowMap query initial := by
  filter_upwards [ae_section15PrescribedFlowExtension_allQueries_allFallbacks wf dimension positive labels,
    ae_section15ConstructedPrescribedSelection_eq_section5Replay wf dimension positive labels]
    with initial extension agreement
  intro query
  exact (extension query (fun _ state => state)).trans (agreement (fun _ state => state) query)

/-- Whole initial-volume AE measurability of the unchanged existing replay,
without restricting to a supplied associated-reduction support. -/
theorem aemeasurable_section5CausalReplayFlowMap
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) (query : ℝ≥0) :
    AEMeasurable ((alexanderModifiedDynamicsRegularRealization dimension positive
      (section5CausalReplayGoverning labels)).flowMap query) volume := by
  apply (aemeasurable_section15PrescribedFlowMap wf dimension positive labels query).congr
  filter_upwards [ae_section15ConstructedPrescribedSelection_eq_section5Replay
    wf dimension positive labels] with initial agreement
  exact agreement (fun _ state => state) query

/-- Joint query/input AE measurability for every nonnegative-query measure,
using the same proved initial conull agreement and original replay map. -/
theorem aemeasurable_section5CausalReplayFlowMap_joint
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) (queryMeasure : Measure ℝ≥0) :
    AEMeasurable (fun state : ℝ≥0 × Configuration d data.incidence.lineCount =>
      (alexanderModifiedDynamicsRegularRealization dimension positive
        (section5CausalReplayGoverning labels)).flowMap state.1 state.2)
      (queryMeasure.prod volume) := by
  apply (aemeasurable_section15PrescribedFlowMap_joint wf dimension positive labels queryMeasure).congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_section15ConstructedPrescribedSelection_eq_section5Replay
      wf dimension positive labels)] with state agreement
  exact agreement (fun _ state => state) state.1

end
end Boltzmann.HardSphere
