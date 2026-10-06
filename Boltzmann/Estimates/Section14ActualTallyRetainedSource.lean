module

public import Boltzmann.Estimates.Section14ActualTallyRawSource
public import Boltzmann.Molecule.Definition73FixedTopContactSupport

/-!
# EACH retained root in the complete actual tally raw source

The original retained kernel supplies its exact original BOTTOM marginal.
The complete actual tally's independently constructed raw kernel consumes
that SAME marginal. Existing regular-contact Dirac reconstruction proves
the source identity at EVERY original supplied fixed TOP tuple. No
independent bottom law or terminal native source identity is introduced.
Consumer: the original weighted physical tally input in14.28/P6.1.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.Section14ActualTallyRetainedSource

open Classical MeasureTheory ProbabilityTheory
open RetainedFixedTopDisintegration FixedTopContactSupport
open Section14ActualTallyRawSource
open scoped ENNReal ProbabilityTheory

noncomputable section

private def bottomReader {d : ℕ} (data : MoleculeData)
    (state : Definition73AllEdgeRealAssociatedVariables d data.incidence) :
    Definition73BottomEndPhaseConfiguration d data.incidence :=
  definition73BottomEndPhaseRestriction state.1

private theorem measurable_bottomReader {d : ℕ} (data : MoleculeData) :
    Measurable (bottomReader (d := d) data) :=
  measurable_definition73BottomEndPhaseRestriction.comp measurable_fst

/-- The complete actual tally source is specified before Q, using the
original retained-root BOTTOM marginal with all its correlations. -/
def retained_tally_source {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily) (epsilon : ℝ) :
    Kernel (FixedTopPhase d data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) :=
  actual_tally_raw_source data wf T schedule p epsilon ∘ₖ
    ((retainedFixedTopKernel schedule wf.linePathWellFormed p epsilon).map (bottomReader data))

/-- EACH supplied root uses the SAME original source measure. The actual
raw tally consumes its correlated marginal without replacing its law. -/
theorem retained_tally_source_eq_original {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) :
    retained_tally_source (d := d) data wf T schedule p epsilon =
      retainedFixedTopKernel schedule wf.linePathWellFormed p epsilon := by
  unfold retained_tally_source
  rw [actual_tally_raw_source_eq_original]
  apply Kernel.ext
  intro fixed
  let mu := retainedFixedTopKernel (d := d) schedule wf.linePathWellFormed p epsilon fixed
  let raw := schedule.definition73RawBottomBoundaryKernel (d := d) p epsilon
  rw [Kernel.comp_apply, Kernel.map_apply _ (measurable_bottomReader data)]
  change (mu.map (bottomReader data)).bind raw = mu
  calc
    _ = mu.bind (fun state => raw (bottomReader data state)) :=
      congrArg Measure.join (Measure.map_map raw.measurable (measurable_bottomReader data))
    _ = mu.bind (fun state => Measure.dirac state) := by
      apply Measure.bind_congr_right
      filter_upwards [retainedFixedTopKernel_ae_contact schedule wf.linePathWellFormed p positive fixed]
        with state contact
      exact schedule.definition73RawBottomBoundaryKernel_eq_dirac_of_regularContact
        wf.linePathWellFormed p epsilon (bottomReader data state) state rfl contact
    _ = mu.map id := Measure.bind_dirac_eq_map mu measurable_id
    _ = mu := Measure.map_id

/-- SAME complete measurable Q on the actual complete tally source at
EVERY supplied retained root; all phase and signed clock coordinates stay. -/
theorem retained_tally_source_lintegral {d : ℕ} (data : MoleculeData) (wf : data.WellFormed)
    (T : data.incidence.proposition1217Tally)
    (schedule : data.incidence.Definition73AtomLinearization)
    (p : data.incidence.Definition73AtomBranchPresentationFamily)
    {epsilon : ℝ} (positive : 0 < epsilon) (fixed : FixedTopPhase d data.incidence)
    {Q : Definition73AllEdgeRealAssociatedVariables d data.incidence → ℝ≥0∞} (hQ : Measurable Q) :
    (∫⁻ state, Q state ∂retainedFixedTopKernel schedule wf.linePathWellFormed p epsilon fixed) =
      ∫⁻ bottom, ∫⁻ state, Q state ∂actual_tally_raw_source data wf T schedule p epsilon bottom
        ∂((retainedFixedTopKernel schedule wf.linePathWellFormed p epsilon fixed).map
          (fun state => definition73BottomEndPhaseRestriction state.1)) := by
  have source := congrArg (fun kernel : Kernel (FixedTopPhase d data.incidence)
      (Definition73AllEdgeRealAssociatedVariables d data.incidence) => kernel fixed)
    (retained_tally_source_eq_original data wf T schedule p positive)
  calc
    _ = ∫⁻ state, Q state ∂retained_tally_source data wf T schedule p epsilon fixed :=
      congrArg (fun measure => ∫⁻ state, Q state ∂measure) source.symm
    _ = _ := by
      rw [retained_tally_source, Kernel.lintegral_comp _ _ _ hQ,
        Kernel.map_apply _ (measurable_bottomReader data)]
      rfl

end
end Boltzmann.Molecule.Section14ActualTallyRetainedSource
