module

public import Boltzmann.Molecule.ActualHistoryPhysicalWordChoice
public import Boltzmann.Molecule.Section15PrescribedWordRigidityAE
public import Boltzmann.HardSphere.Section15PrescribedSelectedWordCoverage
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Actual prescribed flow measurability from the existing bounded word catalogue

The original atom bound supplies the already constructed finite list of
original words. Choose among their exact prescribed physical sources.
Proved actual coverage supplies a candidate, and proved common-domain
rigidity identifies every admitted candidate with the selected trajectory.
The resulting real-query extension is jointly measurable and agrees on
one initial conull set before all nonnegative queries and raw fallbacks.

No finite-existence, matching, source-coverage, boundary-genericity or
flow-measurability premise remains. This concerns the computed prescribed
rule; original geometric Definition-3.17 identification, the physical
indicator, printed (7.8) and a global volume/integral law remain separate.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule MeasureTheory Set
open scoped NNReal
noncomputable section

/-- A concrete total real-query extension, using the unchanged bounded
original-word catalogue and exact prescribed physical branch sources. -/
def section15PrescribedFlowExtension
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) :
    ℝ × Configuration d data.incidence.lineCount → Configuration d data.incidence.lineCount :=
  fun state => definition73HistoryPhysicalWordChoice positive
    (section15PrescribedLineWordEnabled labels) labels 0 state.1
    (definition73BoundedCollisionWords data.incidence (Fintype.card data.incidence.Atom)) state.2

/-- The actual finite physical choice is jointly measurable in the real
query and every original initial coordinate, including uncovered inputs. -/
theorem measurable_section15PrescribedFlowExtension
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ} (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) :
    Measurable (section15PrescribedFlowExtension (d := d) positive labels) :=
  (measurable_definition73HistoryPhysicalWordChoice_joint positive
    (section15PrescribedLineWordEnabled labels) labels
    (definition73BoundedCollisionWords data.incidence (Fintype.card data.incidence.Atom))).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

/-- ONE initial conull set precedes ALL nonnegative queries and ALL raw
fallbacks. Both existence of an admitted word and its actual output are
proved upstream and supplied here, not retained as hypotheses. -/
theorem ae_section15PrescribedFlowExtension_allQueries_allFallbacks
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume,
      ∀ (query : ℝ≥0)
        (fallback : ℝ≥0 → Configuration d data.incidence.lineCount → Configuration d data.incidence.lineCount),
        section15PrescribedFlowExtension positive labels ((query : ℝ), initial) =
          (alexanderFiniteCanonicalSelection dimension positive
            (section15PrescribedHistoryGoverning labels)).flowMapWithFallback fallback query initial := by
  let selection := alexanderFiniteCanonicalSelection dimension positive
    (section15PrescribedHistoryGoverning labels)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp selection.exceptional_null,
    section15_ae_prescribed_allFiniteQueries_word_length_and_output
      (data := data) (by omega : 0 < d) positive] with initial outside rigid
  intro query
  let certificate := selection.certificate initial outside
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible, alexanderFiniteCanonicalSelection_finite dimension positive
      (section15PrescribedHistoryGoverning labels) initial outside query⟩
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  have covered : ∃ word ∈ definition73BoundedCollisionWords data.incidence
      (Fintype.card data.incidence.Atom),
      initial ∈ (definition73HistoryPhysicalWordBranch positive
        (section15PrescribedLineWordEnabled labels) labels 0 (query : ℝ) word []).source := by
    obtain ⟨word, bounded, source, _output⟩ :=
      section15ConstructedPrescribedSelection_word_source_output
        wf dimension positive labels initial outside query
    refine ⟨word, (mem_definition73BoundedCollisionWords_iff _ _).mpr bounded, ?_⟩
    rw [definition73HistoryPhysicalWordBranch_source]
    change definition73HistoryWordGate positive (section15PrescribedLineWordEnabled labels)
      word [] 0 (query : ℝ) (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)
    rw [chart]
    rw [definition73HistoryWordBranch_source] at source
    exact source
  obtain ⟨word, _inCatalogue, source, chosen⟩ :=
    definition73HistoryPhysicalWordChoice_eq_admitted positive
      (section15PrescribedLineWordEnabled labels) labels 0 (query : ℝ)
      (definition73BoundedCollisionWords data.incidence (Fintype.card data.incidence.Atom)) initial covered
  rw [definition73HistoryPhysicalWordBranch_source] at source
  change definition73HistoryWordGate positive (section15PrescribedLineWordEnabled labels)
    word [] 0 (query : ℝ) (definition73PhysicalLineClockMeasurableEquiv labels 0 initial) at source
  rw [chart] at source
  have actualOutput := (rigid labels certificate query regular word source).2
  intro fallback
  change definition73HistoryPhysicalWordChoice positive (section15PrescribedLineWordEnabled labels)
    labels 0 (query : ℝ)
    (definition73BoundedCollisionWords data.incidence (Fintype.card data.incidence.Atom)) initial = _
  rw [chosen, selection.flowMapWithFallback_apply_of_not_mem fallback query initial outside]
  change (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).symm
    (definition73ActualCollisionWordBranch positive word
      (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)) = certificate.trajectory query
  rw [chart, actualOutput, MeasurableEquiv.symm_apply_apply]

/-- Every fixed query of the existing selected raw flow is AE measurable,
with no measurability requirement on its exceptional-state fallback. -/
theorem aemeasurable_section15PrescribedFlowMapWithFallback
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence)
    (fallback : ℝ≥0 → Configuration d data.incidence.lineCount → Configuration d data.incidence.lineCount)
    (query : ℝ≥0) :
    AEMeasurable ((alexanderFiniteCanonicalSelection dimension positive
      (section15PrescribedHistoryGoverning labels)).flowMapWithFallback fallback query) volume := by
  have fixed : Measurable (fun initial : Configuration d data.incidence.lineCount =>
      section15PrescribedFlowExtension positive labels ((query : ℝ), initial)) :=
    (measurable_section15PrescribedFlowExtension positive labels).comp
      (measurable_const.prodMk measurable_id)
  apply fixed.aemeasurable.congr
  filter_upwards [ae_section15PrescribedFlowExtension_allQueries_allFallbacks
    wf dimension positive labels] with initial agrees
  exact agrees query fallback

/-- The SAME initial conull set supplies joint AE measurability for any
nonnegative-query measure; no uncountable exceptional union is formed. -/
theorem aemeasurable_section15PrescribedFlowMapWithFallback_joint
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) (queryMeasure : Measure ℝ≥0)
    (fallback : ℝ≥0 → Configuration d data.incidence.lineCount → Configuration d data.incidence.lineCount) :
    AEMeasurable (fun state : ℝ≥0 × Configuration d data.incidence.lineCount =>
      (alexanderFiniteCanonicalSelection dimension positive
        (section15PrescribedHistoryGoverning labels)).flowMapWithFallback fallback state.1 state.2)
      (queryMeasure.prod volume) := by
  have joint : Measurable (fun state : ℝ≥0 × Configuration d data.incidence.lineCount =>
      section15PrescribedFlowExtension positive labels ((state.1 : ℝ), state.2)) :=
    (measurable_section15PrescribedFlowExtension positive labels).comp
      ((measurable_coe_nnreal_real.comp measurable_fst).prodMk measurable_snd)
  apply joint.aemeasurable.congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_section15PrescribedFlowExtension_allQueries_allFallbacks
      wf dimension positive labels)] with state agrees
  exact agrees state.1 fallback

/-- Fixed-query AE measurability of the unchanged identity-fallback map. -/
theorem aemeasurable_section15PrescribedFlowMap
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) (query : ℝ≥0) :
    AEMeasurable ((alexanderFiniteCanonicalSelection dimension positive
      (section15PrescribedHistoryGoverning labels)).flowMap query) volume :=
  aemeasurable_section15PrescribedFlowMapWithFallback
    wf dimension positive labels (fun _ state => state) query

/-- Joint AE measurability of that same original raw selected map. -/
theorem aemeasurable_section15PrescribedFlowMap_joint
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) (queryMeasure : Measure ℝ≥0) :
    AEMeasurable (fun state : ℝ≥0 × Configuration d data.incidence.lineCount =>
      (alexanderFiniteCanonicalSelection dimension positive
        (section15PrescribedHistoryGoverning labels)).flowMap state.1 state.2)
      (queryMeasure.prod volume) :=
  aemeasurable_section15PrescribedFlowMapWithFallback_joint
    wf dimension positive labels queryMeasure (fun _ state => state)

end
end Boltzmann.HardSphere
