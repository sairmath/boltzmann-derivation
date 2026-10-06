module

public import Boltzmann.HardSphere.Section15PrescribedCanonicalWord
public import Boltzmann.HardSphere.Section15PrescribedGlobalCollisionBound

/-!
# Actual selected prescribed dynamics are covered by the original word branches

The existing finite canonical selector supplies all regular horizons.
The proved canonical-word source/output theorem applies to that SAME
certificate and the established prescribed replay bound controls its word
length by the original atom count. One initial conull set works before
every query, and each actual word works before every raw fallback choice.

These are genuine branch coverage and complete physical output statements,
not only coverage of an assumed successful history. Competing branch
rigidity and common boundary exclusions are still required before using
a measurable word selector to prove whole-flow measurability.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
open Classical Boltzmann.Molecule MeasureTheory
open scoped NNReal
noncomputable section

/-- Every original good state and every query have a bounded actual word
in the exact prescribed branch source, with the complete selected output. -/
theorem section15ConstructedPrescribedSelection_word_source_output
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence)
    (initial : Configuration d data.incidence.lineCount)
    (outside : initial ∉ (alexanderFiniteCanonicalSelection dimension positive
      (section15PrescribedHistoryGoverning labels)).exceptional) (query : ℝ≥0) :
    ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
      word.length ≤ Fintype.card data.incidence.Atom ∧
      let branch := definition73HistoryWordBranch positive
        (section15PrescribedLineWordEnabled labels) word [] 0 (query : ℝ)
      (fun line => initial (labels line)) ∈ branch.source ∧
      ∀ fallback : ℝ≥0 → Configuration d data.incidence.lineCount → Configuration d data.incidence.lineCount,
        branch (fun line => initial (labels line)) =
          definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
            ((alexanderFiniteCanonicalSelection dimension positive
              (section15PrescribedHistoryGoverning labels)).flowMapWithFallback fallback query initial) := by
  let selection := alexanderFiniteCanonicalSelection dimension positive
    (section15PrescribedHistoryGoverning labels)
  let certificate := selection.certificate initial outside
  let regular : RegularTrajectoryOn epsilon certificate.trajectory query :=
    ⟨certificate.admissible, alexanderFiniteCanonicalSelection_finite dimension positive
      (section15PrescribedHistoryGoverning labels) initial outside query⟩
  have covered := certificate.section15_prescribed_canonical_word_source_output labels regular
  refine ⟨regular.strictPastCanonicalCollisionLineWord labels, ?_, covered.1, ?_⟩
  · rw [regular.strictPastCanonicalCollisionLineWord_length labels]
    exact certificate.section15_prescribed_actual_collisionCount_le labels regular wf
  · intro fallback
    rw [selection.flowMapWithFallback_apply_of_not_mem fallback query initial outside]
    exact covered.2

/-- ONE initial conull set precedes ALL queries; the actual bounded word
at each query represents ALL raw fallbacks with unchanged physical phases. -/
theorem ae_section15ConstructedPrescribedSelection_word_source_output
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (wf : data.WellFormed) (dimension : 2 ≤ d) (positive : 0 < epsilon)
    (labels : NormalizedLineLabeling data.incidence) :
    ∀ᵐ initial : Configuration d data.incidence.lineCount ∂volume, ∀ query : ℝ≥0,
      ∃ word : List {pair : data.incidence.Line × data.incidence.Line // pair.1 ≠ pair.2},
        word.length ≤ Fintype.card data.incidence.Atom ∧
        let branch := definition73HistoryWordBranch positive
          (section15PrescribedLineWordEnabled labels) word [] 0 (query : ℝ)
        (fun line => initial (labels line)) ∈ branch.source ∧
        ∀ fallback : ℝ≥0 → Configuration d data.incidence.lineCount → Configuration d data.incidence.lineCount,
          branch (fun line => initial (labels line)) =
            definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)
              ((alexanderFiniteCanonicalSelection dimension positive
                (section15PrescribedHistoryGoverning labels)).flowMapWithFallback fallback query initial) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (alexanderFiniteCanonicalSelection dimension positive
      (section15PrescribedHistoryGoverning labels)).exceptional_null] with initial outside
  exact section15ConstructedPrescribedSelection_word_source_output
    wf dimension positive labels initial outside

end
end Boltzmann.HardSphere
