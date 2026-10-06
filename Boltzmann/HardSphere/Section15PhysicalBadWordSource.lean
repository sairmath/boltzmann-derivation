module

public import Boltzmann.HardSphere.Section15CanonicalExtendedWord
public import Boltzmann.HardSphere.Section15CausalCapGoodAgreement
public import Boltzmann.HardSphere.Section15ComponentCapsTransport
public import Boltzmann.Molecule.PhysicalOpenGapCountableWordChoice

/-!
# The measurable bad source of literal physical E collision words

Source: Definitions 4.1, 4.6, Proposition 4.7 and Appendix A. An original
initial configuration is bad precisely when a genuine open-gap E branch
admits it and that SAME finite word violates an original component cap.
The union is countable in the actual ordered-pair words, not an enumeration
of molecules or an invented error function. Repeated events and all
original particle labels remain unchanged.

Joint real-query/input measurability uses the proved original branch-source
measurability. Canonical E coverage is pointwise for a supplied finite E
history, including empty words and terminal incoming values. It does not
specialize any AE rigidity result to an arbitrary initial configuration.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Section15
open Boltzmann.Molecule MeasureTheory Set
noncomputable section

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
  (labels : NormalizedLineLabeling M) (Lambda Gamma : ℕ)

/-- Literal original E branch sources with a genuinely cap-bad word. -/
def section15PhysicalBadWordSource (query : ℝ) : Set (Configuration d M.lineCount) :=
  {initial | ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
    initial ∈ (definition73PhysicalOpenGapCollisionWordBranch he labels 0 query word).source ∧
      ¬ (section15LineWordGraph word).Section15ComponentCaps Lambda Gamma}

/-- Query time and every original physical coordinate vary jointly. -/
theorem measurableSet_section15PhysicalBadWordSource_joint :
    MeasurableSet {state : ℝ × Configuration d M.lineCount |
      state.2 ∈ section15PhysicalBadWordSource he labels Lambda Gamma state.1} := by
  classical
  change MeasurableSet {state : ℝ × Configuration d M.lineCount |
    ∃ word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2},
      state.2 ∈ (definition73PhysicalOpenGapCollisionWordBranch he labels 0 state.1 word).source ∧
        ¬ (section15LineWordGraph word).Section15ComponentCaps Lambda Gamma}
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro word
  by_cases bounded : (section15LineWordGraph word).Section15ComponentCaps Lambda Gamma
  · simpa only [bounded, not_true_eq_false, and_false, Set.ofPred_false] using MeasurableSet.empty
  · have lift : Measurable (fun state : ℝ × Configuration d M.lineCount =>
        (((0 : ℝ), state.1), state.2)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have source := (measurableSet_definition73PhysicalOpenGapCollisionWordBranch_source_joint
      (d := d) he labels word).preimage lift
    simpa only [Set.preimage_ofPred_eq, bounded, not_false_eq_true, and_true] using source

/-- Each fixed original query has a measurable literal bad domain. -/
theorem measurableSet_section15PhysicalBadWordSource (query : ℝ) :
    MeasurableSet (section15PhysicalBadWordSource (d := d) he labels Lambda Gamma query) :=
  (measurableSet_section15PhysicalBadWordSource_joint he labels Lambda Gamma).preimage
    (f := fun initial : Configuration d M.lineCount => (query, initial))
    (measurable_const.prodMk measurable_id)

end
end Boltzmann.HardSphere.Section15

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate
open Boltzmann.Molecule Section15
open scoped NNReal
noncomputable section

/-- The SAME canonical actual E word belongs to its original physical
open-gap branch source. This is pointwise coverage, not an AE converse. -/
theorem section15_canonical_extended_physical_source
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M) {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query) :
    initial ∈ (definition73PhysicalOpenGapCollisionWordBranch he labels 0 (query : ℝ)
      (regular.strictPastCanonicalCollisionLineWord labels)).source := by
  rw [definition73PhysicalOpenGapCollisionWordBranch_source]
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  change definition73ActualCollisionWordOpenGapGate he _ 0 (query : ℝ)
    (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)
  rw [chart]
  exact certificate.section15_canonical_extended_word_gate labels regular

/-- A bad canonical actual line word puts its SAME original initial
configuration in the measurable physical bad source. -/
theorem section15_mem_physicalBadWordSource_of_canonical_bad
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M) (Lambda Gamma : ℕ) {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (bad : ¬ (section15LineWordGraph
      (regular.strictPastCanonicalCollisionLineWord labels)).Section15ComponentCaps Lambda Gamma) :
    initial ∈ section15PhysicalBadWordSource he labels Lambda Gamma (query : ℝ) :=
  ⟨regular.strictPastCanonicalCollisionLineWord labels,
    certificate.section15_canonical_extended_physical_source he labels regular, bad⟩

/-- A cap violation of the ORIGINAL physical collision graph gives
membership, using the exact canonical event/particle labeling transport. -/
theorem section15_mem_physicalBadWordSource_of_actual_bad
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M) (Lambda Gamma : ℕ) {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (bad : ¬ (orderedPhysicalCollisionWordGraph
      regular.strictPastCollisionOrderedPairs).Section15ComponentCaps Lambda Gamma) :
    initial ∈ section15PhysicalBadWordSource he labels Lambda Gamma (query : ℝ) := by
  apply certificate.section15_mem_physicalBadWordSource_of_canonical_bad
    he labels Lambda Gamma regular
  exact fun bounded => bad ((regular.section15_canonicalWord_caps_iff labels Lambda Gamma).mp bounded)

/-- Outside the literal bad source, EVERY supplied finite E history
obeys the original actual component caps. This implication is pointwise. -/
theorem section15_actual_caps_of_not_mem_physicalBadWordSource
    {M : RawIncidence} {d : ℕ} {epsilon : ℝ} (he : 0 < epsilon)
    {initial : Configuration d M.lineCount}
    (certificate : ExtendedDynamicsCertificate epsilon initial)
    (labels : NormalizedLineLabeling M) (Lambda Gamma : ℕ) {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (outside : initial ∉ section15PhysicalBadWordSource he labels Lambda Gamma (query : ℝ)) :
    (orderedPhysicalCollisionWordGraph
      regular.strictPastCollisionOrderedPairs).Section15ComponentCaps Lambda Gamma := by
  by_contra bad
  exact outside (certificate.section15_mem_physicalBadWordSource_of_actual_bad
    he labels Lambda Gamma regular bad)

end
end Boltzmann.HardSphere.ExtendedDynamicsCertificate
