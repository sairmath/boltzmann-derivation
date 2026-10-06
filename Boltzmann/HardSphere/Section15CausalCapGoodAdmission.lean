module

public import Boltzmann.HardSphere.Section15ComponentCapsConverse
public import Boltzmann.HardSphere.Section15CanonicalExtendedWord
public import Boltzmann.Molecule.Section15ExtendedCausalWordAdmission
public import Boltzmann.HardSphere.Section15CausalPhysicalCoverage

/-!
# The same actual E word is causally admitted on the cap-good region

Source: arXiv:2408.07818v3, Definitions 4.3 and 4.6, Proposition 4.7
and Appendix A. Final component caps on the ORIGINAL finite E history
give each actual event's preceding gate by the proved insertion converse.
The actual canonical E open-gap word then satisfies the causal gate with
the same word, original line labels, contact times and collision maps.
The complete incoming query output is reused from its actual realization.

The particle-line size reading is explicit. No positive-cap hypothesis,
no terminal-collision exclusion and no assumed E/T agreement enter this
pointwise admission result. A terminal collision is not executed in the
strict word. Physical comparison with a supplied T certificate is a
separate AE-rigidity consequence. No realization or (3.20) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
noncomputable section

/-- Original physical cap bounds enable the same nominal line event,
with the exact original prefix and the supplied labeling. -/
theorem section15LineWord_event_enabled_of_labels_caps
    {M : RawIncidence} (labels : NormalizedLineLabeling M)
    (word : List {pair : M.Line × M.Line // pair.1 ≠ pair.2})
    (Lambda Gamma : ℕ)
    (bounded : (orderedPhysicalCollisionWordGraph
      (section15LineWordLabels labels word)).Section15ComponentCaps Lambda Gamma)
    (index : Fin word.length) :
    section15LineWordPairEnabled .particleLineCount Lambda Gamma (word.take index.val)
      (word.get index).1.1 (word.get index).1.2 := by
  rw [section15LineWordPairEnabled_labels_take_iff]
  have gate := section15Word_events_enabled_of_caps
    (section15LineWordLabels labels word) Lambda Gamma bounded
    (Fin.cast (section15LineWordLabels_length labels word).symm index)
  rw [section15LineWordLabels_get] at gate
  exact gate

end
end Boltzmann.Molecule

namespace Boltzmann.HardSphere.ExtendedDynamicsCertificate
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

variable {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
  {initial : Configuration d M.lineCount}
  (certificate : ExtendedDynamicsCertificate epsilon initial)
  (Lambda Gamma : ℕ) (labels : NormalizedLineLabeling M) {query : ℝ≥0}
  (regular : RegularTrajectoryOn epsilon certificate.trajectory query)

/-- No candidate word is supplied: final actual E caps enable its SAME
canonical word, whose physical gaps and updates are already constructed. -/
theorem section15_canonical_causal_word_gate_of_caps
    (bounded : (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      Lambda Gamma) :
    section15CausalWordGate certificate.diameter_positive .particleLineCount Lambda Gamma
      (regular.strictPastCanonicalCollisionLineWord labels) [] 0 (query : ℝ)
      (fun line => initial (labels line)) := by
  apply section15CausalWordGate_of_extended_prefix_gates certificate.diameter_positive
    .particleLineCount Lambda Gamma (regular.strictPastCanonicalCollisionLineWord labels)
    [] 0 (query : ℝ) (fun line => initial (labels line))
    (certificate.section15_canonical_extended_word_gate labels regular)
  intro index
  rw [List.nil_append]
  apply section15LineWord_event_enabled_of_labels_caps labels _ Lambda Gamma _ index
  rw [regular.section15_canonicalWord_labels_eq labels]
  exact bounded

/-- The actual E input lies in that literal causal physical branch and
its output is the original incoming E query state, not a surrogate flow. -/
theorem section15_canonical_causal_physical_source_output_of_caps
    (bounded : (orderedPhysicalCollisionWordGraph regular.strictPastCollisionOrderedPairs).Section15ComponentCaps
      Lambda Gamma) :
    let word := regular.strictPastCanonicalCollisionLineWord labels
    let branch := section15CausalPhysicalWordBranch certificate.diameter_positive
      .particleLineCount Lambda Gamma labels 0 (query : ℝ) word []
    word.length = regular.strictPastCollisionCount ∧
      initial ∈ branch.source ∧ branch initial = certificate.trajectory query := by
  have chart : definition73PhysicalLineClockMeasurableEquiv labels 0 initial =
      (fun line => initial (labels line)) := by
    funext line
    change Kinetic.freeTransport (-0) (initial (labels line)) = _
    rw [neg_zero, Kinetic.freeTransport_zero]
  refine ⟨regular.strictPastCanonicalCollisionLineWord_length labels, ?_, ?_⟩
  · rw [section15CausalPhysicalWordBranch_source]
    change section15CausalWordGate _ _ _ _ _ _ _ _
      (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)
    rw [chart]
    exact certificate.section15_canonical_causal_word_gate_of_caps Lambda Gamma labels regular bounded
  · change (definition73PhysicalLineClockMeasurableEquiv labels (query : ℝ)).symm
      (definition73ActualCollisionWordBranch certificate.diameter_positive
        (regular.strictPastCanonicalCollisionLineWord labels)
        (definition73PhysicalLineClockMeasurableEquiv labels 0 initial)) = _
    rw [chart, (certificate.physicalQuery_canonicalCollisionWord_of_regularTrajectoryOn
      labels query regular).2.1, MeasurableEquiv.symm_apply_apply]

end
end Boltzmann.HardSphere.ExtendedDynamicsCertificate
