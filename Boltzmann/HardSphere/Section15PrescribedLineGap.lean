module

public import Boltzmann.HardSphere.Section15PrescribedFreeGap
public import Boltzmann.HardSphere.Section15CausalCanonicalWordPrefix
public import Boltzmann.Molecule.Section15PrescribedWordBranch

/-!
# The computed prescribed rule on the original actual line word

The inverse-label image of the actual physical word returns that same
unordered physical word under the original normalized labels. The concrete
line-word rule therefore equals the actual history Boolean, including
failed matching. Actual free-flight readers exclude enabled line contacts,
and the original certificate enables each actual canonical next event.

The generic canonical-word prefix identities are reused. No causal cap
rule, independent word, successful replay or geometric oracle is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
open scoped NNReal
noncomputable section

/-- Original inverse labeling followed by physical reading retains all
events and their order, forgetting only each pair's orientation. -/
theorem section15PrescribedPhysicalWordOfLines_physicalWordLines
    {data : MoleculeData} (labels : NormalizedLineLabeling data.incidence)
    (word : List {pair : Fin data.incidence.lineCount × Fin data.incidence.lineCount // pair.1 ≠ pair.2}) :
    section15PrescribedPhysicalWordOfLines labels (section15PhysicalWordLines labels word) =
      word.map (fun pair => distinctParticlePair pair.1.1 pair.1.2 pair.2) := by
  simp [section15PrescribedPhysicalWordOfLines, section15PhysicalWordLines,
    section15LinePairLabelEquiv, List.map_map, Function.comp_def]

/-- The actual strict word supplies the precise history Boolean, with
no successful-matching or event-at-query exclusion premise. -/
theorem section15PrescribedLineWordEnabled_actual_iff
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    (labels : NormalizedLineLabeling data.incidence)
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (first second : data.incidence.Line) (different : first ≠ second) :
    section15PrescribedLineWordEnabled labels
        (section15PhysicalWordLines labels regular.strictPastCollisionOrderedPairs) first second ↔
      section15PrescribedHistoryGoverning labels query
        (admissibleHistoryOfTrajectory gamma regular.admissible query)
        (distinctParticlePair (labels first) (labels second) (labels.injective.ne different)) = true := by
  rw [section15PrescribedLineWordEnabled_iff labels _ first second different,
    section15PrescribedPhysicalWordOfLines_physicalWordLines,
    section15PrescribedHistoryGoverning_regular_iff labels regular _ rfl]
  rfl

end
end Boltzmann.Molecule

namespace Boltzmann.HardSphere.ModifiedDynamicsCertificate
open Boltzmann.Molecule Set
open scoped NNReal
noncomputable section

variable {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
  {initial : Configuration d data.incidence.lineCount}
  (labels : NormalizedLineLabeling data.incidence)
  (certificate : ModifiedDynamicsCertificate epsilon
    (section15PrescribedHistoryGoverning labels) initial)

/-- The original labeled affine reader transfers the proved physical
exclusion to exactly the measurable prescribed open-gap filter. -/
theorem section15_prescribedLineGap_of_reader
    {a b : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory b)
    (interval : CollisionFreeInterval epsilon certificate.trajectory a b)
    (phases : Definition73LinePhaseConfiguration d data.incidence)
    (reader : ∀ query ∈ Ioo a b, ∀ line,
      certificate.trajectory query (labels line) =
        Kinetic.freeTransport (query : ℝ) (phases line)) :
    definition73HistoryWordOpenGap (section15PrescribedLineWordEnabled labels)
      (section15PhysicalWordLines labels regular.strictPastCollisionOrderedPairs)
      epsilon (a : ℝ) (b : ℝ) phases := by
  intro first second different enabled member inside
  have physicalReader : ∀ query ∈ Ioo a b, ∀ particle,
      certificate.trajectory query particle =
        Kinetic.freeTransport (query : ℝ) (phases (labels.symm particle)) := by
    intro query inside particle
    simpa only [labels.apply_symm_apply] using reader query inside (labels.symm particle)
  have excluded := certificate.section15_prescribed_no_strictContact_of_gap_reader
    labels regular interval (fun particle => phases (labels.symm particle))
    physicalReader (labels first) (labels second) (labels.injective.ne different)
    ((section15PrescribedLineWordEnabled_actual_iff labels regular first second different).mp enabled)
    (definition73ActualCollisionContactTime epsilon (phases first, phases second)) inside.1 inside.2
  apply excluded
  simpa only [labels.symm_apply_apply] using
    definition73ActualCollisionContactTime_spec epsilon (z := (phases first, phases second)) member

/-- The original certificate enables this actual canonical next letter
on precisely its strict-past prefix. No enabling premise is supplied. -/
theorem section15_prescribed_canonicalEvent_enabled
    {query : ℝ≥0} (regular : RegularTrajectoryOn epsilon certificate.trajectory query)
    (index : Fin regular.strictPastCollisionCount) :
    section15PrescribedLineWordEnabled labels
      ((regular.strictPastCanonicalCollisionLineWord labels).take index.val)
      (regular.strictPastCollisionLinePair labels index).1.1
      (regular.strictPastCollisionLinePair labels index).1.2 := by
  rw [regular.section15_canonicalWord_prefix_at_event labels index,
    section15PrescribedLineWordEnabled_actual_iff labels _ _ _
      (regular.strictPastCollisionLinePair labels index).2]
  exact ((certificate.exists_collisionAtPair_iff (regular.strictPastCollisionTime index)
    (labels.injective.ne (regular.strictPastCollisionLinePair labels index).2)).mp
      (regular.strictPastCollisionLinePair_collision labels index)).2

end
end Boltzmann.HardSphere.ModifiedDynamicsCertificate
