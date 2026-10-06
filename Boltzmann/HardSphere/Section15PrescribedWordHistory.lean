module

public import Boltzmann.Molecule.Section15PrescribedWordMatcher
public import Boltzmann.HardSphere.ClosedHistoryChronologicalWordAgreement

/-!
# The deterministic prescribed matcher depends only on the closed history

Source: arXiv:2408.07818v3, Definitions 3.7, 3.8 and 3.17.
The strict chronological physical word is read on its actual original
indices. Only the intrinsic unordered pairs are compared; independent
ordered witnesses need not have the same orientation. Equal closed
histories give the same computed matcher state. The query-time outgoing
germ is deliberately excluded, including at actual terminal collisions.

No governing oracle, layer index, total finite-history assumption or AE
specialization is present. The legacy zeroLayer_empty field is not used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere
noncomputable section
open Molecule
open scoped NNReal

/-- Original strict chronological word, retaining repeated events and
only forgetting the irrelevant orientation of each physical pair. -/
def RegularTrajectoryOn.section15PrescribedPhysicalWord
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query) : List (DistinctParticlePair N) :=
  regular.strictPastCollisionOrderedPairs.map
    (fun pair => distinctParticlePair pair.1.1 pair.1.2 pair.2)

/-- SAME closed history gives the SAME chronological unordered word.
No claim is made about the chosen orientation or terminal outgoing event. -/
theorem TrajectoryPrefixEquivalent.section15PrescribedPhysicalWord_eq
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N} {query : ℝ≥0}
    (history : TrajectoryPrefixEquivalent query gamma delta)
    (source : RegularTrajectoryOn epsilon gamma query)
    (target : RegularTrajectoryOn epsilon delta query) :
    source.section15PrescribedPhysicalWord = target.section15PrescribedPhysicalWord := by
  apply List.ext_getElem
  · simp only [RegularTrajectoryOn.section15PrescribedPhysicalWord, List.length_map,
      RegularTrajectoryOn.strictPastCollisionOrderedPairs_length]
    exact history.strictPastCollisionCount_eq source target
  · intro index sourceBound targetBound
    have sourceIndex : index < source.strictPastCollisionCount := by
      simpa only [RegularTrajectoryOn.section15PrescribedPhysicalWord, List.length_map,
        RegularTrajectoryOn.strictPastCollisionOrderedPairs_length] using sourceBound
    apply Subtype.ext
    have same := history.strictPastCollisionOrderedPair_sym2_eq source target ⟨index, sourceIndex⟩
    simpa only [RegularTrajectoryOn.section15PrescribedPhysicalWord,
      RegularTrajectoryOn.strictPastCollisionOrderedPairs, List.getElem_map,
      List.getElem_ofFn, distinctParticlePair, Fin.cast] using same

/-- Matching is intrinsic to the actual closed history, including the
failure value. No assumption that the history matches the molecule is made. -/
theorem TrajectoryPrefixEquivalent.section15PrescribedWordState_eq
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma delta : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (history : TrajectoryPrefixEquivalent query gamma delta)
    (source : RegularTrajectoryOn epsilon gamma query)
    (target : RegularTrajectoryOn epsilon delta query)
    (labels : NormalizedLineLabeling data.incidence) :
    section15PrescribedWordState labels source.section15PrescribedPhysicalWord =
      section15PrescribedWordState labels target.section15PrescribedPhysicalWord :=
  congrArg (section15PrescribedWordState labels)
    (history.section15PrescribedPhysicalWord_eq source target)

end
end Boltzmann.HardSphere
