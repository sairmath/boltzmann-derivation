module

public import Boltzmann.Molecule.Section5PrescribedNextAtomUniqueness
public import Boltzmann.HardSphere.ClosedHistoryCanonicalPhysicalWord

/-!
# Exact finite next-atom replay of an actual closed history

Source: Definition 3.17's completed-submolecule / next-C-atom conditions,
arXiv:2408.07818v3, p.30. The replay consumes the actual chronological
unordered distinct physical-pair word. Each step uses the EXISTING
MoleculePrescribedGate witness and inserts that exact atom.

Next-atom uniqueness proves that successful replay has one completed
subset. The existing closed-history chronological-word theorem then proves
extension independence of this replay, including terminal incoming germs.
No selector oracle or equality of dynamics is supplied.

This is only the finite combinatorial classification step. Equivalence to
an actual relative topological-prefix reduction, including the printed
layer convention, and existence/locality of the prescribed flow remain
separate. The replay is not yet labeled a closed Definition 3.17 model.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
noncomputable section

/-- Literal finite replay of the existing next-atom rule from a specified
completed set. Failed input words have no replay; no matching is assumed. -/
inductive Section5PrescribedAtomReplay (data : MoleculeData)
    (labels : NormalizedLineLabeling data.incidence) :
    AtomSubmolecule data → List (DistinctParticlePair data.incidence.lineCount) →
      AtomSubmolecule data → Prop
  | nil (completed : AtomSubmolecule data) :
      Section5PrescribedAtomReplay data labels completed [] completed
  | cons {completed final : AtomSubmolecule data}
      {tail : List (DistinctParticlePair data.incidence.lineCount)}
      (pair : DistinctParticlePair data.incidence.lineCount)
      (atom : data.incidence.Atom)
      (ready : IsEnabledNextCollisionAtom data completed atom)
      (intersects : NormalizedParticlePairIntersectsAtAtom data labels pair atom)
      (rest : Section5PrescribedAtomReplay data labels (insert atom completed) tail final) :
      Section5PrescribedAtomReplay data labels completed (pair :: tail) final

/-- A successful real-pair replay has a UNIQUE final completed atom set,
proved by the actual per-pair next-atom uniqueness at every step. -/
theorem Section5PrescribedAtomReplay.final_eq
    {data : MoleculeData} (path : data.incidence.LinePathWellFormed)
    {labels : NormalizedLineLabeling data.incidence}
    {completed firstFinal secondFinal : AtomSubmolecule data}
    {word : List (DistinctParticlePair data.incidence.lineCount)}
    (first : Section5PrescribedAtomReplay data labels completed word firstFinal)
    (second : Section5PrescribedAtomReplay data labels completed word secondFinal) :
    firstFinal = secondFinal := by
  induction first generalizing secondFinal with
  | nil =>
      cases second
      rfl
  | cons pair atom ready intersects rest ih =>
      cases second with
      | cons _ other otherReady otherIntersects otherRest =>
          have atomEq := section5_enabledNextCollisionAtom_eq_of_samePhysicalPair
            path _ pair ready otherReady intersects otherIntersects
          subst other
          exact ih otherRest

end
end Boltzmann.Molecule

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The original chronological strict-event word, retaining both physical
particles and the proof that they are distinct, but forgetting orientation. -/
def RegularTrajectoryOn.section5DistinctCollisionWord
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query) : List (DistinctParticlePair N) :=
  regular.strictPastCollisionOrderedPairs.map fun pair =>
    distinctParticlePair pair.1.1 pair.1.2 pair.2

/-- Different certified futures of the SAME closed finite history give
literally equal distinct-pair words, not merely isomorphic event sets. -/
theorem TrajectoryPrefixEquivalent.section5DistinctCollisionWord_eq
    {d N : ℕ} {epsilon : ℝ} {gamma delta : RawTrajectory d N} {query : ℝ≥0}
    (history : TrajectoryPrefixEquivalent query gamma delta)
    (source : RegularTrajectoryOn epsilon gamma query)
    (target : RegularTrajectoryOn epsilon delta query) :
    source.section5DistinctCollisionWord = target.section5DistinctCollisionWord := by
  unfold RegularTrajectoryOn.section5DistinctCollisionWord
    RegularTrajectoryOn.strictPastCollisionOrderedPairs
  rw [List.map_ofFn, List.map_ofFn,
    List.ofFn_congr (history.strictPastCollisionCount_eq source target)]
  apply congrArg List.ofFn
  funext index
  apply Subtype.ext
  have same := history.strictPastCollisionOrderedPair_sym2_eq source target
    (Fin.cast (history.strictPastCollisionCount_eq source target).symm index)
  simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq,
    distinctParticlePair] using same

/-- Completed atoms are identified by replaying the ACTUAL strict
history from the empty subset, not by selecting a reduction oracle. -/
def RegularTrajectoryOn.Section5ReplaysTo
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (labels : NormalizedLineLabeling data.incidence) (completed : AtomSubmolecule data) : Prop :=
  Section5PrescribedAtomReplay data labels ∅ regular.section5DistinctCollisionWord completed

/-- The same closed history has exactly the same successful completed
subsets; terminal outgoing collisions are never added to the replay. -/
theorem TrajectoryPrefixEquivalent.section5ReplaysTo_iff
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma delta : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (history : TrajectoryPrefixEquivalent query gamma delta)
    (source : RegularTrajectoryOn epsilon gamma query)
    (target : RegularTrajectoryOn epsilon delta query)
    (labels : NormalizedLineLabeling data.incidence) (completed : AtomSubmolecule data) :
    source.Section5ReplaysTo labels completed ↔ target.Section5ReplaysTo labels completed := by
  unfold RegularTrajectoryOn.Section5ReplaysTo
  rw [history.section5DistinctCollisionWord_eq source target]

/-- In particular, two successful classifications of one actual finite
history cannot disagree on its completed ambient atom subset. -/
theorem RegularTrajectoryOn.section5ReplaysTo_unique
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query)
    (path : data.incidence.LinePathWellFormed)
    (labels : NormalizedLineLabeling data.incidence)
    {first second : AtomSubmolecule data}
    (firstReplay : regular.Section5ReplaysTo labels first)
    (secondReplay : regular.Section5ReplaysTo labels second) : first = second :=
  firstReplay.final_eq path secondReplay

end
end Boltzmann.HardSphere

