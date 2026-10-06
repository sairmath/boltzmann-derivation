module

public import Boltzmann.HardSphere.Section5PrescribedHistoryReplay
public import Boltzmann.Molecule.AllLineAtomPrefixSubmoleculeRealization

/-!
# A replayed real history determines an actual induced atom sub-molecule

Source: Definition 3.17, arXiv:2408.07818v3, p.30; the atom-submolecule
operation is made explicit in Definition 8.1(3), p.68. Inserting an enabled
C-atom preserves descendant closure and inserts exactly one new atom.
Starting at the empty subset, a successful replay therefore selects only
C-atoms, is descendant closed, and has EXACTLY the actual strict event count.

The final result constructs the existing complete original-bounds all-line
atom-submolecule realization, with exact retained atom/edge/port carriers.
This is genuine induced geometry, not an assumed reduction relation. It
does not yet identify that geometry's associated trajectory reduction or
the shortened Footnote-6 layer carrier, nor does it claim replay existence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule
open Boltzmann.HardSphere
noncomputable section

/-- Inserting a genuinely enabled atom preserves the original reflexive
descendant closure, including the atom itself. -/
theorem section5_descendantClosed_insert_of_enabled
    {data : MoleculeData} {completed : AtomSubmolecule data}
    {atom : data.incidence.Atom}
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ completed →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ completed)
    (ready : IsEnabledNextCollisionAtom data completed atom) :
    ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ insert atom completed →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ insert atom completed := by
  classical
  intro ancestor descendant member below
  rcases Finset.mem_insert.mp member with equal | member
  · subst ancestor
    by_cases same : descendant = atom
    · exact Finset.mem_insert.mpr (Or.inl same)
    · exact Finset.mem_insert_of_mem (ready.2.2
        ((mem_properDescendantsOf data atom descendant).mpr ⟨same, below⟩))
  · exact Finset.mem_insert_of_mem (closed member below)

/-- Every actual replay preserves descendant closure; no time order is
invented on the ambient atom carrier. -/
theorem Section5PrescribedAtomReplay.descendant_closed
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {completed final : AtomSubmolecule data}
    {word : List (DistinctParticlePair data.incidence.lineCount)}
    (replay : Section5PrescribedAtomReplay data labels completed word final)
    (closed : ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ completed →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ completed) :
    ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ final →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ final := by
  induction replay with
  | nil => exact closed
  | cons pair atom ready intersects rest ih =>
      exact ih (section5_descendantClosed_insert_of_enabled closed ready)

/-- Each replayed collision adds exactly one distinct ambient atom, so
cardinality agrees with the literal number of consumed events. -/
theorem Section5PrescribedAtomReplay.card_eq
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {completed final : AtomSubmolecule data}
    {word : List (DistinctParticlePair data.incidence.lineCount)}
    (replay : Section5PrescribedAtomReplay data labels completed word final) :
    final.card = completed.card + word.length := by
  classical
  induction replay with
  | nil => simp only [List.length_nil, Nat.add_zero]
  | cons pair atom ready intersects rest ih =>
      rw [ih, Finset.card_insert_of_notMem ready.2.1, List.length_cons]
      omega

/-- Genuine replay never creates an O-atom; this is the C-prefix in the
original next-C-atom condition, not a relabeled arbitrary subset. -/
theorem Section5PrescribedAtomReplay.cAtoms
    {data : MoleculeData} {labels : NormalizedLineLabeling data.incidence}
    {completed final : AtomSubmolecule data}
    {word : List (DistinctParticlePair data.incidence.lineCount)}
    (replay : Section5PrescribedAtomReplay data labels completed word final)
    (onlyC : ∀ atom ∈ completed, data.incidence.atomKind atom = .C) :
    ∀ atom ∈ final, data.incidence.atomKind atom = .C := by
  classical
  induction replay with
  | nil => exact onlyC
  | cons pair atom ready intersects rest ih =>
      apply ih
      intro candidate member
      rcases Finset.mem_insert.mp member with rfl | member
      · exact ready.1
      · exact onlyC candidate member

end
end Boltzmann.Molecule

namespace Boltzmann.HardSphere
open Boltzmann.Molecule
open scoped NNReal
noncomputable section

/-- The physically replayed event list has the exact existing strict
collision count, with no global event enumeration or error replacement. -/
theorem RegularTrajectoryOn.section5DistinctCollisionWord_length
    {d N : ℕ} {epsilon : ℝ} {gamma : RawTrajectory d N} {query : ℝ≥0}
    (regular : RegularTrajectoryOn epsilon gamma query) :
    regular.section5DistinctCollisionWord.length = regular.strictPastCollisionCount := by
  rw [RegularTrajectoryOn.section5DistinctCollisionWord, List.length_map]
  exact regular.strictPastCollisionOrderedPairs_length

/-- A successful real history identifies a descendant-closed ambient
subset, not merely a finite set with the right cardinality. -/
theorem RegularTrajectoryOn.section5ReplaysTo_descendant_closed
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    {regular : RegularTrajectoryOn epsilon gamma query}
    {labels : NormalizedLineLabeling data.incidence} {completed : AtomSubmolecule data}
    (replay : regular.Section5ReplaysTo labels completed) :
    ∀ {ancestor descendant : data.incidence.Atom}, ancestor ∈ completed →
      data.incidence.IsDescendant descendant ancestor → descendant ∈ completed :=
  replay.descendant_closed (by simp)

/-- Exact event count of the completed subset selected from the actual
closed history. -/
theorem RegularTrajectoryOn.section5ReplaysTo_card
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    {regular : RegularTrajectoryOn epsilon gamma query}
    {labels : NormalizedLineLabeling data.incidence} {completed : AtomSubmolecule data}
    (replay : regular.Section5ReplaysTo labels completed) :
    completed.card = regular.strictPastCollisionCount := by
  simpa only [Finset.card_empty, Nat.zero_add,
    RegularTrajectoryOn.section5DistinctCollisionWord_length] using replay.card_eq

/-- The identified real-history subset consists of the original ambient
C-atoms, not additional atoms selected outside the incidence carrier. -/
theorem RegularTrajectoryOn.section5ReplaysTo_cAtoms
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    {regular : RegularTrajectoryOn epsilon gamma query}
    {labels : NormalizedLineLabeling data.incidence} {completed : AtomSubmolecule data}
    (replay : regular.Section5ReplaysTo labels completed) :
    ∀ atom ∈ completed, data.incidence.atomKind atom = .C :=
  replay.cAtoms (by simp)

/-- Actual well-formed induced geometry of a successful real history.
All carriers and crossing free ends are supplied by the original-bounds
all-line construction; no reduction witness is assumed here. -/
def RegularTrajectoryOn.section5ReplaySubmoleculeRealization
    {data : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {gamma : RawTrajectory d data.incidence.lineCount} {query : ℝ≥0}
    {regular : RegularTrajectoryOn epsilon gamma query}
    {labels : NormalizedLineLabeling data.incidence} {completed : AtomSubmolecule data}
    (wellFormed : data.WellFormed)
    (replay : regular.Section5ReplaysTo labels completed) :
    AtomSubmoleculeRealization data
      (data.allLineAtomPrefixOriginalBoundsMolecule wellFormed completed
        (RegularTrajectoryOn.section5ReplaysTo_descendant_closed replay)) completed :=
  data.allLineAtomPrefixOriginalBoundsSubmoleculeRealization wellFormed completed
    (RegularTrajectoryOn.section5ReplaysTo_descendant_closed replay)

end
end Boltzmann.HardSphere

