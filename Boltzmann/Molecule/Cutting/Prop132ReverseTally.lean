module

public import Boltzmann.Molecule.Cutting.Prop132ReverseElementary

/-!
# Same chronological original tally decoded from general C/O reversal

Every state and cut atom set is kept literally. The proved general C/O
classification makes each step elementary on the original incidence.
Completeness and Four/33A/33B/44 counts are transported on that same list,
without constructing an unrelated execution or changing splitting data.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- Decode a direction-reversed Run on its literal original atoms and
chronological steps, using the proved general C/O shape correspondence. -/
def proposition132ReverseRun
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (R : M.toyReverse.proposition1217Run) : M.proposition1217Run where
  start := R.start
  steps := R.steps
  piece_subset := R.piece_subset
  elementary := fun sa member =>
    (p132_reverse_elementary_shapes path acyclic sa.1 sa.2).2.2.2.2.2.2.2.mp (R.elementary sa member)
  chain := R.chain
  head := R.head

/-- Completeness transports on the identical chronological cut list. -/
def proposition132ReverseTally
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (T : M.toyReverse.proposition1217Tally) : M.proposition1217Tally where
  toproposition1217Run := proposition132ReverseRun path acyclic T.toproposition1217Run
  complete := T.complete

private theorem count_same {α : Type} (steps : List α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (same : ∀ a, p a ↔ q a) :
    (steps.countP fun a => decide (p a)) = (steps.countP fun a => decide (q a)) := by
  have predicates : (fun a => decide (p a)) = (fun a => decide (q a)) := by
    funext a
    by_cases hp : p a
    · have hq := (same a).mp hp
      simp only [hp, hq, decide_true]
    · have hq : ¬ q a := fun h => hp ((same a).mpr h)
      simp only [hp, hq, decide_false]
  rw [predicates]

/-- Original and reversed complete tallies have identical starts, actual
step lists and every numerical elementary count used by Proposition 13.2. -/
theorem p132_reverse_tally_counts
    (path : M.LinePathWellFormed) (acyclic : M.ParentAcyclic)
    (T : M.toyReverse.proposition1217Tally) :
    let decoded := proposition132ReverseTally path acyclic T
    decoded.start = T.start ∧ decoded.steps = T.steps ∧
      decoded.fourCount = T.fourCount ∧
      decoded.toproposition1217Run.thirtyThreeACount = T.toproposition1217Run.thirtyThreeACount ∧
      decoded.thirtyThreeBCount = T.thirtyThreeBCount ∧ decoded.fortyFourCount = T.fortyFourCount := by
  classical
  intro decoded
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact count_same T.steps _ _ (fun sa =>
      (p132_reverse_elementary_shapes path acyclic sa.1 sa.2).2.2.1.symm)
  · exact count_same T.steps _ _ (fun sa =>
      (p132_reverse_elementary_shapes path acyclic sa.1 sa.2).2.2.2.2.1.symm)
  · exact count_same T.steps _ _ (fun sa =>
      (p132_reverse_elementary_shapes path acyclic sa.1 sa.2).2.2.2.2.2.1.symm)
  · exact count_same T.steps _ _ (fun sa =>
      (p132_reverse_elementary_shapes path acyclic sa.1 sa.2).2.2.2.2.2.2.1.symm)

end Boltzmann.Molecule.RawIncidence
