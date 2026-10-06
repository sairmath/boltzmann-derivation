module

public import Boltzmann.Estimates.Prop1217ActualTallyPhysicalHistory

/-!
# Empty initial history and the generated history of the completed tally

Before any component is cut, both history fields are empty. This initial
bookkeeping retains every original physical field. Goodness proved with
no prior component can only use physical alternatives, so recording the
actual completed tally cannot destroy it. This permits the non-weak
algorithm to choose its tally before its faithful final history is known,
without reading fabricated prior components from arbitrary input history.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

/-- The original physical data before any component has been cut. -/
def q1217_starting_splittingData {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) : M.SplittingData d :=
  { D with precedesCut := fun _ _ => False, freeEndOrBondIn := fun _ _ => False }

/-- Empty initial bookkeeping changes none of the original physical
fields or the weak atoms, pairs and their total count. -/
theorem q1217_starting_physical_readers {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (V : Finset M.Atom) :
    let initial := q1217_starting_splittingData D
    initial.eps = D.eps ∧ initial.x = D.x ∧ initial.v = D.v ∧ initial.t = D.t ∧
      initial.initialLink = D.initialLink ∧ initial.layer = D.layer ∧
      M.definition1216WeaklyDegenerateAtoms initial V = M.definition1216WeaklyDegenerateAtoms D V ∧
      M.definition1216WeaklyDegeneratePairs initial V = M.definition1216WeaklyDegeneratePairs D V ∧
      M.definition1216WeakDegeneracyCount initial V = M.definition1216WeakDegeneracyCount D V :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem no_prior {M : RawIncidence} {d : ℕ} (D : M.SplittingData d)
    (A : Finset M.Atom) (n : M.Atom) : ¬ M.PriorAtom (q1217_starting_splittingData D) A n := by
  rintro ⟨_, order, _⟩
  exact order

private theorem no_prior_port {M : RawIncidence} {d : ℕ} (D : M.SplittingData d)
    (A : Finset M.Atom) (n : M.Atom) (p : M.Port) :
    ¬ M.PriorFreeEndOrBond (q1217_starting_splittingData D) A n p := by
  rintro ⟨_, order, _⟩
  exact order

/-- Goodness established with no previously cut component persists when
the actual completed tally's true order and cut-time ports are recorded. -/
theorem q1217_starting_good_actual_tally {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) (S A : Finset M.Atom)
    (good : M.IsGoodPiece S A (q1217_starting_splittingData D)) :
    M.IsGoodPiece S A (q1217_actual_tally_splittingData D T) := by
  rcases good with three | pairA | pairB | fortyFour | four
  · obtain ⟨n, single, degree, p, fixed, cases⟩ := three
    apply Or.inl
    refine ⟨n, single, degree, p, fixed, ?_⟩
    rcases cases with prior | velocity | priorPosition | position | link | priorLink
    · obtain ⟨a, earlier, _⟩ := prior
      exact False.elim (no_prior D A a earlier)
    · exact Or.inr (Or.inl velocity)
    · obtain ⟨q, _, a, r, earlier, _⟩ := priorPosition
      exact False.elim (no_prior_port D A a r earlier)
    · exact Or.inr (Or.inr (Or.inr (Or.inl position)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl link))))
    · obtain ⟨q, _, a, r, earlier, _⟩ := priorLink
      exact False.elim (no_prior_port D A a r earlier)
  · exact Or.inr (Or.inl pairA)
  · exact Or.inr (Or.inr (Or.inl pairB))
  · exact Or.inr (Or.inr (Or.inr (Or.inl fortyFour)))
  · obtain ⟨n, single, degree, cases⟩ := four
    apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    refine ⟨n, single, degree, ?_⟩
    rcases cases with velocity | priorPosition | position | link | priorLink
    · exact Or.inl velocity
    · obtain ⟨q, _, a, r, earlier, _⟩ := priorPosition
      exact False.elim (no_prior_port D A a r earlier)
    · exact Or.inr (Or.inr (Or.inl position))
    · exact Or.inr (Or.inr (Or.inr (Or.inl link)))
    · obtain ⟨q, _, a, r, earlier, _⟩ := priorLink
      exact False.elim (no_prior_port D A a r earlier)

/-- The good count of this same tally cannot fall when its actual history
replaces the empty initial history; no earlier witness is introduced. -/
theorem q1217_starting_goodCount_le_actual {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (T : M.proposition1217Tally) :
    T.goodCount (q1217_starting_splittingData D) ≤
      T.goodCount (q1217_actual_tally_splittingData D T) := by
  classical
  unfold proposition1217Tally.goodCount proposition1217Run.goodCount
  apply List.countP_mono_left
  intro sa _ good
  exact decide_eq_true (q1217_starting_good_actual_tally D T sa.1 sa.2 (of_decide_eq_true good))

/-- Reduction 1 for an actual 33A reads only original physical variables,
so it remains valid with the empty initial history. -/
theorem q1217_starting_goodA_of_original_good {M : RawIncidence} {d : ℕ}
    (D : M.SplittingData d) (S A : Finset M.Atom) (shape : M.PieceIsThirtyThreeA S A)
    (good : M.IsGoodPiece S A D) : M.IsGoodPiece S A (q1217_starting_splittingData D) := by
  have goodA : M.GoodThirtyThreeA S A D := by
    by_contra absent
    exact M.not_isNormalPiece_of_isGoodPiece good (Or.inr (Or.inr ⟨shape, absent⟩))
  exact Or.inr (Or.inl goodA)

end Boltzmann.HardSphere
