module

public import Boltzmann.HardSphere.AlexanderMatchingCandidate
public import Boltzmann.HardSphere.AlexanderOrdinaryIncomingNormalForm

/-!
# Finite genuine boundary updates on an actual label matching

Starting with an ordinary nonoverlap configuration, reflect a finite set
of actual selected contact pairs at their specified oriented normals.
Endpoint injectivity makes the selected updates label-disjoint. Finite
induction constructs ordinary intermediate states and a chain of the
existing collision-boundary gluing steps, while preserving the exact
phase formula at every selected and unselected label.

The contacts are explicit intermediate hypotheses at the given ordinary
state. A later matching-sector application must discharge them from its
actual roots. Neither a quotient equality nor a realization certificate
is supplied as a premise. No incoming sign is imposed: the same genuine
reflection and quotient step apply on either nongrazing side.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace Boltzmann.HardSphere

/-- The exact ambient label formula for a finite selected boundary mask.
Each included edge uses its own oriented normal and the original pair
phase; labels belonging to no included edge remain unchanged. -/
def MatchingBoundaryUpdateFormula {d N m : ℕ}
    (M : CollisionLabelMatching N m) (A : Finset (Fin m))
    (ω : Fin m → Boltzmann.Velocity d)
    (z w : Boltzmann.Configuration d N) : Prop :=
  (∀ e ∈ A, ∀ k, M.Contains e k →
    w k = configurationCollisionUpdate z (M.left e) (M.right e) (ω e) k) ∧
  (∀ k, (∀ e ∈ A, ¬ M.Contains e k) → w k = z k)

/-- The exact boundary-mask formula preserves every actual position.
This follows by the per-label reflection formula, not from equality in
the quotient or equality of collision carrier cardinalities. -/
theorem MatchingBoundaryUpdateFormula.position_eq {d N m : ℕ}
    {M : CollisionLabelMatching N m} {A : Finset (Fin m)}
    {ω : Fin m → Boltzmann.Velocity d}
    {z w : Boltzmann.Configuration d N}
    (formula : MatchingBoundaryUpdateFormula M A ω z w) (k : Fin N) :
    Boltzmann.position (w k) = Boltzmann.position (z k) := by
  classical
  by_cases selected : ∃ e ∈ A, M.Contains e k
  · obtain ⟨e, he, contains⟩ := selected
    rw [formula.1 e he k contains]
    exact position_configurationCollisionUpdate z (M.left e) (M.right e) k (ω e)
      (M.left_ne_right e)
  · have unused : ∀ e ∈ A, ¬ M.Contains e k := by
      intro e he contains
      exact selected ⟨e, he, contains⟩
    rw [formula.2 k unused]

/-- A finite mask of genuine contact reflections produces an actual
ordinary state connected to the original state by the existing EqvGen
relation, with the exact selected/unused phase formula. All specified
normal orientations and both nongrazing velocity sides are retained. -/
theorem exists_matchingBoundaryUpdates_eqvGen {d N m : ℕ} {ε : ℝ}
    (hε : 0 < ε) (M : CollisionLabelMatching N m) (A : Finset (Fin m))
    (ω : Fin m → Boltzmann.Velocity d)
    (z : AlexanderOrdinaryConfiguration d N ε)
    (contacts : ∀ e ∈ A,
      ContactAtNormal ε (Boltzmann.position (z.1.1 (M.left e)))
        (Boltzmann.position (z.1.1 (M.right e))) (ω e)) :
    ∃ w : AlexanderOrdinaryConfiguration d N ε,
      Relation.EqvGen (AlexanderCollisionBoundaryGluingStep ε hε) z w ∧
      MatchingBoundaryUpdateFormula M A ω z.1.1 w.1.1 := by
  classical
  revert contacts
  induction A using Finset.induction_on with
  | empty =>
    intro _contacts
    refine ⟨z, Relation.EqvGen.refl z, ?_⟩
    constructor
    · intro e he
      exact False.elim (Finset.notMem_empty e he)
    · intro k _unused
      rfl
  | @insert e A notMem ih =>
    intro contacts
    obtain ⟨w, related, formula⟩ :=
      ih (fun f hf => contacts f (Finset.mem_insert_of_mem hf))
    have edgeUnused (k : Fin N) (contains : M.Contains e k) :
        ∀ f ∈ A, ¬ M.Contains f k := by
      intro f hf other
      have equal : e = f := M.contains_unique contains other
      exact notMem (equal.symm ▸ hf)
    have leftEqual : w.1.1 (M.left e) = z.1.1 (M.left e) :=
      formula.2 (M.left e) (edgeUnused (M.left e) (Or.inl rfl))
    have rightEqual : w.1.1 (M.right e) = z.1.1 (M.right e) :=
      formula.2 (M.right e) (edgeUnused (M.right e) (Or.inr rfl))
    have contactW : ContactAtNormal ε
        (Boltzmann.position (w.1.1 (M.left e)))
        (Boltzmann.position (w.1.1 (M.right e))) (ω e) := by
      rw [leftEqual, rightEqual]
      exact contacts e (Finset.mem_insert_self e A)
    let updated := alexanderOrdinaryCollisionUpdate hε w
      (M.left e) (M.right e) (ω e) (M.left_ne_right e) contactW
    have step : AlexanderCollisionBoundaryGluingStep ε hε w updated :=
      ⟨M.left e, M.right e, ω e, M.left_ne_right e, contactW, rfl⟩
    refine ⟨updated, Relation.EqvGen.trans _ _ _ related
      (Relation.EqvGen.rel _ _ step), ?_⟩
    constructor
    · intro f hf k contains
      rcases Finset.mem_insert.mp hf with same | previous
      · subst f
        change configurationCollisionUpdate w.1.1 (M.left e) (M.right e) (ω e) k =
          configurationCollisionUpdate z.1.1 (M.left e) (M.right e) (ω e) k
        rcases contains with rfl | rfl
        · rw [configurationCollisionUpdate_apply_first w.1.1
              (M.left e) (M.right e) (ω e) (M.left_ne_right e),
            configurationCollisionUpdate_apply_first z.1.1
              (M.left e) (M.right e) (ω e) (M.left_ne_right e),
            leftEqual, rightEqual]
        · rw [configurationCollisionUpdate_apply_second w.1.1 (M.left e) (M.right e) (ω e),
            configurationCollisionUpdate_apply_second z.1.1 (M.left e) (M.right e) (ω e),
            leftEqual, rightEqual]
      · have outside : ¬ M.Contains e k := by
          intro selected
          have equal : f = e := M.contains_unique contains selected
          exact notMem (equal ▸ previous)
        have notLeft : k ≠ M.left e := fun equal => outside (Or.inl equal)
        have notRight : k ≠ M.right e := fun equal => outside (Or.inr equal)
        change configurationCollisionUpdate w.1.1 (M.left e) (M.right e) (ω e) k =
          configurationCollisionUpdate z.1.1 (M.left f) (M.right f) (ω f) k
        rw [configurationCollisionUpdate_apply_other _ _ _ _ _ notLeft notRight]
        exact formula.1 f previous k contains
    · intro k unused
      have outside : ¬ M.Contains e k := unused e (Finset.mem_insert_self e A)
      have notLeft : k ≠ M.left e := fun equal => outside (Or.inl equal)
      have notRight : k ≠ M.right e := fun equal => outside (Or.inr equal)
      change configurationCollisionUpdate w.1.1 (M.left e) (M.right e) (ω e) k = z.1.1 k
      rw [configurationCollisionUpdate_apply_other _ _ _ _ _ notLeft notRight]
      exact formula.2 k (fun f hf => unused f (Finset.mem_insert_of_mem hf))

/-- The actual finite boundary-mask output has exactly the same existing
quotient class as its source, together with its exact per-label phase
formula. Quotient equality is derived from the constructed genuine
reflection chain; it is not a hypothesis replacing that construction. -/
theorem exists_matchingBoundaryUpdates_quotient {d N m : ℕ} {ε : ℝ}
    (hε : 0 < ε) (M : CollisionLabelMatching N m) (A : Finset (Fin m))
    (ω : Fin m → Boltzmann.Velocity d)
    (z : AlexanderOrdinaryConfiguration d N ε)
    (contacts : ∀ e ∈ A,
      ContactAtNormal ε (Boltzmann.position (z.1.1 (M.left e)))
        (Boltzmann.position (z.1.1 (M.right e))) (ω e)) :
    ∃ w : AlexanderOrdinaryConfiguration d N ε,
      alexanderCollisionQuotientMk hε w = alexanderCollisionQuotientMk hε z ∧
      MatchingBoundaryUpdateFormula M A ω z.1.1 w.1.1 := by
  obtain ⟨w, related, formula⟩ := exists_matchingBoundaryUpdates_eqvGen hε M A ω z contacts
  exact ⟨w, ((alexanderCollisionQuotientMk_eq_iff z w).mpr related).symm, formula⟩

end Boltzmann.HardSphere
