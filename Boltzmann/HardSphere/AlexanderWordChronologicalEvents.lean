module

public import Boltzmann.HardSphere.AlexanderWordParentOrder
public import Boltzmann.HardSphere.AlexanderHistoryCollisionWord

/-!
# Chronological literal word positions are the actual incoming events

The equivalence is constructed by adjoining the latest actual collision to
the final position of the reversed word. It preserves strict physical time
order and the original ordered particle witnesses with their oriented normal.
No equality or physical map is inferred from matching cardinalities. Events
at zero are retained; a collision at the observation time is excluded.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Classical
open scoped NNReal

namespace Boltzmann.HardSphere

namespace AlexanderWordIncidence

variable {N : ℕ} (word : List (AlexanderBackwardPair N))

/-- Adjoining a latest event leaves each earlier chronological pair unchanged. -/
@[simp] theorem pairAt_cons_castSucc (p : AlexanderBackwardPair N) (k : Fin word.length) :
    pairAt (p :: word) k.castSucc = pairAt word k := by
  simp [pairAt, List.reverse_cons, List.getElem_append_left]

/-- The final chronological occurrence is the newly adjoined latest pair. -/
@[simp] theorem pairAt_cons_last (p : AlexanderBackwardPair N) :
    pairAt (p :: word) (Fin.last word.length) = p := by
  simp [pairAt, List.reverse_cons]

end AlexanderWordIncidence

/-- Literal chronological word positions are genuinely equivalent to ALL
actual collisions strictly before the incoming observation. The equivalence
is strictly increasing in physical time and retains each word pair with its
oriented physical normal. Its only premise is the actual exact word. -/
theorem ActualBackwardCollisionWord.exists_chronologicalEventEquiv
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {T : ℝ≥0}
    {word : List (AlexanderBackwardPair N)} (actual : ActualBackwardCollisionWord ε γ T word) :
    ∃ e : Fin word.length ≃ {t : ℝ≥0 // CollisionAt ε γ t ∧ t < T},
      StrictMono (fun k => (e k).1) ∧
        ∀ k, ∃ ω : Boltzmann.Velocity d,
          CollisionAtPair ε γ (e k).1 (AlexanderWordIncidence.pairAt word k).1.1
            (AlexanderWordIncidence.pairAt word k).1.2 ω := by
  induction actual with
  | nil none =>
      letI : IsEmpty {t : ℝ≥0 // CollisionAt ε γ t ∧ t < _} :=
        ⟨fun t => none t.1 t.2.2 t.2.1⟩
      letI : IsEmpty (Fin ([] : List (AlexanderBackwardPair N)).length) := ⟨Fin.elim0⟩
      exact ⟨Equiv.equivOfIsEmpty _ _, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  | @cons T a word p ω gap collision earlier ih =>
      obtain ⟨old, ordered, physical⟩ := ih
      let f : Fin (word.length + 1) → {t : ℝ≥0 // CollisionAt ε γ t ∧ t < T} :=
        Fin.lastCases ⟨a, ⟨_, _, _, collision⟩, gap.1⟩
          (fun k => ⟨(old k).1, (old k).2.1, (old k).2.2.trans gap.1⟩)
      have strict : StrictMono (fun k => (f k).1) := by
        intro x y
        revert x
        refine Fin.lastCases ?_ (fun j => ?_) y
        · intro x before
          have bound : x.val < word.length := before
          let k : Fin word.length := ⟨x.val, bound⟩
          have equal : x = k.castSucc := rfl
          rw [equal]
          simpa only [f, Fin.lastCases_castSucc, Fin.lastCases_last] using (old k).2.2
        · intro x before
          have bound : x.val < word.length := (show x.val < j.val from before).trans j.isLt
          let k : Fin word.length := ⟨x.val, bound⟩
          have equal : x = k.castSucc := rfl
          rw [equal]
          simpa only [f, Fin.lastCases_castSucc] using ordered (show k < j from before)
      have injective : Function.Injective f := by
        intro x y same
        exact strict.injective (congrArg Subtype.val same)
      have surjective : Function.Surjective f := by
        intro t
        by_cases equalTime : t.1 = a
        · refine ⟨Fin.last _, Subtype.ext ?_⟩
          simpa only [f, Fin.lastCases_last] using equalTime.symm
        · have before : t.1 < a := by
            apply lt_of_le_of_ne _ equalTime
            by_contra h
            exact Set.disjoint_left.mp gap.2 ⟨lt_of_not_ge h, t.2.2⟩ t.2.1
          let prior : {t : ℝ≥0 // CollisionAt ε γ t ∧ t < a} := ⟨t.1, t.2.1, before⟩
          refine ⟨(old.symm prior).castSucc, Subtype.ext ?_⟩
          simpa only [f, Fin.lastCases_castSucc] using
            congrArg Subtype.val (old.apply_symm_apply prior)
      refine ⟨Equiv.ofBijective f ⟨injective, surjective⟩, strict, ?_⟩
      intro k
      change ∃ normal : Boltzmann.Velocity d,
        CollisionAtPair ε γ (f k).1 (AlexanderWordIncidence.pairAt (p :: word) k).1.1
          (AlexanderWordIncidence.pairAt (p :: word) k).1.2 normal
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simpa only [f, Fin.lastCases_last, AlexanderWordIncidence.pairAt_cons_last] using
          (show ∃ normal : Boltzmann.Velocity d,
            CollisionAtPair ε γ a p.1.1 p.1.2 normal from ⟨ω, collision⟩)
      · simpa only [f, Fin.lastCases_castSucc, AlexanderWordIncidence.pairAt_cons_castSucc]
          using physical j

/-- Lift the actual chronological event equivalence to the constructed raw
atom carrier. Every source parent bond has strictly ordered physical event
times, and each atom retains its own ordered pair and oriented normal. -/
theorem ActualBackwardCollisionWord.exists_parentOrderedIncidenceEvents
    {d N : ℕ} {ε : ℝ} {γ : RawTrajectory d N} {T : ℝ≥0}
    {word : List (AlexanderBackwardPair N)} (actual : ActualBackwardCollisionWord ε γ T word) :
    ∃ e : (AlexanderWordIncidence.incidence word).Atom ≃
        {t : ℝ≥0 // CollisionAt ε γ t ∧ t < T},
      (∀ {parent child}, (AlexanderWordIncidence.incidence word).Parent parent child →
        (e child).1 < (e parent).1) ∧
      ∀ atom, ∃ ω : Boltzmann.Velocity d,
        CollisionAtPair ε γ (e atom).1 (AlexanderWordIncidence.pairAt word atom.val).1.1
          (AlexanderWordIncidence.pairAt word atom.val).1.2 ω := by
  obtain ⟨orderedEvents, ordered, physical⟩ := actual.exists_chronologicalEventEquiv
  let indexing : (AlexanderWordIncidence.incidence word).Atom ≃ Fin word.length :=
    Boltzmann.Molecule.Identity.equivFin
  refine ⟨indexing.trans orderedEvents, ?_, ?_⟩
  · intro parent child step
    exact ordered (AlexanderWordIncidence.parent_rank_lt word step)
  · intro atom
    exact physical atom.val

end Boltzmann.HardSphere
