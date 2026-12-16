module

public import Boltzmann.HardSphere.AlexanderWordLineEnds

/-!
# Constructed complete paths of collision-word particle lines

Successive actual local visits construct a `LineTraversal`. Its complete
edge and atom membership are proved by literal slot witnesses, and both
lists are without repetitions. The empty-line case retains the particle's
own empty edge. No path certificate or physical realization is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Classical

namespace Boltzmann.HardSphere.AlexanderWordIncidence

open Boltzmann.Molecule

variable {N : ℕ} (word : List (AlexanderBackwardPair N))

private theorem exists_tailTraversal (i : Fin N) (k : Fin (visits word i).card) :
    ∃ walk : (incidence word).LineTraversal
        (edgeNaming word ⟨i, k.castSucc⟩) ⟨visitAt word i k⟩ (topGap word i),
      walk.edges.Nodup ∧ walk.atoms.Nodup ∧
        (∀ e, e ∈ walk.edges ↔ ∃ s : Fin ((visits word i).card + 1),
          k.val ≤ s.val ∧ edgeNaming word ⟨i, s⟩ = e) ∧
        (∀ a, a ∈ walk.atoms ↔ ∃ l : Fin (visits word i).card,
          k.val ≤ l.val ∧ (⟨visitAt word i l⟩ : (incidence word).Atom) = a) := by
  have edgeInj : Function.Injective (fun s : Fin ((visits word i).card + 1) =>
      edgeNaming word ⟨i, s⟩) := by
    intro s t equal
    exact Fin.ext (congrArg (fun e : Edge word => e.2.val) ((edgeNaming word).injective equal))
  have atomInj : Function.Injective (fun l : Fin (visits word i).card =>
      (⟨visitAt word i l⟩ : (incidence word).Atom)) := by
    intro l m equal
    exact visitAt_injective word i (congrArg Identity.val equal)
  generalize measure : (visits word i).card - k.val = remaining
  induction remaining using Nat.strong_induction_on generalizing k with
  | h remaining ih =>
      by_cases last : k.val + 1 = (visits word i).card
      · have terminal : k.succ = Fin.last (visits word i).card := Fin.ext last
        let walk : (incidence word).LineTraversal
            (edgeNaming word ⟨i, k.castSucc⟩) ⟨visitAt word i k⟩ (topGap word i) :=
          .finish (by simpa only [topGap, terminal] using serialAt_visit word i k)
        refine ⟨walk, ?_, by simp [walk], ?_, ?_⟩
        · have different : edgeNaming word ⟨i, k.castSucc⟩ ≠ topGap word i := by
            intro equal
            have same := congrArg Fin.val (edgeInj equal)
            have bound := k.isLt
            change k.val = (visits word i).card at same
            omega
          simp [walk, different]
        · intro e
          simp only [walk, RawIncidence.LineTraversal.edges, List.mem_cons,
            List.not_mem_nil, or_false]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨k.castSucc, le_refl _, rfl⟩
            · exact ⟨Fin.last _, Nat.le_of_lt k.isLt, rfl⟩
          · rintro ⟨s, after, rfl⟩
            by_cases equal : s.val = k.val
            · exact Or.inl (congrArg (fun slot => edgeNaming word (⟨i, slot⟩ : Edge word))
                (Fin.ext equal))
            · apply Or.inr
              apply congrArg (fun slot => edgeNaming word (⟨i, slot⟩ : Edge word))
              apply Fin.ext
              change s.val = (visits word i).card
              have bound := s.isLt
              omega
        · intro a
          simp only [walk, RawIncidence.LineTraversal.atoms, List.mem_singleton]
          constructor
          · rintro rfl
            exact ⟨k, le_refl _, rfl⟩
          · rintro ⟨l, after, rfl⟩
            have equal : l = k := Fin.ext (by have bound := l.isLt; omega)
            rw [equal]
      · have nextBound : k.val + 1 < (visits word i).card := by have bound := k.isLt; omega
        let next : Fin (visits word i).card := ⟨k.val + 1, nextBound⟩
        obtain ⟨rest, edgeNo, atomNo, edgeMem, atomMem⟩ :=
          ih ((visits word i).card - next.val) (by dsimp [next]; omega) next rfl
        let walk : (incidence word).LineTraversal
            (edgeNaming word ⟨i, k.castSucc⟩) ⟨visitAt word i k⟩ (topGap word i) :=
          .step (serialAt_visit word i k) (parentVia_adjacent_visits word i k next rfl) rest
        refine ⟨walk, ?_, ?_, ?_, ?_⟩
        · change (edgeNaming word ⟨i, k.castSucc⟩ :: rest.edges).Nodup
          apply List.nodup_cons.mpr
          refine ⟨?_, edgeNo⟩
          intro member
          obtain ⟨s, after, equal⟩ := (edgeMem _).mp member
          have same := congrArg Fin.val (edgeInj equal)
          change k.val + 1 ≤ s.val at after
          change s.val = k.val at same
          omega
        · change ((⟨visitAt word i k⟩ : (incidence word).Atom) :: rest.atoms).Nodup
          apply List.nodup_cons.mpr
          refine ⟨?_, atomNo⟩
          intro member
          obtain ⟨l, after, equal⟩ := (atomMem _).mp member
          have same := congrArg Fin.val (atomInj equal)
          change k.val + 1 ≤ l.val at after
          omega
        · intro e
          change e ∈ edgeNaming word ⟨i, k.castSucc⟩ :: rest.edges ↔ _
          rw [List.mem_cons, edgeMem]
          constructor
          · rintro (rfl | ⟨s, after, equal⟩)
            · exact ⟨k.castSucc, le_refl _, rfl⟩
            · exact ⟨s, (Nat.le_succ k.val).trans after, equal⟩
          · rintro ⟨s, after, equal⟩
            by_cases same : s.val = k.val
            · apply Or.inl
              exact equal.symm.trans (congrArg
                (fun slot => edgeNaming word (⟨i, slot⟩ : Edge word)) (Fin.ext same))
            · exact Or.inr ⟨s, by change k.val + 1 ≤ s.val; omega, equal⟩
        · intro a
          change a ∈ (⟨visitAt word i k⟩ : (incidence word).Atom) :: rest.atoms ↔ _
          rw [List.mem_cons, atomMem]
          constructor
          · rintro (rfl | ⟨l, after, equal⟩)
            · exact ⟨k, le_refl _, rfl⟩
            · exact ⟨l, (Nat.le_succ k.val).trans after, equal⟩
          · rintro ⟨l, after, equal⟩
            by_cases same : l.val = k.val
            · apply Or.inl
              exact equal.symm.trans (congrArg
                (fun slot => (⟨visitAt word i slot⟩ : (incidence word).Atom)) (Fin.ext same))
            · exact Or.inr ⟨l, by change k.val + 1 ≤ l.val; omega, equal⟩

/-- A nonempty actual visit carrier constructs a full source traversal
between its literal exterior gaps, with no repetitions and exact coverage. -/
theorem exists_lineTraversal (i : Fin N) (positive : 0 < (visits word i).card) :
    ∃ (startAtom : (incidence word).Atom)
        (walk : (incidence word).LineTraversal (bottomGap word i) startAtom (topGap word i)),
      walk.edges.Nodup ∧ walk.atoms.Nodup ∧
        walk.edges.toFinset = (incidence word).edgesOfLine ⟨i⟩ := by
  obtain ⟨walk, edgeNo, atomNo, edgeMem, _atomMem⟩ :=
    exists_tailTraversal word i ⟨0, positive⟩
  refine ⟨_, walk, edgeNo, atomNo, ?_⟩
  change walk.edges.toFinset = (incidence word).edgesOfLine ⟨i⟩
  apply Finset.ext
  intro e
  rw [List.mem_toFinset, edgeMem, RawIncidence.mem_edgesOfLine]
  constructor
  · rintro ⟨s, _after, rfl⟩
    exact lineOfEdge_named word ⟨i, s⟩
  · intro owner
    obtain ⟨⟨j, s⟩, rfl⟩ := (edgeNaming word).surjective e
    have equal : j = i := by simpa using congrArg Identity.val owner
    subst j
    exact ⟨s, Nat.zero_le _, rfl⟩

/-- Each complete owned line fiber is either its one empty edge or the
constructed oriented traversal through all of its actual visits. -/
theorem formsOrientedLinePath (i : Fin N) :
    (incidence word).FormsOrientedLinePath (lineEndWellFormed word) ⟨i⟩ := by
  unfold RawIncidence.FormsOrientedLinePath
  rw [bottomEndOf_eq, topEndOf_eq]
  by_cases empty : (visits word i).card = 0
  · refine Or.inl ⟨?_, ?_⟩
    · exact (edgeForm_named word ⟨i, 0⟩).trans
        ((edgeForm_empty_iff word ⟨i, 0⟩).mpr empty)
    · apply Finset.ext
      intro named
      obtain ⟨⟨j, k⟩, rfl⟩ := (edgeNaming word).surjective named
      rw [RawIncidence.mem_edgesOfLine, lineOfEdge_named, Finset.mem_singleton]
      constructor
      · intro owner
        have equal : j = i := congrArg Identity.val owner
        subst j
        have first : k.val = 0 := by have bound := k.isLt; omega
        exact congrArg (fun slot => edgeNaming word (⟨i, slot⟩ : Edge word)) (Fin.ext first)
      · intro equal
        exact congrArg (fun e : Edge word => (⟨e.1⟩ : LineId N))
          ((edgeNaming word).injective equal)
  · refine Or.inr ⟨?_, ?_, exists_lineTraversal word i (Nat.pos_of_ne_zero empty)⟩
    · intro impossible
      exact empty ((edgeForm_empty_iff word ⟨i, 0⟩).mp
        ((edgeForm_named word ⟨i, 0⟩).symm.trans impossible))
    · intro impossible
      exact empty ((edgeForm_empty_iff word ⟨i, Fin.last (visits word i).card⟩).mp
        ((edgeForm_named word ⟨i, Fin.last (visits word i).card⟩).symm.trans impossible))

/-- The unchanged complete source line-path certificate is derived solely
from the literal finite pair word. In particular it is NOT an input. -/
theorem linePathWellFormed : (incidence word).LinePathWellFormed where
  bondOrientation := bondOrientation word
  nonemptyEndArity := nonemptyEndsHaveOnePort word
  emptyEndArity := emptyEndsHaveNoPorts word
  lineEnds := lineEndWellFormed word
  formsPath := fun ⟨i⟩ => formsOrientedLinePath word i

end Boltzmann.HardSphere.AlexanderWordIncidence
