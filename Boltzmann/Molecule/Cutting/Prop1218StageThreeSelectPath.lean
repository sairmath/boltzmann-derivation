module

public import Boltzmann.Molecule.Cutting.Prop1218StageTwoOvComponents
public import Mathlib.Data.Nat.Find

/-!
# Current-state paths for one shortest SELECT merge

Definition 13.10, printed page 160, joins two distinct current parts by a
globally shortest path of at most four ov-segments. The whole state S fixes
ov-adjacency, while L contains every displayed path vertex. Neither the
uncut ov-distance nor a separately chosen output state is used here.

The minimum is produced from an actual candidate. Every internal vertex
of its path is outside all old parts: an internal vertex in another part
would give a shorter prefix, and one in the first part would give a shorter
suffix. Hence at most three new atoms suffice when the path length is at
most four. These are the path ingredients for a single merge, not yet the
finite SELECT iteration or its cutting and segment-loss conclusions.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence

variable {M : RawIncidence}

/-- A current-state ov path in L between two distinct members of the
displayed family. No upper bound on its length or minimality is assumed by this type. -/
structure proposition1218StageThreeSelectBridge (M : RawIncidence)
    (S L : Finset M.Atom) (F : Finset (Finset M.Atom)) (q : ℕ) where
  left : Finset M.Atom
  right : Finset M.Atom
  left_mem : left ∈ F
  right_mem : right ∈ F
  distinct : left ≠ right
  node : Fin (q + 1) → M.Atom
  node_mem : ∀ i, node i ∈ L
  adjacent : ∀ i : Fin q,
    M.proposition1218OvAdjacentIn S (node i.castSucc) (node i.succ)
  first : node 0 ∈ left
  last : node (Fin.last q) ∈ right

/-- The displayed internal path vertices, with repetitions removed. -/
noncomputable def proposition1218StageThreeSelectInterior (M : RawIncidence)
    {S L : Finset M.Atom} {F : Finset (Finset M.Atom)} {q : ℕ}
    (p : M.proposition1218StageThreeSelectBridge S L F q) : Finset M.Atom := by
  classical
  exact Finset.univ.image fun i : Fin (q - 1) =>
    p.node ⟨i.val + 1, by have bound := i.isLt; omega⟩

/-- The two endpoint parts together with the actual internal path atoms. -/
noncomputable def proposition1218StageThreeSelectMergedPart (M : RawIncidence)
    {S L : Finset M.Atom} {F : Finset (Finset M.Atom)} {q : ℕ}
    (p : M.proposition1218StageThreeSelectBridge S L F q) : Finset M.Atom := by
  classical
  exact p.left ∪ p.right ∪ M.proposition1218StageThreeSelectInterior p

/-- Remove precisely the two chosen parts and insert their path merge. -/
noncomputable def proposition1218StageThreeSelectMergedFamily (M : RawIncidence)
    {S L : Finset M.Atom} {F : Finset (Finset M.Atom)} {q : ℕ}
    (p : M.proposition1218StageThreeSelectBridge S L F q) :
    Finset (Finset M.Atom) := by
  classical
  exact insert (M.proposition1218StageThreeSelectMergedPart p)
    ((F.erase p.left).erase p.right)

/-- An available path of length at most four produces a globally shortest
bridge, comparing with every length and every pair of old parts. -/
theorem p1218_selectBridge_minimum (S L : Finset M.Atom)
    (F : Finset (Finset M.Atom))
    (near : ∃ q, q ≤ 4 ∧ Nonempty (M.proposition1218StageThreeSelectBridge S L F q)) :
    ∃ q, q ≤ 4 ∧ ∃ _ : M.proposition1218StageThreeSelectBridge S L F q,
      ∀ r, Nonempty (M.proposition1218StageThreeSelectBridge S L F r) → q ≤ r := by
  classical
  obtain ⟨bound, small, found⟩ := near
  have existsBridge : ∃ r, Nonempty (M.proposition1218StageThreeSelectBridge S L F r) :=
    ⟨bound, found⟩
  obtain ⟨p⟩ := Nat.find_spec existsBridge
  exact ⟨Nat.find existsBridge, (Nat.find_min' existsBridge found).trans small,
    p, fun r bridge => Nat.find_min' existsBridge bridge⟩

/-- Disjoint endpoint parts force any bridge to have positive length. -/
theorem p1218_selectBridge_positive
    {S L : Finset M.Atom} {F : Finset (Finset M.Atom)} {q : ℕ}
    (p : M.proposition1218StageThreeSelectBridge S L F q)
    (disjoint : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) : 0 < q := by
  classical
  by_contra notPositive
  have zero : q = 0 := by omega
  have sameIndex : (0 : Fin (q + 1)) = Fin.last q := by
    apply Fin.ext
    simpa using zero.symm
  have firstAtLast : p.node (Fin.last q) ∈ p.left := sameIndex ▸ p.first
  exact Finset.disjoint_left.mp
    (disjoint p.left p.left_mem p.right p.right_mem p.distinct) firstAtLast p.last

/-- Every internal path atom belongs to the fixed allowed carrier. -/
theorem p1218_selectBridge_interior_subset
    {S L : Finset M.Atom} {F : Finset (Finset M.Atom)} {q : ℕ}
    (p : M.proposition1218StageThreeSelectBridge S L F q) :
    M.proposition1218StageThreeSelectInterior p ⊆ L := by
  classical
  intro a member
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp member
  exact p.node_mem _

/-- There are at most q minus one distinct internal atoms in a q-step path. -/
theorem p1218_selectBridge_interior_card_le
    {S L : Finset M.Atom} {F : Finset (Finset M.Atom)} {q : ℕ}
    (p : M.proposition1218StageThreeSelectBridge S L F q) :
    (M.proposition1218StageThreeSelectInterior p).card ≤ q - 1 := by
  classical
  unfold proposition1218StageThreeSelectInterior
  exact Finset.card_image_le.trans (by simp)

/-- A globally shortest bridge has no internal vertex in any old part.
Minimality ranges over all endpoint pairs, so an internal third part is
excluded by a shorter prefix as well as by a shorter suffix. -/
theorem p1218_selectBridge_interior_disjoint
    {S L : Finset M.Atom} {F : Finset (Finset M.Atom)} {q : ℕ}
    (p : M.proposition1218StageThreeSelectBridge S L F q)
    (minimum : ∀ r, Nonempty (M.proposition1218StageThreeSelectBridge S L F r) → q ≤ r) :
    Disjoint (M.proposition1218StageThreeSelectInterior p) (F.biUnion id) := by
  classical
  apply Finset.disjoint_left.mpr
  intro a interior old
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp interior
  obtain ⟨C, member, atC⟩ := Finset.mem_biUnion.mp old
  let k := i.val + 1
  have kPositive : 0 < k := by omega
  have kBelow : k < q := by
    have bound := i.isLt
    dsimp [k]
    omega
  have internal : p.node ⟨k, by omega⟩ ∈ C := atC
  by_cases same : C = p.left
  · let index : Fin (q - k + 1) → Fin (q + 1) := fun j =>
      ⟨k + j.val, by have bound := j.isLt; omega⟩
    have start : index 0 = ⟨k, by omega⟩ := by
      apply Fin.ext
      simp [index]
    have finish : index (Fin.last (q - k)) = Fin.last q := by
      apply Fin.ext
      dsimp [index]
      omega
    let shorter : M.proposition1218StageThreeSelectBridge S L F (q - k) :=
      { left := p.left
        right := p.right
        left_mem := p.left_mem
        right_mem := p.right_mem
        distinct := p.distinct
        node := fun j => p.node (index j)
        node_mem := fun j => p.node_mem (index j)
        adjacent := by
          intro j
          have bound : k + j.val < q := by have hj := j.isLt; omega
          have leftIndex : index j.castSucc =
              (⟨k + j.val, bound⟩ : Fin q).castSucc := by
            apply Fin.ext
            rfl
          have rightIndex : index j.succ =
              (⟨k + j.val, bound⟩ : Fin q).succ := by
            apply Fin.ext
            simp [index, Nat.add_assoc]
          change M.proposition1218OvAdjacentIn S
            (p.node (index j.castSucc)) (p.node (index j.succ))
          rw [leftIndex, rightIndex]
          exact p.adjacent _
        first := by
          rw [start]
          exact same ▸ internal
        last := by
          rw [finish]
          exact p.last }
    have impossible := minimum (q - k) ⟨shorter⟩
    omega
  · let index : Fin (k + 1) → Fin (q + 1) := fun j =>
      ⟨j.val, by have bound := j.isLt; omega⟩
    have start : index 0 = 0 := by
      apply Fin.ext
      rfl
    have finish : index (Fin.last k) = ⟨k, by omega⟩ := by
      apply Fin.ext
      rfl
    let shorter : M.proposition1218StageThreeSelectBridge S L F k :=
      { left := p.left
        right := C
        left_mem := p.left_mem
        right_mem := member
        distinct := Ne.symm same
        node := fun j => p.node (index j)
        node_mem := fun j => p.node_mem (index j)
        adjacent := by
          intro j
          have bound : j.val < q := by have hj := j.isLt; omega
          have leftIndex : index j.castSucc =
              (⟨j.val, bound⟩ : Fin q).castSucc := by
            apply Fin.ext
            rfl
          have rightIndex : index j.succ =
              (⟨j.val, bound⟩ : Fin q).succ := by
            apply Fin.ext
            rfl
          change M.proposition1218OvAdjacentIn S
            (p.node (index j.castSucc)) (p.node (index j.succ))
          rw [leftIndex, rightIndex]
          exact p.adjacent _
        first := by
          rw [start]
          exact p.first
        last := by
          rw [finish]
          exact internal }
    have impossible := minimum k ⟨shorter⟩
    omega

end Boltzmann.Molecule.RawIncidence
