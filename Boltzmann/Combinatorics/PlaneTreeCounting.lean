module

public import Mathlib

/-!
# Counting rooted plane trees with bounded child count

Proposition 7.2 (page 63) bounds the number of molecules by a constant to the
power of the molecule size.  Part 2 of its proof rests on a counting fact the
source states without proof:

> "the number of trees (and forests) with `|M|` atoms and each atom having at
> most 4 bonds can be bounded by `10^{|M|}` ... for trees, we may fix a root and
> turn the tree into a rooted, at most ternary tree, and use the well-known
> counting upper bound for the number of binary and ternary trees"

This file proves that counting fact, in the form the argument uses it: rooted
plane trees with `n` nodes in which every node has at most `k` children number
at most `(k+1)^n`.  At `k = 3`, which is the "at most ternary" case the source
reduces to, that is `4^n`, comfortably inside the source's `10^n`.

## The argument

A rooted plane tree is determined by the preorder sequence of its child counts.
That is the whole content: the sequence has one entry per node, its entries are
bounded by `k` exactly when the tree's child counts are, and the tree can be
read back off it because a subtree's code occupies an unambiguous prefix.  The
count then follows by reading the sequence as a base-`k+1` numeral, which lands
injectively in `Fin ((k+1)^n)`.

Trees and forests are a mutual inductive rather than a tree type nested in
`List`, because the mutual recursor gives usable induction for the parsing
argument; the nested version's induction principle does not.

## What this is and is not

This is the combinatorial kernel only.  It says nothing about molecules, about
the parameter `rho` of Definition 7.1, or about Proposition 7.2 itself, whose
statement also involves the layer structure, the recollision count, and the
`|log eps|` bookkeeping.  Those are separate and are not addressed here.

The bound proved is on *plane* trees, where the children of a node are ordered.
The source counts unlabeled trees, of which there are no more, so the bound
transfers in the direction the source needs; that transfer is not formalized
here.
-/

@[expose] public section

namespace Boltzmann.Combinatorics


mutual
/-- A rooted plane tree. -/
inductive PlaneTree : Type
  | node : PlaneForest → PlaneTree
/-- An ordered list of rooted plane trees. -/
inductive PlaneForest : Type
  | nil : PlaneForest
  | cons : PlaneTree → PlaneForest → PlaneForest
end

mutual
/-- Number of nodes of a tree. -/
def PlaneTree.numNodes : PlaneTree → ℕ
  | .node f => 1 + f.numNodes
/-- Number of nodes of a forest. -/
def PlaneForest.numNodes : PlaneForest → ℕ
  | .nil => 0
  | .cons t f => t.numNodes + f.numNodes
end

mutual
/-- Number of trees in a forest. -/
def PlaneForest.length : PlaneForest → ℕ
  | .nil => 0
  | .cons _ f => 1 + f.length
end

mutual
/-- Preorder sequence of child counts of a tree. -/
def PlaneTree.code : PlaneTree → List ℕ
  | .node f => f.length :: f.code
/-- Concatenated codes of a forest. -/
def PlaneForest.code : PlaneForest → List ℕ
  | .nil => []
  | .cons t f => t.code ++ f.code
end

mutual
/-- Every node of the tree has at most `k` children. -/
def PlaneTree.Bounded (k : ℕ) : PlaneTree → Prop
  | .node f => f.length ≤ k ∧ f.Bounded k
/-- Every node in the forest has at most `k` children. -/
def PlaneForest.Bounded (k : ℕ) : PlaneForest → Prop
  | .nil => True
  | .cons t f => t.Bounded k ∧ f.Bounded k
end

/-! ## The code has one entry per node -/

mutual
theorem PlaneTree.length_code :
    ∀ t : PlaneTree, t.code.length = t.numNodes
  | .node f => by
      simp [PlaneTree.code, PlaneTree.numNodes, PlaneForest.length_code f]
      omega
theorem PlaneForest.length_code :
    ∀ f : PlaneForest, f.code.length = f.numNodes
  | .nil => by simp [PlaneForest.code, PlaneForest.numNodes]
  | .cons t f => by
      simp [PlaneForest.code, PlaneForest.numNodes,
        PlaneTree.length_code t, PlaneForest.length_code f]
end

/-! ## The code determines the tree -/

mutual
/-- A tree's code parses unambiguously off the front of a longer list. -/
theorem PlaneTree.code_append_inj :
    ∀ (t₁ : PlaneTree) (r₁ : List ℕ) (t₂ : PlaneTree) (r₂ : List ℕ),
      t₁.code ++ r₁ = t₂.code ++ r₂ → t₁ = t₂ ∧ r₁ = r₂
  | .node f₁, r₁, .node f₂, r₂ => by
      intro h
      simp only [PlaneTree.code, List.cons_append, List.cons.injEq] at h
      obtain ⟨hlen, hrest⟩ := h
      obtain ⟨hf, hr⟩ := PlaneForest.code_append_inj f₁ r₁ f₂ r₂ hlen hrest
      exact ⟨by rw [hf], hr⟩
/-- Same for forests, given that they have the same number of trees. -/
theorem PlaneForest.code_append_inj :
    ∀ (f₁ : PlaneForest) (r₁ : List ℕ) (f₂ : PlaneForest) (r₂ : List ℕ),
      f₁.length = f₂.length →
      f₁.code ++ r₁ = f₂.code ++ r₂ → f₁ = f₂ ∧ r₁ = r₂
  | .nil, r₁, .nil, r₂ => by
      intro _ h
      exact ⟨rfl, by simpa [PlaneForest.code] using h⟩
  | .nil, _, .cons _ _, _ => by
      intro hlen _
      simp only [PlaneForest.length] at hlen
      omega
  | .cons _ _, _, .nil, _ => by
      intro hlen _
      simp only [PlaneForest.length] at hlen
      omega
  | .cons t₁ g₁, r₁, .cons t₂ g₂, r₂ => by
      intro hlen h
      simp only [PlaneForest.code, List.append_assoc] at h
      obtain ⟨ht, hrest⟩ := PlaneTree.code_append_inj t₁ _ t₂ _ h
      subst ht
      have hlen' : g₁.length = g₂.length := by
        simpa [PlaneForest.length] using hlen
      obtain ⟨hg, hr⟩ := PlaneForest.code_append_inj g₁ r₁ g₂ r₂ hlen' hrest
      exact ⟨by rw [hg], hr⟩
end

theorem PlaneTree.code_injective : Function.Injective PlaneTree.code := by
  intro t₁ t₂ h
  exact (PlaneTree.code_append_inj t₁ [] t₂ [] (by simpa using h)).1

/-! ## Bounded trees have bounded codes -/

mutual
theorem PlaneTree.code_le_of_bounded {k : ℕ} :
    ∀ (t : PlaneTree), t.Bounded k → ∀ x ∈ t.code, x ≤ k
  | .node f => by
      intro hb x hx
      simp only [PlaneTree.code, List.mem_cons] at hx
      obtain ⟨hlen, hf⟩ := hb
      rcases hx with rfl | hx
      · exact hlen
      · exact PlaneForest.code_le_of_bounded f hf x hx
theorem PlaneForest.code_le_of_bounded {k : ℕ} :
    ∀ (f : PlaneForest), f.Bounded k → ∀ x ∈ f.code, x ≤ k
  | .nil => by
      intro _ x hx
      simp [PlaneForest.code] at hx
  | .cons t g => by
      intro hb x hx
      obtain ⟨ht, hg⟩ := hb
      simp only [PlaneForest.code, List.mem_append] at hx
      rcases hx with hx | hx
      · exact PlaneTree.code_le_of_bounded t ht x hx
      · exact PlaneForest.code_le_of_bounded g hg x hx
end

/-! ## Base-(k+1) evaluation of a code -/

/-- Read a list as a base-`k+1` numeral, most significant digit first. -/
def evalBase (k : ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun a x => a * (k + 1) + x) 0

/-- The fold stays below the corresponding power. -/
theorem foldl_lt (k : ℕ) :
    ∀ (l : List ℕ), (∀ x ∈ l, x ≤ k) → ∀ (a m : ℕ), a < (k + 1) ^ m →
      l.foldl (fun a x => a * (k + 1) + x) a < (k + 1) ^ (m + l.length) := by
  intro l
  induction l with
  | nil => intro _ a m ha; simpa using ha
  | cons x xs ih =>
      intro hb a m ha
      have hx : x ≤ k := hb x List.mem_cons_self
      have hstep : a * (k + 1) + x < (k + 1) ^ (m + 1) := by
        have h1 : a + 1 ≤ (k + 1) ^ m := ha
        calc a * (k + 1) + x
            ≤ a * (k + 1) + k := by omega
          _ < (a + 1) * (k + 1) := by ring_nf; omega
          _ ≤ (k + 1) ^ m * (k + 1) := by
              exact Nat.mul_le_mul_right _ h1
          _ = (k + 1) ^ (m + 1) := by ring
      have := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
        (a * (k + 1) + x) (m + 1) hstep
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using this

theorem evalBase_lt (k : ℕ) (l : List ℕ) (hb : ∀ x ∈ l, x ≤ k) :
    evalBase k l < (k + 1) ^ l.length := by
  have := foldl_lt k l hb 0 0 (by simp)
  simpa [evalBase] using this

/-! ## The evaluation is injective on equal-length bounded lists -/

theorem evalBase_concat (k : ℕ) (l : List ℕ) (x : ℕ) :
    evalBase k (l ++ [x]) = evalBase k l * (k + 1) + x := by
  simp [evalBase, List.foldl_append]

/-- A base-`k+1` digit and quotient are determined by the value. -/
theorem base_digit_unique {k A B x y : ℕ} (hx : x ≤ k) (hy : y ≤ k)
    (h : A * (k + 1) + x = B * (k + 1) + y) : A = B ∧ x = y := by
  have key : A = B := by
    rcases Nat.lt_trichotomy A B with hab | hab | hab
    · exfalso
      have h1 : (A + 1) * (k + 1) ≤ B * (k + 1) := Nat.mul_le_mul_right _ hab
      have h2 : (A + 1) * (k + 1) = A * (k + 1) + (k + 1) := by ring
      omega
    · exact hab
    · exfalso
      have h1 : (B + 1) * (k + 1) ≤ A * (k + 1) := Nat.mul_le_mul_right _ hab
      have h2 : (B + 1) * (k + 1) = B * (k + 1) + (k + 1) := by ring
      omega
  subst key
  exact ⟨rfl, by omega⟩

theorem evalBase_inj (k : ℕ) :
    ∀ (n : ℕ) (l₁ l₂ : List ℕ), l₁.length = n → l₂.length = n →
      (∀ x ∈ l₁, x ≤ k) → (∀ x ∈ l₂, x ≤ k) →
      evalBase k l₁ = evalBase k l₂ → l₁ = l₂ := by
  intro n
  induction n with
  | zero =>
      intro l₁ l₂ h1 h2 _ _ _
      rw [List.length_eq_zero_iff.mp h1, List.length_eq_zero_iff.mp h2]
  | succ m ih =>
      intro l₁ l₂ h1 h2 hb1 hb2 he
      rcases List.eq_nil_or_concat l₁ with rfl | ⟨a₁, x₁, rfl⟩
      · simp at h1
      rcases List.eq_nil_or_concat l₂ with rfl | ⟨a₂, x₂, rfl⟩
      · simp at h2
      simp only [List.concat_eq_append] at h1 h2 hb1 hb2 he ⊢
      rw [evalBase_concat, evalBase_concat] at he
      have hx1 : x₁ ≤ k := hb1 x₁ (by simp)
      have hx2 : x₂ ≤ k := hb2 x₂ (by simp)
      obtain ⟨hA, hx⟩ := base_digit_unique hx1 hx2 he
      have hla : a₁.length = m := by simpa using h1
      have hlb : a₂.length = m := by simpa using h2
      have ha : a₁ = a₂ :=
        ih a₁ a₂ hla hlb
          (fun y hy => hb1 y (by simp [hy]))
          (fun y hy => hb2 y (by simp [hy])) hA
      rw [ha, hx]

/-! ## The counting bound -/

/-- **The counting bound behind Proposition 7.2, Part 2.**

Any finite family of rooted plane trees with `n` nodes each, in which every node
has at most `k` children, has at most `(k+1)^n` members. -/
theorem card_le_pow {k n : ℕ} (S : Finset PlaneTree)
    (hS : ∀ t ∈ S, t.numNodes = n ∧ t.Bounded k) :
    S.card ≤ (k + 1) ^ n := by
  classical
  have hcard : S.card ≤ (Finset.range ((k + 1) ^ n)).card := by
    refine Finset.card_le_card_of_injOn (fun t => evalBase k t.code) ?_ ?_
    · intro t ht
      obtain ⟨hn, hb⟩ := hS t (Finset.mem_coe.mp ht)
      have hlt := evalBase_lt k t.code (PlaneTree.code_le_of_bounded t hb)
      rw [PlaneTree.length_code, hn] at hlt
      simpa using hlt
    · intro t₁ h₁ t₂ h₂ he
      obtain ⟨hn₁, hb₁⟩ := hS t₁ (Finset.mem_coe.mp h₁)
      obtain ⟨hn₂, hb₂⟩ := hS t₂ (Finset.mem_coe.mp h₂)
      refine PlaneTree.code_injective (evalBase_inj k n t₁.code t₂.code ?_ ?_ ?_ ?_ he)
      · rw [PlaneTree.length_code, hn₁]
      · rw [PlaneTree.length_code, hn₂]
      · exact PlaneTree.code_le_of_bounded t₁ hb₁
      · exact PlaneTree.code_le_of_bounded t₂ hb₂
  simpa using hcard


end Boltzmann.Combinatorics
