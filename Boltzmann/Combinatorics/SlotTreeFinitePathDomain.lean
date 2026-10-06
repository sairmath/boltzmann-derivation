module

public import Boltzmann.Combinatorics.SlotTreePlaneEncoding
public import Mathlib.Data.Finset.Preimage

/-!
# Exact reconstruction of a fixed-slot tree from its finite path domain

Source application: Proposition 7.2, proof part 2. A finite domain containing
every prefix of each of its paths constructs the entire slot tree. The
construction is by strictly decreasing domain cardinality, and recovers
the original domain exactly. Its genuine vertex count is the original
domain cardinality; no depth cutoff or size estimate is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Combinatorics.SlotTree

open Classical
noncomputable section
variable {k : ℕ}

private theorem cons_injective (slot : Fin k) : Function.Injective (List.cons slot) :=
  fun _ _ same => (List.cons.inj same).2

/-- All root-to-vertex paths, keeping each original slot position. -/
def paths : SlotTree k → Finset (List (Fin k))
  | .empty => ∅
  | .node children => insert []
      (Finset.univ.biUnion (fun slot => (children slot).paths.image (List.cons slot)))

@[simp] theorem nil_mem_paths_node (children : Fin k → SlotTree k) :
    [] ∈ (node children).paths := Finset.mem_insert_self _ _

@[simp] theorem cons_mem_paths_node (children : Fin k → SlotTree k)
    (slot : Fin k) (tail : List (Fin k)) :
    slot :: tail ∈ (node children).paths ↔ tail ∈ (children slot).paths := by
  simp [paths]

/-- Each genuine vertex has exactly one path, including the root. -/
theorem card_paths (tree : SlotTree k) : tree.paths.card = tree.numNodes := by
  induction tree with
  | empty => rfl
  | node children ih =>
    have absent : [] ∉ Finset.univ.biUnion
        (fun slot => (children slot).paths.image (List.cons slot)) := by simp
    have separate : ∀ first ∈ (Finset.univ : Finset (Fin k)),
        ∀ second ∈ (Finset.univ : Finset (Fin k)), first ≠ second →
        Disjoint ((children first).paths.image (List.cons first))
          ((children second).paths.image (List.cons second)) := by
      intro first _ second _ different
      apply Finset.disjoint_left.mpr
      intro path firstMember secondMember
      obtain ⟨firstTail, _, rfl⟩ := Finset.mem_image.mp firstMember
      obtain ⟨secondTail, _, same⟩ := Finset.mem_image.mp secondMember
      exact different (List.cons.inj same).1.symm
    rw [paths, Finset.card_insert_of_notMem absent, Finset.card_biUnion separate]
    simp only [Finset.card_image_of_injective _ (cons_injective _), ih, numNodes]
    omega

/-- The domain contains every prefix of each displayed path. -/
def HasPrefixes (domain : Finset (List (Fin k))) : Prop :=
  ∀ before after, before ++ after ∈ domain → before ∈ domain

/-- The exact remaining paths below one specified root slot. -/
def derivative (domain : Finset (List (Fin k))) (slot : Fin k) : Finset (List (Fin k)) :=
  domain.preimage (List.cons slot) (cons_injective slot).injOn

@[simp] theorem mem_derivative (domain : Finset (List (Fin k)))
    (slot : Fin k) (path : List (Fin k)) :
    path ∈ derivative domain slot ↔ slot :: path ∈ domain := Finset.mem_preimage

/-- Removing the root and its first slot strictly decreases cardinality. -/
theorem derivative_card_lt (domain : Finset (List (Fin k)))
    (root : [] ∈ domain) (slot : Fin k) :
    (derivative domain slot).card < domain.card := by
  have bound : (derivative domain slot).card ≤ (domain.erase []).card := by
    apply Finset.card_le_card_of_injOn (List.cons slot)
    · intro path member
      exact Finset.mem_erase.mpr ⟨List.cons_ne_nil _ _, (mem_derivative domain slot path).mp member⟩
    · exact (cons_injective slot).injOn
  exact bound.trans_lt (Finset.card_erase_lt_of_mem root)

theorem HasPrefixes.derivative {domain : Finset (List (Fin k))}
    (closed : HasPrefixes domain) (slot : Fin k) : HasPrefixes (derivative domain slot) := by
  intro before after member
  apply (mem_derivative domain slot before).mpr
  apply closed (slot :: before) after
  exact (mem_derivative domain slot (before ++ after)).mp member

/-- Construct the complete tree, with no chosen depth or size bound. -/
def ofPaths (domain : Finset (List (Fin k))) : SlotTree k :=
  if _root : [] ∈ domain then .node (fun slot => ofPaths (derivative domain slot)) else .empty
termination_by domain.card
decreasing_by exact derivative_card_lt domain _root _

/-- Every original path and every absent slot is recovered exactly. -/
theorem paths_ofPaths (domain : Finset (List (Fin k))) (closed : HasPrefixes domain) :
    (ofPaths domain).paths = domain := by
  rw [ofPaths]
  split
  · rename_i root
    ext path
    cases path with
    | nil => simp only [nil_mem_paths_node, root]
    | cons slot tail =>
      rw [cons_mem_paths_node, paths_ofPaths (derivative domain slot) (closed.derivative slot)]
      exact mem_derivative domain slot tail
  · rename_i absent
    have empty : domain = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro path member
      exact absent (closed [] path (by simpa only [List.nil_append] using member))
    exact empty.symm
termination_by domain.card
decreasing_by apply derivative_card_lt; assumption

/-- The tree contains exactly the original number of vertices. -/
theorem numNodes_ofPaths (domain : Finset (List (Fin k))) (closed : HasPrefixes domain) :
    (ofPaths domain).numNodes = domain.card := by
  rw [← card_paths, paths_ofPaths domain closed]

end
end Boltzmann.Combinatorics.SlotTree
