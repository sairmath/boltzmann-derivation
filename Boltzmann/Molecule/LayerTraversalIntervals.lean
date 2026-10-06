module

public import Boltzmann.Molecule.Layering
public import Boltzmann.Molecule.LinePath
public import Mathlib.Data.List.Chain
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Exact physical-layer intervals in actual particle-line traversals

Source: Definition 3.1(2), (5c), and the surrounding definitions on printed
pages 25--27 of the locked arXiv:2408.07818v3 paper. The actual traversal
follows parent bonds from child to parent. Physical atom-layer indices are
therefore nondecreasing, not strictly increasing. In particular all actual
atoms of any fixed physical layer form one contiguous block of that path.

Only the stated parent-layer monotonicity is used. No all-particle lifespan,
atom/edge enumeration choice, labels, quotient kernel, or representative
existence is assumed. The index statements retain actual traversal positions;
the block statement retains the original atom list and its literal filter.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

variable {M : RawIncidence} {incoming top : M.Edge} {atom : M.Atom}

/-- Every ordered pair of actual traversal atoms has nondecreasing physical
layer index, by transitivity of the actual child-to-parent chain. -/
theorem atoms_layerPairwise (layers : LayerData M)
    (monotone : layers.ParentLayersMonotone)
    (walk : M.LineTraversal incoming atom top) :
    walk.atoms.Pairwise (fun first second =>
      (layers.atomLayer first).1 ≤ (layers.atomLayer second).1) := by
  rw [← List.pairwise_map]
  apply List.isChain_iff_pairwise.mp
  exact List.isChain_map_of_isChain (fun current => (layers.atomLayer current).1)
    (fun _ _ step => monotone step) walk.atoms_isChain_child

/-- The exact finite positions of an actual traversal carry a nondecreasing
physical-layer map. Equal layers at different positions remain permitted. -/
theorem atoms_layerMonotone (layers : LayerData M)
    (monotone : layers.ParentLayersMonotone)
    (walk : M.LineTraversal incoming atom top) :
    Monotone (fun index : Fin walk.atoms.length =>
      (layers.atomLayer (walk.atoms.get index)).1) := by
  intro first second order
  rcases lt_or_eq_of_le order with strict | rfl
  · exact (atoms_layerPairwise layers monotone walk).rel_get_of_lt strict
  · exact le_rfl

/-- Every actual atom between two positions of the same physical layer has
that exact layer, not merely a compatible interval bound. -/
theorem atoms_layer_eq_of_between (layers : LayerData M)
    (monotone : layers.ParentLayersMonotone)
    (walk : M.LineTraversal incoming atom top)
    (first middle last : Fin walk.atoms.length)
    (lower : first ≤ middle) (upper : middle ≤ last)
    (sameLayer : layers.atomLayer (walk.atoms.get first) =
      layers.atomLayer (walk.atoms.get last)) :
    layers.atomLayer (walk.atoms.get middle) =
      layers.atomLayer (walk.atoms.get first) := by
  apply Subtype.ext
  apply Nat.le_antisymm
  · have bound := atoms_layerMonotone layers monotone walk upper
    simpa only [← sameLayer] using bound
  · exact atoms_layerMonotone layers monotone walk lower

/-- The exact traversal positions occupied by any physical layer form an
order-connected set; this also covers layers absent from the traversal. -/
theorem atoms_layerIndexFiber_ordConnected (layers : LayerData M)
    (monotone : layers.ParentLayersMonotone)
    (walk : M.LineTraversal incoming atom top)
    (layer : AtomLayer layers.bounds) :
    Set.OrdConnected {index : Fin walk.atoms.length |
      layers.atomLayer (walk.atoms.get index) = layer} := by
  refine ⟨?_⟩
  intro first firstLayer last lastLayer middle between
  exact (atoms_layer_eq_of_between layers monotone walk first middle last
    between.1 between.2 (firstLayer.trans lastLayer.symm)).trans firstLayer

private theorem filter_eq_block_of_pairwise {α : Type*} (rank : α → ℕ)
    (level : ℕ) (values : List α)
    (ordered : values.Pairwise (fun first second => rank first ≤ rank second)) :
    ∃ before after : List α,
      values = before ++ values.filter (fun value => decide (rank value = level)) ++ after ∧
      (∀ value ∈ before, rank value < level) ∧
      (∀ value ∈ after, level < rank value) := by
  induction values with
  | nil => exact ⟨[], [], by simp⟩
  | cons value rest ih =>
    have headBound := (List.pairwise_cons.mp ordered).1
    have tailOrdered := (List.pairwise_cons.mp ordered).2
    rcases lt_trichotomy (rank value) level with lower | same | upper
    · rcases ih tailOrdered with ⟨before, after, split, beforeBound, afterBound⟩
      refine ⟨value :: before, after, ?_, ?_, afterBound⟩
      · simpa [ne_of_lt lower] using congrArg (List.cons value) split
      · intro current member
        rcases List.mem_cons.mp member with rfl | member
        · exact lower
        · exact beforeBound current member
    · rcases ih tailOrdered with ⟨before, after, split, beforeBound, afterBound⟩
      have beforeEmpty : before = [] := by
        cases before with
        | nil => rfl
        | cons current tail =>
          have currentBefore : current ∈ current :: tail := List.mem_cons_self
          have currentRest : current ∈ rest := by
            rw [split]
            exact List.mem_append_left _ (List.mem_append_left _ currentBefore)
          have impossible := (headBound current currentRest).trans_lt
            (beforeBound current currentBefore)
          exact False.elim ((Nat.lt_irrefl level) (same ▸ impossible))
      subst before
      refine ⟨[], after, ?_, by simp, afterBound⟩
      simpa [same] using congrArg (List.cons value) split
    · have filterEmpty : rest.filter (fun current => decide (rank current = level)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro current member
        have currentUpper := upper.trans_le (headBound current member)
        simp [ne_of_gt currentUpper]
      refine ⟨[], value :: rest, ?_, by simp, ?_⟩
      · simp [ne_of_gt upper, filterEmpty]
      · intro current member
        rcases List.mem_cons.mp member with rfl | member
        · exact upper
        · exact upper.trans_le (headBound current member)

/-- Filtering the actual traversal by an exact physical layer removes only
an initial block of strictly lower-layer atoms and a final block of strictly
higher-layer atoms. No atom identities or original traversal order are lost. -/
theorem atoms_layerFilter_block (layers : LayerData M)
    (monotone : layers.ParentLayersMonotone)
    (walk : M.LineTraversal incoming atom top)
    (layer : AtomLayer layers.bounds) :
    ∃ before after : List M.Atom,
      walk.atoms = before ++
        walk.atoms.filter (fun current => decide (layers.atomLayer current = layer)) ++ after ∧
      (∀ current ∈ before, (layers.atomLayer current).1 < layer.1) ∧
      (∀ current ∈ after, layer.1 < (layers.atomLayer current).1) := by
  have exactLayer (current : M.Atom) :
      (layers.atomLayer current).1 = layer.1 ↔ layers.atomLayer current = layer :=
    ⟨Subtype.ext, congrArg Subtype.val⟩
  simpa only [exactLayer] using
    filter_eq_block_of_pairwise (fun current => (layers.atomLayer current).1) layer.1
      walk.atoms (atoms_layerPairwise layers monotone walk)

/-- The literal same-layer atom filter is an infix of the actual traversal,
including its original order and every same-layer atom. -/
theorem atoms_layerFilter_isInfix (layers : LayerData M)
    (monotone : layers.ParentLayersMonotone)
    (walk : M.LineTraversal incoming atom top)
    (layer : AtomLayer layers.bounds) :
    walk.atoms.filter (fun current => decide (layers.atomLayer current = layer)) <:+:
      walk.atoms := by
  rcases atoms_layerFilter_block layers monotone walk layer with
    ⟨before, after, split, _, _⟩
  exact ⟨before, after, split.symm⟩

end Boltzmann.Molecule.RawIncidence.LineTraversal
