module

public import Boltzmann.Molecule.LayerTraversalRestriction
public import Boltzmann.Molecule.LineTraversalSplice

/-!
# The original bridge between consecutive nonempty physical-layer blocks

An actual oriented traversal can be split at two nonempty consecutive
atom blocks. Its constructors supply the shared original edge and the
actual parent incidence at that boundary. For nondecreasing physical
layers, the absence of any strictly intermediate atom makes two complete
layer filters consecutive. Both subwalks retain their full literal atom
filters and aligned source edge slices.

Source: Definition 3.1(2),(5c), printed pages 25--27; Definition 3.18,
pages 31--32; and the merge around (5.87)--(5.88), pages 57--58. No cut
edge equivalence, desired boundary identity, target traversal or molecule
isomorphism is assumed. This is a statement about the original traversal.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.RawIncidence.LineTraversal

variable {M : RawIncidence} {incoming top : M.Edge} {atom : M.Atom}

/-- Splitting two actual nonempty atom blocks exposes their genuine shared
parent edge. Both complete source edge slices remain literal. -/
theorem exists_split_at_nonempty_atom_blocks
    (walk : M.LineTraversal incoming atom top)
    (lowerAtoms upperAtoms : List M.Atom)
    (split : walk.atoms = lowerAtoms ++ upperAtoms)
    (lowerNonempty : lowerAtoms ≠ []) (upperNonempty : upperAtoms ≠ []) :
    ∃ (bridge : M.Edge) (upperStart : M.Atom)
        (lowerWalk : M.LineTraversal incoming atom bridge)
        (upperWalk : M.LineTraversal bridge upperStart top),
      lowerWalk.atoms = lowerAtoms ∧ upperWalk.atoms = upperAtoms ∧
      lowerWalk.edges = walk.edges.take (lowerAtoms.length + 1) ∧
      upperWalk.edges = walk.edges.drop lowerAtoms.length ∧
      M.ParentVia bridge upperStart (terminalAtom lowerWalk) := by
  induction lowerAtoms generalizing incoming atom with
  | nil => exact False.elim (lowerNonempty rfl)
  | cons first lowerAtoms ih =>
      cases walk with
      | finish serial =>
          have lengths := congrArg List.length split
          have positive := List.length_pos_iff.mpr upperNonempty
          simp only [atoms, List.length_append, List.length_cons, List.length_nil] at lengths
          omega
      | @step incoming bond top child parent serial parentVia rest =>
          have firstEq : atom = first := (List.cons.inj split).1
          have remaining : rest.atoms = lowerAtoms ++ upperAtoms := (List.cons.inj split).2
          subst first
          by_cases lowerEmpty : lowerAtoms = []
          · subst lowerAtoms
            refine ⟨bond, parent, .finish serial, rest, rfl, ?_, ?_, rfl, parentVia⟩
            · simpa only [List.nil_append] using remaining
            · cases rest <;> rfl
          · obtain ⟨bridge, upperStart, lowerWalk, upperWalk,
                lowerEq, upperEq, lowerEdges, upperEdges, sharedParent⟩ :=
              ih rest remaining lowerEmpty
            refine ⟨bridge, upperStart, .step serial parentVia lowerWalk, upperWalk,
              ?_, upperEq, ?_, ?_, sharedParent⟩
            · exact congrArg (List.cons atom) lowerEq
            · simpa only [edges, List.length_cons, List.take_succ_cons] using
                congrArg (List.cons incoming) lowerEdges
            · simpa only [edges, List.length_cons, List.drop_succ_cons] using upperEdges

private theorem layerFilters_consecutive (layers : LayerData M)
    (monotone : layers.ParentLayersMonotone)
    (walk : M.LineTraversal incoming atom top)
    (lower upper : AtomLayer layers.bounds) (ordered : lower.1 < upper.1)
    (gapEmpty : ∀ current ∈ walk.atoms,
      ¬ (lower.1 < (layers.atomLayer current).1 ∧
        (layers.atomLayer current).1 < upper.1)) :
    ∃ before after : List M.Atom,
      walk.atoms = before ++
        walk.atoms.filter (fun current => decide (layers.atomLayer current = lower)) ++
        walk.atoms.filter (fun current => decide (layers.atomLayer current = upper)) ++ after ∧
      (∀ current ∈ before, (layers.atomLayer current).1 < lower.1) ∧
      (∀ current ∈ after, upper.1 < (layers.atomLayer current).1) := by
  let lowerBlock := walk.atoms.filter (fun current => decide (layers.atomLayer current = lower))
  let upperBlock := walk.atoms.filter (fun current => decide (layers.atomLayer current = upper))
  obtain ⟨beforeLower, afterLower, splitLower, beforeLowerBound, afterLowerBound⟩ :=
    walk.atoms_layerFilter_block layers monotone lower
  obtain ⟨beforeUpper, afterUpper, splitUpper, beforeUpperBound, afterUpperBound⟩ :=
    walk.atoms_layerFilter_block layers monotone upper
  change walk.atoms = beforeLower ++ lowerBlock ++ afterLower at splitLower
  change walk.atoms = beforeUpper ++ upperBlock ++ afterUpper at splitUpper
  let belowUpper := fun current => decide ((layers.atomLayer current).1 < upper.1)
  have beforeLowerKeep : beforeLower.filter belowUpper = beforeLower := by
    apply List.filter_eq_self.mpr
    intro current member
    exact decide_eq_true ((beforeLowerBound current member).trans ordered)
  have lowerKeep : lowerBlock.filter belowUpper = lowerBlock := by
    apply List.filter_eq_self.mpr
    intro current member
    have equal : layers.atomLayer current = lower :=
      of_decide_eq_true (List.mem_filter.mp member).2
    exact decide_eq_true (equal ▸ ordered)
  have afterLowerDelete : afterLower.filter belowUpper = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro current member below
    have inWalk : current ∈ walk.atoms := by
      rw [splitLower]
      exact List.mem_append_right _ member
    exact gapEmpty current inWalk
      ⟨afterLowerBound current member, of_decide_eq_true below⟩
  have beforeUpperKeep : beforeUpper.filter belowUpper = beforeUpper := by
    apply List.filter_eq_self.mpr
    intro current member
    exact decide_eq_true (beforeUpperBound current member)
  have upperDelete : upperBlock.filter belowUpper = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro current member below
    have equal : layers.atomLayer current = upper :=
      of_decide_eq_true (List.mem_filter.mp member).2
    have strict : (layers.atomLayer current).1 < upper.1 := of_decide_eq_true below
    exact (lt_irrefl upper.1) (equal ▸ strict)
  have afterUpperDelete : afterUpper.filter belowUpper = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro current member below
    exact lt_asymm (afterUpperBound current member) (of_decide_eq_true below)
  have filterLower : walk.atoms.filter belowUpper = beforeLower ++ lowerBlock := by
    rw [splitLower, List.filter_append, List.filter_append,
      beforeLowerKeep, lowerKeep, afterLowerDelete, List.append_nil]
  have filterUpper : walk.atoms.filter belowUpper = beforeUpper := by
    rw [splitUpper, List.filter_append, List.filter_append,
      beforeUpperKeep, upperDelete, afterUpperDelete, List.append_nil, List.append_nil]
  have beforeUpperEq : beforeUpper = beforeLower ++ lowerBlock :=
    filterUpper.symm.trans filterLower
  refine ⟨beforeLower, afterUpper, ?_, beforeLowerBound, afterUpperBound⟩
  rw [beforeUpperEq] at splitUpper
  exact splitUpper

/-- Consecutive nonempty physical-layer filters share an actual original
parent bond. Both genuine subwalks retain their complete atom filters and
aligned edge slices; no boundary-edge equality is an input. -/
theorem exists_layerGapSubtraversals (layers : LayerData M)
    (monotone : layers.ParentLayersMonotone)
    (whole : M.LineTraversal incoming atom top)
    (lower upper : AtomLayer layers.bounds) (ordered : lower.1 < upper.1)
    (lowerNonempty : whole.atoms.filter
      (fun current => decide (layers.atomLayer current = lower)) ≠ [])
    (upperNonempty : whole.atoms.filter
      (fun current => decide (layers.atomLayer current = upper)) ≠ [])
    (gapEmpty : ∀ current ∈ whole.atoms,
      ¬ (lower.1 < (layers.atomLayer current).1 ∧
        (layers.atomLayer current).1 < upper.1)) :
    ∃ (before after : List M.Atom)
        (lowerEdge bridge upperEdge : M.Edge) (lowerStart upperStart : M.Atom)
        (lowerWalk : M.LineTraversal lowerEdge lowerStart bridge)
        (upperWalk : M.LineTraversal bridge upperStart upperEdge),
      whole.atoms = before ++ lowerWalk.atoms ++ upperWalk.atoms ++ after ∧
      lowerWalk.atoms = whole.atoms.filter
        (fun current => decide (layers.atomLayer current = lower)) ∧
      upperWalk.atoms = whole.atoms.filter
        (fun current => decide (layers.atomLayer current = upper)) ∧
      lowerWalk.edges = (whole.edges.drop before.length).take (lowerWalk.atoms.length + 1) ∧
      upperWalk.edges = (whole.edges.drop (before.length + lowerWalk.atoms.length)).take
        (upperWalk.atoms.length + 1) ∧
      M.ParentVia bridge upperStart (terminalAtom lowerWalk) ∧
      (∀ current ∈ before, (layers.atomLayer current).1 < lower.1) ∧
      (∀ current ∈ after, upper.1 < (layers.atomLayer current).1) := by
  let lowerBlock := whole.atoms.filter (fun current => decide (layers.atomLayer current = lower))
  let upperBlock := whole.atoms.filter (fun current => decide (layers.atomLayer current = upper))
  obtain ⟨before, after, split, beforeBound, afterBound⟩ :=
    layerFilters_consecutive layers monotone whole lower upper ordered gapEmpty
  have combinedNonempty : lowerBlock ++ upperBlock ≠ [] := by
    intro empty
    exact lowerNonempty (List.append_eq_nil_iff.mp empty).1
  obtain ⟨lowerEdge, upperEdge, lowerStart, combined, combinedAtoms, combinedEdges⟩ :=
    whole.exists_restriction_of_atoms_eq_append before (lowerBlock ++ upperBlock) after
      (by simpa only [List.append_assoc] using split) combinedNonempty
  obtain ⟨bridge, upperStart, lowerWalk, upperWalk,
      lowerAtoms, upperAtoms, lowerEdges, upperEdges, parentVia⟩ :=
    combined.exists_split_at_nonempty_atom_blocks lowerBlock upperBlock
      combinedAtoms lowerNonempty upperNonempty
  refine ⟨before, after, lowerEdge, bridge, upperEdge, lowerStart, upperStart,
    lowerWalk, upperWalk, ?_, lowerAtoms, upperAtoms, ?_, ?_, parentVia,
    beforeBound, afterBound⟩
  · simpa only [lowerAtoms, upperAtoms] using split
  · rw [lowerEdges, combinedEdges, List.take_take, lowerAtoms]
    have bound : lowerBlock.length + 1 ≤ (lowerBlock ++ upperBlock).length + 1 := by
      simp only [List.length_append]
      omega
    rw [Nat.min_eq_left bound]
  · rw [upperEdges, combinedEdges, List.drop_take, List.drop_drop, lowerAtoms, upperAtoms]
    congr 1
    simp only [List.length_append]
    omega

end Boltzmann.Molecule.RawIncidence.LineTraversal
