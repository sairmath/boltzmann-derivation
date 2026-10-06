module

public import Boltzmann.Molecule.Cutting.ToyPathForest
public import Boltzmann.Molecule.Cutting.ToyPathLayer

/-!
# Literal-label root descent of the alternating path

The all-root first layer descends into the empty initial-label set because
each original root is connected to a different original root. A rerooted
layer descends into the complete previous label set by the existing
membership alternative of Definition 5.14. No directed ancestry or
positive-layer premise is added to this undirected structural condition.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.ToyPathCore

noncomputable section

/-- With every actual line a root, each root reaches a different actual
root. The original rank carrier contains both ranks 0 and 1 for every `m`. -/
theorem reroot_allroot_descends_empty (m k : ℕ) :
    Definition514RootDescendsIntoLabels
      (reroot m k (Finset.Icc 1 (2 * m + 2))) ∅ := by
  refine ⟨Finset.empty_subset _, ?_⟩
  intro root _hroot
  have allroot (p : (raw m).Line) :
      p ∈ (reroot m k (Finset.Icc 1 (2 * m + 2))).data.layers.rootLines := by
    apply ((reroot m k (Finset.Icc 1 (2 * m + 2))).data.layers.mem_rootLines p).mpr
    apply (reroot_isRootLine_iff m k _ p).mpr
    rw [Finset.mem_Icc]
    have hp := p.val.isLt
    change p.val.val < 2 * m + 2 at hp
    omega
  left
  by_cases hzero : root.val.val = 0
  · let other : (raw m).Line := line m ⟨1, by omega⟩
    refine ⟨other, allroot other, ?_, lines_connected m root other⟩
    intro heq
    have hv := congrArg (fun p : (raw m).Line => p.val.val) heq
    change 1 = root.val.val at hv
    omega
  · refine ⟨line m 0, allroot _, ?_, lines_connected m root (line m 0)⟩
    intro heq
    have hv := congrArg (fun p : (raw m).Line => p.val.val) heq
    exact hzero hv.symm

/-- Every actual root already has one of the original previous labels.
Arbitrary prescribed `R` is allowed: only its intersection with the actual
label set can be a root, and that whole label set exists in this molecule. -/
theorem reroot_descends_all_labels (m k : ℕ) (R : Finset ℕ) :
    Definition514RootDescendsIntoLabels
      (reroot m k R) (Finset.Icc 1 (2 * m + 2)) := by
  apply definition514RootDescendsIntoLabels_mono (reroot m k R)
    (H := (reroot m k R).labels.rootLabelSet (reroot m k R).data.layers)
  · rw [reroot_rootLabelSet_inter]
    exact Finset.inter_subset_right
  · rw [reroot_labelSet]
  · exact definition514RootDescendsIntoLabels_rootLabelSet (reroot m k R)

end
end Boltzmann.Molecule.ToyPathCore
