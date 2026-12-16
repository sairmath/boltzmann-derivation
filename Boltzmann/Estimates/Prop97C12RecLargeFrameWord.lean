module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop97WordRealization

/-!
# The recollision-large frame word (cc, P12.11)

Locked arXiv:2408.07818v3, Definition 8.10 (an operation sequence: deletions
of O-atoms first, then cuttings and splittings) and the proof of
Proposition 12.11 (printed pp. 140-142), whose deletions are exactly the O-atoms
of the layer refining above `ℓ1` (Definition 12.8).

`c12RecLargeFrameWord` is the legal word on the original source with no
original splitting, the SAME upper-only deletion prefix to `N` on its single
branch and no cut yet: the frame into which the per-leaf programs (the marked
`Y` run, the profile phases and the complement) are installed by the existing
leaf-program assemblies. It has the same shape as the frame of the
recollision-small half branch. Its target and prefix are `N.data` and `trace`
by definition.

Nonclaims: no cut, program, classification, count or estimate is produced.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Classical Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

noncomputable section

/-- The recollision-large frame: no original split, the upper-only prefix to
`N` on the single branch, no cut. -/
def c12RecLargeFrameWord (source : InitialGainMolecule) (d : ℕ) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data) : Word source d where
  preSplit := OperationTree.leaf
  preSplit_noCut := trivial
  preSplit_certified := trivial
  target _ := N.data
  trace _ := trace
  tree _ := OperationTree.leaf
  tree_certified _ := trivial

/-- The frame has exactly one leaf. -/
theorem c12_recLarge_frame_card (source : InitialGainMolecule) (d : ℕ) (N : LabeledMolecule)
    (trace : ODeletionPrefix source.molecule.data N.data) :
    Fintype.card (Leaf (c12RecLargeFrameWord source d N trace)) = 1 := by
  have single : ∀ (M : RawIncidence) (V : Type) [Fintype (OperationTree.Branch
      (OperationTree.leaf : OperationTree M V))],
      Fintype.card (OperationTree.Branch (OperationTree.leaf : OperationTree M V)) = 1 := by
    intro M V _
    exact Fintype.card_eq_one_iff.mpr ⟨OperationTree.Branch.leaf, fun branch => by cases branch; rfl⟩
  rw [Proposition97Blueprint.card_leaf_eq_sum]
  change ∑ _first : OperationTree.Branch (OperationTree.leaf : OperationTree
      source.molecule.data.incidence (Definition73RealAssociatedVariables d
        source.molecule.data.incidence)),
    Fintype.card (OperationTree.Branch (OperationTree.leaf : OperationTree N.data.incidence
      (Definition73RealAssociatedVariables d N.data.incidence))) = 1
  rw [single, Finset.sum_const, Finset.card_univ, single, smul_eq_mul, mul_one]

end

end Boltzmann.HardSphere.Proposition97Qualified
