module

public import Boltzmann.Molecule.Cutting.Section15NativeCellGain
public import Boltzmann.Molecule.Cutting.Section15ExportDownDecoding

/-!
# Section 15 DOWN exports: Proposition 15.1's conclusion with the full (9.23) gaps

Locked arXiv:2408.07818v3: Proposition 15.1 and (15.1) (printed p. 177);
Proposition 15.10(2) (printed p. 185: "all {33B} molecules are good"); the
lower gaps (9.23) of Proposition 9.3(2) (printed pp. 78–82).

`Section15NativeCellGain` names the common conclusion of the actual Section 15
cell-wise cutting: one native inventory, one native cutting tree with these
outputs as leaves, no empty end, the native Definition 9.4 classification and
the gain (15.1). Its `{33B}` goodness is the one-pair Definition 9.4(3c).

* `Section15NativeCellGainStrong`: the same conclusion for the SAME tree, with
  the full (9.23) `SeparatedAt` of every `{33B}` leaf at every point of the
  support (`Section15ExportStrongB`); `Section15NativeCellGainStrong.forget`
  drops it.
* `section15ExportStrongB_of_shapes`: a well-formed leaf that is not a `{33B}`
  molecule, or that has no molecule component, is strong.
* `section15NativeCellGainStrong_of_noB`: a conclusion whose tree has no `{33B}`
  leaf is strong.

Nonclaims: no tree, inventory or gain is constructed here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule

noncomputable section
open Classical RawIncidence

/-- **Proposition 15.1's common conclusion with the full (9.23) gaps**: the
conclusion of `Section15NativeCellGain`, and every `{33B}` leaf of the same
tree has its two atoms separated at every point of the support. -/
def Section15NativeCellGainStrong (source : MoleculeData) (d : ℕ) (epsilon : ℝ)
    (support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)) : Prop :=
  ∃ (inventory : Section15QualifiedNativeInventory source d)
    (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩),
    inventory.outputs.map Sigma.fst = tree.leaves ∧
    (∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅) ∧
    (∀ entry : Section15QualifiedNativeComponentPosition inventory,
      Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
          (inventory.outputs.get entry.1) ∨
      Section15NativeOutput.Normal epsilon support (inventory.outputs.take entry.1.val)
          (inventory.outputs.get entry.1) ∨
      Section15NativeOutput.Bad (inventory.outputs.get entry.1)) ∧
    initialLinkUpsilon d / 2 ≤
      initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) -
        (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ) ∧
    ∀ leaf ∈ tree.leaves, source.incidence.Section15ExportStrongB d epsilon support leaf

/-- Forgetting the separation gives Proposition 15.1's common conclusion. -/
theorem Section15NativeCellGainStrong.forget {source : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    (strong : Section15NativeCellGainStrong source d epsilon support) :
    Section15NativeCellGain source d epsilon support := by
  obtain ⟨inventory, tree, leaves, noEmpty, classified, gain, _⟩ := strong
  exact ⟨inventory, tree, leaves, noEmpty, classified, gain⟩

/-- **A leaf that is not a `{33B}` molecule, or has no molecule component, is
strong**; the second case uses the two bottom ports of a well-formed leaf. -/
theorem section15ExportStrongB_of_shapes {M : RawIncidence} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d M)}
    {leaf : ToyCutReadOutput M d} (wf : leaf.1.WellFormed)
    (shape : ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ ∨
      IsEmpty leaf.1.incidence.MoleculeComponent) :
    M.Section15ExportStrongB d epsilon support leaf := by
  rcases shape with notB | empty
  · exact section15ExportStrongB_of_not notB
  · rintro ⟨⟨m, -⟩, -⟩
    exact (empty.false (leaf.1.incidence.moleculeComponentOfAtom
      wf.atomsHaveTwoBottomPorts m)).elim

/-- **A conclusion whose tree has no `{33B}` leaf is strong.** -/
theorem section15NativeCellGainStrong_of_noB {source : MoleculeData} {d : ℕ} {epsilon : ℝ}
    {support : Set (Definition73AllEdgeRealAssociatedVariables d source.incidence)}
    (inventory : Section15QualifiedNativeInventory source d)
    (tree : Section15NativeCutTree source.incidence d ⟨source, id⟩)
    (leaves : inventory.outputs.map Sigma.fst = tree.leaves)
    (noEmpty : ∀ output ∈ inventory.outputs, output.1.1.incidence.emptyEndEdges = ∅)
    (classified : ∀ entry : Section15QualifiedNativeComponentPosition inventory,
      Section15NativeOutput.Good epsilon support (inventory.outputs.take entry.1.val)
          (inventory.outputs.get entry.1) ∨
      Section15NativeOutput.Normal epsilon support (inventory.outputs.take entry.1.val)
          (inventory.outputs.get entry.1) ∨
      Section15NativeOutput.Bad (inventory.outputs.get entry.1))
    (gain : initialLinkUpsilon d / 2 ≤
      initialLinkUpsilon d / 2 * (section15QualifiedNativeGoodCount epsilon support inventory : ℝ) -
        (d : ℝ) * (section15QualifiedNativeBadCount inventory : ℝ))
    (noB : ∀ leaf ∈ tree.leaves,
      ¬ leaf.1.incidence.PieceIsThirtyThreeB Finset.univ Finset.univ) :
    Section15NativeCellGainStrong source d epsilon support :=
  ⟨inventory, tree, leaves, noEmpty, classified, gain,
    fun leaf member => section15ExportStrongB_of_not (noB leaf member)⟩

end

end Boltzmann.Molecule
