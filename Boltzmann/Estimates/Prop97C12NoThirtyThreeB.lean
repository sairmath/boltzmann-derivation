module

public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBLowerNoWeakExport

/-!
# Outputs without `{33B}` pieces carry the lower no-weak export (cc)

Locked arXiv:2408.07818v3, Definition 8.11 (printed p. 64) and Proposition
9.3(2) with the lower gaps (9.23) (printed pp. 78-82).

`LowerNoWeakExport` only speaks about the `{33B}` components of the leaf
outputs.  A `{2}`, `{3}`, `{4}`, `{33A}` or `{44}` component is not a `{33B}`
(`c12_not_thirtyThreeB_of_shape`, `c12_not_thirtyThreeB_of_fortyFour`), so an
Output whose leaves have no `{33B}` component carries the export
(`c12_lowerNoWeakExport_of_noThirtyThreeB`).

Nonclaims: no Output is produced here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

private theorem not_thirtyThree_of_singleton {M : RawIncidence} {X : M.CutComponent}
    {a : M.Atom} (single : X.atoms = {a}) : ¬ X.IsThirtyThree := by
  rintro ⟨m, n, distinct, pair, -⟩
  have hm : m ∈ X.atoms := by rw [pair]; exact Finset.mem_insert_self _ _
  have hn : n ∈ X.atoms := by
    rw [pair]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [single, Finset.mem_singleton] at hm hn
  exact distinct (hm.trans hn.symm)

/-- A `{2}`, `{3}`, `{4}` or `{33A}` component is not a `{33B}`. -/
theorem c12_not_thirtyThreeB_of_shape {M : RawIncidence} {X : M.CutComponent}
    (shape : X.IsTwo ∨ X.IsThree ∨ X.IsFour ∨ X.IsThirtyThreeA) : ¬ X.IsThirtyThreeB := by
  rcases shape with ⟨a, single, -⟩ | ⟨a, single, -⟩ | ⟨a, single, -⟩ | pair
  · exact fun thirtyThreeB => not_thirtyThree_of_singleton single thirtyThreeB.1
  · exact fun thirtyThreeB => not_thirtyThree_of_singleton single thirtyThreeB.1
  · exact fun thirtyThreeB => not_thirtyThree_of_singleton single thirtyThreeB.1
  · exact fun thirtyThreeB => thirtyThreeB.2 pair

/-- A `{44}` component is not a `{33B}`. -/
theorem c12_not_thirtyThreeB_of_fortyFour {M : RawIncidence} {X : M.CutComponent}
    (four : X.IsFortyFour) : ¬ X.IsThirtyThreeB := by
  rintro ⟨⟨m', n', -, pair', -, three, -⟩, -⟩
  obtain ⟨m, n, -, pair, -, fourM, fourN⟩ := four
  have hm : m' ∈ X.atoms := by rw [pair']; exact Finset.mem_insert_self _ _
  rw [pair, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with same | same
  · rw [same] at three
    omega
  · rw [same] at three
    omega

/-- **An Output without `{33B}` components carries the lower no-weak export.** -/
theorem c12_lowerNoWeakExport_of_noThirtyThreeB {source : InitialGainMolecule}
    {family : Family} {d : ℕ} {epsilon : ℝ} {constants : Constants}
    {input : QualifiedSourceInput source family d epsilon} (output : Output constants input)
    (none : ∀ leaf : Leaf output.word, ∀ X ∈ outputMolecule output.word leaf,
      ¬ X.IsThirtyThreeB) :
    Boltzmann.Molecule.MixedFixedRootComposition.Blocks.LowerNoWeakExport output := by
  intro leaf X member thirtyThreeB
  exact absurd thirtyThreeB (none leaf X member)

end Boltzmann.HardSphere.Proposition97Qualified
