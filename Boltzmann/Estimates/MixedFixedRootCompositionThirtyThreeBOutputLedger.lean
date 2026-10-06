module

public import Boltzmann.Molecule.MixedFixedRootCompositionThirtyThreeBBlocksRun
public import Boltzmann.Molecule.MixedFixedRootCompositionBlocksOutput

/-!
# The once-gain ledger and the classification on the refined blocks

Locked arXiv:2408.07818v3, Definition 9.4 (printed p. 76), Proposition 9.7
and (9.51) (p. 79), with the corrected initial gain set of Section 5 (one
`ε^υ` per selected isolated bottom end, (5.82)).

For a produced `Proposition97Qualified.Output` (GAIN's frozen interface, not
rewritten) and each word leaf, the refined blocks `refinePlanB` of the leaf's
own run output (every component one block, a `{33A}` component its two
singletons, a `{33B}` component one two-atom block):

* `prod_weight_refinePlanFromB`: the product of the gain weights of the
  components equals the product of the gain weights of the refined blocks
  (a `{33A}` split pays its two disjoint singletons, `weight_union`);
* `output_refined_paidOnce`: hence the leaf's once-gain equation
  (`GainPaidOnce`, field `paidOnce`) holds verbatim on the refined blocks:
  `gain.factor = weight(onEmpty) * ∏_blocks weight(onAtoms block)`;
* `output_refined_classified`: every refined block lies inside a classified
  component of the leaf output (field `classified`), at that component's own
  index.

## Nonclaims

No integral identity and no estimate; the gain factor is read, never
inserted. Only the frozen `Output` fields are used.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open Classical
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent

noncomputable section

/-! ## Gain weights over a refinement -/

section Weights

variable {data : MoleculeData} (wf : data.WellFormed) (gain : InitialGainSet data)
  (d : ℕ) (epsilon : ℝ)

include wf

/-- One component pays exactly what its refined blocks pay. -/
theorem prod_weight_refineComponentB (select : Bool) (source : ℕ)
    (X : data.incidence.CutComponent) (elementary : X.IsElementary) :
    ((refineComponentB select source X).map fun block =>
        InitialGainAllocation.weight d epsilon
          (InitialGainAllocation.onAtoms gain block.atoms)).prod =
      InitialGainAllocation.weight d epsilon (InitialGainAllocation.onAtoms gain X.atoms) := by
  have mapped : (refineComponentB select source X).map (fun block =>
      InitialGainAllocation.weight d epsilon (InitialGainAllocation.onAtoms gain block.atoms)) =
      ((refineComponentB select source X).map BlockB.atoms).map (fun atoms =>
        InitialGainAllocation.weight d epsilon (InitialGainAllocation.onAtoms gain atoms)) := by
    rw [List.map_map]
    rfl
  rw [mapped]
  rcases refineComponentB_atoms select source X elementary with
    single | ⟨m, n, different, pair, _, split⟩
  · rw [single]
    simp
  · rw [split, pair]
    have apart : Disjoint ({m} : Finset data.incidence.Atom) {n} :=
      Finset.disjoint_singleton.mpr different
    have union : ({m, n} : Finset data.incidence.Atom) = {m} ∪ {n} := by
      ext x
      simp
    rw [union, InitialGainAllocation.onAtoms_union,
      InitialGainAllocation.weight_union d epsilon
        (InitialGainAllocation.disjoint_onAtoms gain wf apart)]
    simp

/-- **The components pay exactly what the refined blocks pay.** -/
theorem prod_weight_refinePlanFromB (select : ℕ → Bool) :
    ∀ (i : ℕ) (mol : data.incidence.CutMolecule), (∀ X ∈ mol, X.IsElementary) →
      ((refinePlanFromB select i mol).map fun block =>
          InitialGainAllocation.weight d epsilon
            (InitialGainAllocation.onAtoms gain block.atoms)).prod =
        (mol.map fun piece => InitialGainAllocation.weight d epsilon
          (InitialGainAllocation.onAtoms gain piece.atoms)).prod
  | _, [], _ => rfl
  | i, X :: rest, elementary => by
      simp only [refinePlanFromB, List.map_append, List.prod_append, List.map_cons,
        List.prod_cons]
      rw [prod_weight_refineComponentB wf gain d epsilon (select i) i X
          (elementary X List.mem_cons_self),
        prod_weight_refinePlanFromB select (i + 1) rest
          (fun Y hY => elementary Y (List.mem_cons_of_mem _ hY))]

end Weights

/-! ## The frozen output fields on the refined blocks -/

section Output

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The once-gain equation on the refined blocks.** -/
theorem output_refined_paidOnce (output : Output constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) :
    source.gain.factor d epsilon =
      InitialGainAllocation.weight d epsilon
          (InitialGainAllocation.onEmpty (inheritedGain output.word leaf)) *
        ((refinePlanB select (outputMolecule output.word leaf)).map fun block =>
          InitialGainAllocation.weight d epsilon
            (InitialGainAllocation.onAtoms (inheritedGain output.word leaf) block.atoms)).prod := by
  obtain ⟨_, _, paid⟩ := output.paidOnce leaf
  rw [paid]
  unfold refinePlanB
  rw [prod_weight_refinePlanFromB (output.word.trace leaf.1).target_wellFormed
    (inheritedGain output.word leaf) d epsilon select 0 (outputMolecule output.word leaf)
    (output_elementary output leaf)]

/-- **Every refined block lies in a classified component**, at that
component's own index (`≺cut` position). -/
theorem output_refined_classified (output : Output constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (block : BlockB (output.word.target leaf.1).incidence)
    (member : block ∈ refinePlanB select (outputMolecule output.word leaf)) :
    ∃ X, (outputMolecule output.word leaf)[block.source]? = some X ∧ block.atoms ⊆ X.atoms ∧
      (InitialGainGoodness.Component.IsGood (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf)
          ((outputMolecule output.word leaf).take block.source) X ∨
        InitialGainGoodness.Component.IsNormal (inheritedGain output.word leaf)
          (goodnessContext input output.word leaf)
          ((outputMolecule output.word leaf).take block.source) X ∨
        GoodnessContext.IsBad X) := by
  obtain ⟨X, hX, _, inside⟩ := source_of_mem_refinePlanFromB select 0
    (outputMolecule output.word leaf) block member
  rw [Nat.sub_zero] at hX
  exact ⟨X, hX, inside, output.classified leaf block.source X hX⟩

end Output

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
