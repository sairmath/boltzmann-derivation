module

public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBBlocks
public import Boltzmann.Molecule.MixedFixedRootCompositionBlocksOutput
public import Boltzmann.Estimates.Prop1218ActualPrefixNoTwo

/-!
# Extended refined co-spines of a qualified Proposition 9.7 output

Locked arXiv:2408.07818v3, Definition 9.4(3c) (printed p. 76), Proposition 9.7
(p. 79), Proposition 9.3(2) (pp. 79–82), Proposition 10.4(2) (p. 96), and
Proposition 8.18 with (8.9) (p. 74).

For a produced `Proposition97Qualified.Output constants input` (GAIN's frozen
interface, not rewritten) and each of its word leaves:

* `output_shapesB`: every component of the leaf's run output is elementary,
  and every `{33B}` component has C atoms (`output_elementary`,
  `output_thirtyThreeB_bothC`); no component is excluded;
* `outputCoSpineB`: the extended refined co-spine of the leaf's own run
  output, on the target of the leaf's own deletion prefix, every `{33B}`
  component being ONE `thirtyThreeB` node;
* `blocks_outputCoSpineB`: its leaf blocks are the refined blocks
  `refinePlanB` of `outputMolecule word leaf`.

The only extra input is the source's `NoTwoOvSegments` (Proposition 10.4(2)),
which the actual qualified sources carry (`SourceQualification.noTwoOvSegments`
of `QualifiedMember`); it is transported along the leaf's deletion prefix by
`q1218_actual_prefix_noTwo`.

## Nonclaims

No `{33B}` hypothesis on the output is assumed. Without `NoTwoOvSegments` a
classified `{33B}` component with two parallel bonds would have no two-sided
leaf geometry; this case is not covered. No analytic identity, estimate or
signed statement is made here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open HardSphere.Proposition97Qualified
open ActualProfileCutTree ActualProfileCutTree.P818
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open RawIncidence.OperationTree.P818
open ThirtyThreeB (CoSpineB)

noncomputable section

section Output

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **The shapes needed by the extended refinement**, for every leaf of a
classified output: elementary components, C atoms in every `{33B}`
component. -/
theorem output_shapesB (output : Output constants input) (leaf : Leaf output.word) :
    ∀ X ∈ (leaf.2.run ⟨initialMolecule (output.word.target leaf.1), Set.univ⟩).molecule,
      X.IsElementary ∧ (X.IsThirtyThreeB →
        ∀ a ∈ X.atoms, (output.word.target leaf.1).incidence.atomKind a = .C) := by
  intro X hX
  refine ⟨output_elementary output leaf X hX, fun hB a ha => ?_⟩
  obtain ⟨m, n, _, hatoms, hm, hn⟩ := output_thirtyThreeB_bothC output leaf hX hB
  rw [hatoms, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact hm
  · exact hn

/-- The target of a leaf's deletion prefix has no two atoms joined by two
ov-segments when the source has none. -/
theorem output_target_noTwo (output : Output constants input) (leaf : Leaf output.word)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    (output.word.target leaf.1).incidence.NoTwoOvSegments :=
  HardSphere.q1218_actual_prefix_noTwo (output.word.trace leaf.1) noTwo

/-- **The extended refined co-spine of a word leaf**, on the target of the
leaf's own deletion prefix, built from the leaf's own run output; every
`{33B}` component is one `thirtyThreeB` node. -/
def outputCoSpineB (output : Output constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    Σ tree : CutTree (output.word.target leaf.1) (output.word.trace leaf.1).target_wellFormed,
      CoSpineB tree :=
  runCoSpineB (output.word.trace leaf.1).target_wellFormed
    ((output.word.trace leaf.1).target_isFull input.full)
    (output_target_noTwo output leaf noTwo) select leaf.2 Set.univ
    (output.legal leaf) (output_shapesB output leaf)

/-- **Readback to the run output.** -/
theorem blocks_outputCoSpineB (output : Output constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) :
    blocks (outputCoSpineB output leaf select noTwo).1 =
      (refinePlanB select (outputMolecule output.word leaf)).map BlockB.atoms :=
  blocks_runCoSpineB _ _ _ select leaf.2 Set.univ (output.legal leaf)
    (output_shapesB output leaf)

end Output

end

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
