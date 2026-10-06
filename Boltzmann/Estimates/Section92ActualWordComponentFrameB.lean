module

public import Boltzmann.Estimates.Section92ActualWordBuildPrefixB
public import Boltzmann.Estimates.MixedFixedRootCompositionThirtyThreeBCore

/-!
# The actual component frame on the extended co-spine

The component frame of `Section92ActualWordCanonicalThreeFrameReadback`
(`actualComponentFreeRemainder`, `actualComponentState`,
`actual_component_frame_source_readback`), for words whose leaves may carry
`{33B}` components. The frame of the run-output component `i` is the actual
extended build prefix (`Section92ActualWordBuildPrefixB`) reached after the
later refined blocks `refinePlanFromB select (i + 1) (… .drop (i + 1))` of the
same output have been peeled; a later `{33B}` component is ONE such block.
In the original module the component frame is, by `rfl`, the build prefix at
exactly this index (`actual_component_remainder_eq_build_prefix`,
`actual_component_state_eq_build_prefix`); here it is defined that way from
the public extended prefix API, so no private frame is reached.

Nonclaims: no estimate, no measure statement and no new kernel. The Three
frame head, atom range and fixed-slot readers of the original module are not
mirrored here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section92ActualWordComponentFrameB

open Classical Boltzmann.Molecule
open HardSphere.Proposition97Qualified
open RawIncidence RawIncidence.CutComponent RawIncidence.OperationTree
open MixedFixedRootComposition MixedFixedRootComposition.Blocks
open MixedFixedRootComposition.Reorder.Word
open Section92ActualWordBuildPrefixB

noncomputable section

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- The actual free remainder reached after the later refined blocks of
the same legal-word output have been peeled from its extended build. The
caller supplies no frame. -/
def actualComponentFreeRemainderB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (i : ℕ) :
    FreeRemainder (output.word.target leaf.1) :=
  actualBuildPrefixFreeRemainderB output leaf select noTwo
    (refinePlanFromB select (i + 1) ((outputMolecule output.word leaf).drop (i + 1))).length

/-- Read the complete original state through exactly the free outputs that
the same reversed extended build has already peeled. Fixed copies retain
their actual correlated values; signed clocks are never shifted. -/
def actualComponentStateB (output : PerLeafCore constants input) (leaf : Leaf output.word)
    (select : ℕ → Bool) (noTwo : source.molecule.data.incidence.NoTwoOvSegments)
    (i dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence) :
    Definition73AllEdgeRealAssociatedVariables dimension
      (actualComponentFreeRemainderB output leaf select noTwo i).data.incidence :=
  actualBuildPrefixStateB output leaf select noTwo
    (refinePlanFromB select (i + 1) ((outputMolecule output.word leaf).drop (i + 1))).length
    dimension state

/-- Pointwise regular-contact, all-port phase and signed-clock readback
for the computed actual extended frame. No ambient AE assertion is
restricted to a fixed fiber, and no phase alignment is assumed at a caller's
remainder. -/
theorem actual_component_frame_source_readbackB (output : PerLeafCore constants input)
    (leaf : Leaf output.word) (select : ℕ → Bool)
    (noTwo : source.molecule.data.incidence.NoTwoOvSegments) (i dimension : ℕ)
    (state : Definition73AllEdgeRealAssociatedVariables dimension
      (output.word.target leaf.1).incidence)
    (regular : ∀ atom, state ∈
      (ActualNativeFreeSpine.canonicalFamily (output.word.trace leaf.1).target_wellFormed
        atom).definition73RegularContactStateSet epsilon) :
    let R := actualComponentFreeRemainderB output leaf select noTwo i
    let read := actualComponentStateB output leaf select noTwo i dimension state
    (∀ atom, read ∈
      (ActualNativeFreeSpine.canonicalFamily R.wf atom).definition73RegularContactStateSet
        epsilon) ∧
      (∀ p, read.1 (R.data.incidence.portEdge p) =
        state.1 ((output.word.target leaf.1).incidence.portEdge (R.port p))) ∧
      ∀ a, read.2 a = state.2 (R.atom a) := by
  exact actual_build_prefix_frame_source_readbackB output leaf select noTwo
    (refinePlanFromB select (i + 1) ((outputMolecule output.word leaf).drop (i + 1))).length
    dimension state regular

end

end Boltzmann.Estimates.Section92ActualWordComponentFrameB
