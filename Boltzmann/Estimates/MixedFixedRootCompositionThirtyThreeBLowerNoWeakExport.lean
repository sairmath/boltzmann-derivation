module

public import Boltzmann.Estimates.Prop97QualifiedInterface
public import Boltzmann.Estimates.Prop97BlueprintInterface
public import Boltzmann.Molecule.Cutting.Good
public import Boltzmann.Molecule.Cutting.OperationSequence
public import Boltzmann.Molecule.Cutting.Prop1217

/-!
# The proposed export: no weak degeneracy on the lower carrier of `{33B}` components

Locked arXiv:2408.07818v3, Proposition 9.3(2) with its Case 3 and the lower
gaps (9.23) (printed pp. 78–82), Definition 12.16 and Proposition 12.17
(printed p. 150), and Proposition 12.18, MAINUD Stage 4 with its use in
Stage 6 (printed p. 169: the `{33B}` pieces lie in `M_D`, which has no weakly
degenerate atom or atom pair).

`LowerNoWeakExport output` states, for a produced qualified Proposition 9.7
output (`HardSphere.Proposition97Qualified.Output`): for every leaf of the
word, every `{33B}` component `X` of the leaf output (`outputMolecule`) and
every state of GAIN's goodness restriction of that leaf
(`(goodnessContext input word leaf).restriction`, the set on which
`Output.classified` is stated), there are a carrier `L ⊇ X.atoms` and
splitting data `D` on the leaf target read from that state — `D.eps = ε`,
`D.v e` the velocity half of the edge `e`'s phase, `D.t` the atom clocks —
with no weakly degenerate atom and no weakly degenerate atom pair in `L`
(Definition 12.16: `definition1216WeakDegeneracyCount D L = 0`).

This file contains only the definition. It imports only modules that are on
main, so the producer can import it without any `MixedFixedRootComposition`
module; the consumer is `MixedFixedRootCompositionThirtyThreeBLowerNoWeak`.

## Nonclaims

`LowerNoWeakExport` is GAIN's proposed export. It is a definition only: it is
not produced, assumed or used here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Molecule.MixedFixedRootComposition.Blocks

open HardSphere.Proposition97Qualified

section Output

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}
  {constants : Constants} {input : QualifiedSourceInput source family d epsilon}

/-- **GAIN's proposed export: no weak degeneracy on the lower carrier** of
every `{33B}` component of every leaf output, at every state of the leaf's
goodness restriction, for the splitting data read from that state. -/
def LowerNoWeakExport (output : Output constants input) : Prop :=
  ∀ leaf : Leaf output.word, ∀ X ∈ outputMolecule output.word leaf, X.IsThirtyThreeB →
    ∀ state ∈ (goodnessContext input output.word leaf).restriction,
      ∃ L : Finset (output.word.target leaf.1).incidence.Atom, X.atoms ⊆ L ∧
        ∃ D : (output.word.target leaf.1).incidence.SplittingData d,
          D.eps = epsilon ∧ (∀ e, D.v e = (state.1 e).2) ∧ D.t = state.2 ∧
            (output.word.target leaf.1).incidence.definition1216WeakDegeneracyCount D L = 0

end Output

end Boltzmann.Molecule.MixedFixedRootComposition.Blocks
