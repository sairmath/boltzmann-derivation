module

public import Boltzmann.Estimates.Prop97NormalizedErrorInterface

/-!
# The estimate-free per-leaf core of a Proposition 9.7 Output

Locked arXiv:2408.07818v3, Proposition 9.7 (printed p. 79) and the case of
`Err^1` in the proof of Proposition 6.2, Part 6 (p. 90).

The Section 9.2 per-leaf chain reads an Output only through its word and the
legality of its leaves; it never reads the (9.51) estimate. The qualified
Output (`Proposition97Qualified.Output`) and the normalized `F^err` Output
(`Proposition97NormalizedError.Output`) carry the same word, legality, leaf
count, classification and once-gain ledger on the same `.regular` chart, and
differ only in the estimate: the normalized one keeps the error loss
`cStar · rootCard`. `PerLeafCore` is the common estimate-free part, with the
two field-wise projections `Output.toPerLeafCore` and
`Proposition97NormalizedError.Output.toPerLeafCore`. The (9.51) estimate
enters the rate later as an explicit loss input (regular `0`, error family
`errorLoss`, normalized `cStar · rootCard`).

Nonclaims: no estimate, no new constant record; the projections copy fields.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere.Proposition97Qualified

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence

variable {source : InitialGainMolecule} {family : Family} {d : ℕ} {epsilon : ℝ}

/-- **The estimate-free per-leaf core of an Output**: the word, the legality of
its leaves, the leaf count, the classification and the once-gain ledger. -/
structure PerLeafCore (constants : Constants)
    (input : QualifiedSourceInput source family d epsilon) where
  word : Word source d
  legal : ∀ leaf : Leaf word, leaf.2.Legal (initialState (word.target leaf.1))
  leafCount : (Fintype.card (Leaf word) : ℝ) ≤
    constants.caseBase ^ source.molecule.data.incidence.atomCount *
      Real.rpow |Real.log epsilon| (constants.cStar * (source.definition71Rho : ℝ))
  classified : ∀ leaf : Leaf word, Classified input word leaf
  paidOnce : ∀ leaf : Leaf word, GainPaidOnce (epsilon := epsilon) word leaf

/-- The core of a qualified Output. -/
def Output.toPerLeafCore {constants : Constants}
    {input : QualifiedSourceInput source family d epsilon} (output : Output constants input) :
    PerLeafCore constants input :=
  ⟨output.word, output.legal, output.leafCount, output.classified, output.paidOnce⟩

@[simp] theorem Output.toPerLeafCore_word {constants : Constants}
    {input : QualifiedSourceInput source family d epsilon} (output : Output constants input) :
    output.toPerLeafCore.word = output.word := rfl

end Boltzmann.HardSphere.Proposition97Qualified

namespace Boltzmann.HardSphere.Proposition97NormalizedError

open Boltzmann.Molecule Boltzmann.Molecule.RawIncidence
open Proposition97Qualified

variable {source : InitialGainMolecule} {d : ℕ} {epsilon : ℝ}

/-- The core of a normalized `F^err` Output, on its own `.regular` chart. -/
def Output.toPerLeafCore {constants : Constants} {input : SourceInput source d epsilon}
    (output : Output constants input) : PerLeafCore constants input.toQualifiedSourceInput :=
  ⟨output.word, output.legal, output.leafCount, output.classified, output.paidOnce⟩

@[simp] theorem Output.toPerLeafCore_word {constants : Constants}
    {input : SourceInput source d epsilon} (output : Output constants input) :
    output.toPerLeafCore.word = output.word := rfl

end Boltzmann.HardSphere.Proposition97NormalizedError
