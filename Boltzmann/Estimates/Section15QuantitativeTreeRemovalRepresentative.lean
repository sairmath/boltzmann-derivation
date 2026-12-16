module

public import Boltzmann.Estimates.Section15QuantitativeTreeRemovalStatement
public import Boltzmann.Molecule.InitialGainTruncationRepresentative

/-!
# Section 15 tree, file 9: the actual truncation predicate as the literal pair

Locked source: arXiv:2408.07818v3, Definition 3.20(4) (printed page 32), with
the author initial-gain correction C1729.

Main's actual qualification
`InitialGainMolecule.ExactIsFTruncationErrorRepresentative parameters M`
(byte-identical snapshot of `Boltzmann/Molecule/InitialGainTruncationRepresentative.lean`)
is, field by field, the eight clauses of `TruncationCountClauses parameters M`
together with the corrected lower clause `LowerClauseD parameters M`. The
targets of file 9 are stated for this pair; this bridge lets the consumers,
which produce main's predicate, use them.

Nonclaims: the bridge is a restatement; nothing about the removal is proved
here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeRemoval

open Boltzmann.Molecule Boltzmann.Estimates.Section15QuantitativeCount

/-- Main's corrected truncation predicate is exactly the literal pair. -/
theorem exactIsFTruncationErrorRepresentative_iff
    (parameters : MoleculeData.Definition320Parameters) (source : InitialGainMolecule) :
    source.ExactIsFTruncationErrorRepresentative parameters ↔
      TruncationCountClauses parameters source ∧ LowerClauseD parameters source := by
  constructor
  · rintro ⟨lowest, highest, lifespans, lowerA, lowerB, lowerForests, initialForest, lowerD, top⟩
    exact ⟨⟨lowest, highest, lifespans, lowerA, lowerB, lowerForests, initialForest, top⟩, lowerD⟩
  · rintro ⟨⟨lowest, highest, lifespans, lowerA, lowerB, lowerForests, initialForest, top⟩, lowerD⟩
    exact ⟨lowest, highest, lifespans, lowerA, lowerB, lowerForests, initialForest, lowerD, top⟩

end Boltzmann.Estimates.Section15QuantitativeTreeRemoval
