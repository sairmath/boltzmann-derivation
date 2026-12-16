module

public import Boltzmann.Estimates.Section15QuantitativeTreeInterface

/-!
# Section 15 tree, file 11: transport from `M°^{+j}` back to `M°` (statements)

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3, Case 2; Definition 8.10 (legal operation words) and Definition 3.10
(O-deletions).

GAIN's Proposition 9.7 is applied to the artificial-root carrier
`C = M°^{+j}`, which differs from `M° = removal M` only in the finish value
of the `j` chosen lines: root sentinel on `C`, the physical top layer on `M°`.
Its word lives on `C`. The transport replaces, along the whole word, the
finish values by those of `M°`:
* `withFinish data finish` keeps the incidence, the initial links, the
  bounds, the atom layers and the start layers, and replaces only the
  finish values;
* a finish assignment is pushed through every certified O-deletion of a
  deletion prefix along its line equivalence (`pushFinishODeletion`,
  `pushFinishPrefix`), so every deletion target is relayered by the same
  rule;
* the relayering is legitimate whenever the new finish values contain at
  least the layers contained by the old ones (`FinishDominates`); this
  holds for `M°` against `C`, because the chosen lines finish physically at
  the top layer, which contains every layer.

Nothing read by the word's legality, its initial states, the variables, the
state transports, the inherited gains, the classification or the counters
depends on a finish value except through these targets; the output fields
are read back on the relayered targets, and the ledger, leaf count and
constants are compared with GAIN's (9.51) on the carrier.

This module freezes the definitions and the target of file 11. Constants:
`TransportConstants` lists the relations between GAIN's constants and the
Chapter 15 constants, all fixed before `ε`.

Nonclaims: nothing is proved here; GAIN's producer is a premise of the
target, as in `ArtificialRootTransport`.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeTransport

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeTree

noncomputable section

/-! ## Relayering -/

/-- Replace the finish values of a molecule; the incidence, the initial
links, the bounds, the atom layers and the start layers are kept. -/
abbrev withFinish (data : MoleculeData)
    (finish : data.incidence.Line → FinishLayer data.layers.bounds) : MoleculeData where
  incidence := data.incidence
  layers := { data.layers with finishLayer := finish }
  links := data.links

/-- The new finish values contain every layer contained by the old ones. -/
def FinishDominates (data : MoleculeData)
    (finish : data.incidence.Line → FinishLayer data.layers.bounds) : Prop :=
  ∀ (line : data.incidence.Line) (layer : AtomLayer data.layers.bounds),
    (data.layers.finishLayer line).Contains layer → (finish line).Contains layer

/-- Push a finish assignment through one certified O-deletion, along its line
equivalence. -/
def pushFinishODeletion {source target : MoleculeData} (deletion : ODeletion source target)
    (finish : source.incidence.Line → FinishLayer source.layers.bounds) :
    target.incidence.Line → FinishLayer target.layers.bounds :=
  fun line => FinishLayer.cast deletion.bounds_eq (finish (deletion.lineEquiv.symm line))

/-- Push a finish assignment through a whole deletion prefix. -/
def pushFinishPrefix : {source target : MoleculeData} → ODeletionPrefix source target →
    (source.incidence.Line → FinishLayer source.layers.bounds) →
      target.incidence.Line → FinishLayer target.layers.bounds
  | _, _, .done _ _, finish => finish
  | _, _, .step first rest, finish => pushFinishPrefix rest (pushFinishODeletion first finish)

/-! ## Target statements of file 11 -/

/-- (T1) A dominating relayering of a well-formed molecule is well formed. -/
def WithFinishWellFormed : Prop :=
  ∀ (data : MoleculeData) (finish : data.incidence.Line → FinishLayer data.layers.bounds),
    data.WellFormed → FinishDominates data finish → (withFinish data finish).WellFormed

/-- (T2) Domination is pushed through every certified O-deletion. -/
def PushFinishDominates : Prop :=
  ∀ {source target : MoleculeData} (deletion : ODeletion source target)
    (finish : source.incidence.Line → FinishLayer source.layers.bounds),
    FinishDominates source finish →
      FinishDominates target (pushFinishODeletion deletion finish)

/-- The relations between GAIN's constants and the Chapter 15 constants,
fixed before `ε`: GAIN's case base and `C13` are at most the Chapter 15 ones,
the Chapter 15 `C*` pays the artificial-root growth `ρ(C) ≤ 2ρ' + κ + 2 + 2Γ`
(`C*₉₇ (2Γ + 2) ≤ C*`), and `ε₀ ≤ e⁻¹`, so that `|log ε| ≥ 1`. -/
structure TransportConstants (Gamma : ℕ) (gainConstants constants : Constants)
    (epsilonZero : ℝ) : Prop where
  caseBase_le : gainConstants.caseBase ≤ constants.caseBase
  cStar_le : gainConstants.cStar * (2 * (Gamma : ℝ) + 2) ≤ constants.cStar
  cThirteen_le : gainConstants.cThirteen ≤ constants.cThirteen
  epsilonZero_le : epsilonZero ≤ Real.exp (-1)

/-- (T) **File 11's producer**: under the constant relations, cc's transport
`ArtificialRootTransport` of the tree interface holds. -/
def ArtificialRootTransportProducer : Prop :=
  ∀ (d Gamma L : ℕ) (gainConstants constants : Constants) (epsilonZero : ℝ),
    TransportConstants Gamma gainConstants constants epsilonZero →
      ArtificialRootTransport d Gamma L gainConstants constants epsilonZero

end

end Boltzmann.Estimates.Section15QuantitativeTreeTransport
