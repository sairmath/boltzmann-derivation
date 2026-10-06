module

public import Boltzmann.Estimates.Section15QuantitativeTreeTransportProducer
public import Boltzmann.Estimates.Section15QuantitativeTreeArtificialRootQualified

/-!
# Section 15 tree: the artificial-root branch from GAIN's caps producer

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3, Case 2 (Proposition 9.7 applied to `M°^{+j}`).

The tree interface assembles the artificial-root branch producer from three
named inputs (`artificialRootBranchProducer_of_named_producers`): GAIN's
Proposition 9.7 for the relaxed Chapter 15 caps with explicit roots
(`Section15CapsProducer`), the composite (A5) of tree file 10 and the
transport of tree file 11. The last two are proved
(`artificialRootComposite`, `artificialRootTransportProducer`), so the
artificial-root branch is conditional only on GAIN's caps producer and on
the constant relations `TransportConstants`, all fixed before `ε`.

Nonclaims: GAIN's caps producer is a premise here, not a result.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeTransport

open Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.Estimates.Section15QuantitativeTreeArtificialRoot

/-- **The artificial-root branch producer**, conditional only on GAIN's
Chapter 15 caps producer and the constant relations of the transport. -/
theorem artificialRootBranchProducer_of_caps (d Gamma L : ℕ)
    (gainConstants constants : Constants) (epsilonZero : ℝ)
    (caps : Section15CapsProducer d Gamma L gainConstants epsilonZero)
    (relations : TransportConstants Gamma gainConstants constants epsilonZero) :
    ArtificialRootBranchProducer d Gamma L constants epsilonZero :=
  artificialRootBranchProducer_of_named_producers d Gamma L gainConstants constants epsilonZero caps
    artificialRootComposite
    (artificialRootTransportProducer d Gamma L gainConstants constants epsilonZero relations)

end Boltzmann.Estimates.Section15QuantitativeTreeTransport
