module

public import Boltzmann.Estimates.Section15QuantitativeTreeParticleLargeComposite
public import Boltzmann.Estimates.Section15QuantitativeTreeParticleLargeTransport
public import Boltzmann.Molecule.Section10.Proposition72AuxiliaryStructuralCaps

/-!
# Section 15 tree, file 12: the particle-large branch producer

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3 ("otherwise `|Mℓ|p > Λℓ`, in which case we can argue similarly as
below").

The particle-large producer is assembled from three named inputs
(`particleLargeBranchProducer_of_named_producers`): GAIN's Proposition 9.7
for the relaxed Chapter 15 caps with explicit roots (`Section15CapsProducer`),
the composite (A5-PL) and the core transport.  The last two are proved
(`particleLargeComposite`, `artificialRootTransportCoreProducer`), so the
particle-large branch is conditional only on GAIN's caps producer and on the
constant relations `TransportConstants`, all fixed before `ε`.

The producer's root cap is `s ≤ Λℓ`; FRONT's cap `s ≤ A_L` gives it by (1.32)
(`rootCard_le_Lambda_of_le_terminal`, from main's `terminal_le_A` and
`A_le_Lambda`).

Nonclaims: GAIN's caps producer is a premise here, not a result; no class
rate, time integration or (6.4)-type estimate is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge

open Boltzmann.Molecule Boltzmann.HardSphere Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.Estimates.Section15QuantitativeTreeTransport

/-- **The particle-large branch producer**, conditional only on GAIN's
Chapter 15 caps producer and the constant relations of the transport. -/
theorem particleLargeBranchProducer_of_caps (d Gamma L : ℕ)
    (gainConstants constants : Constants) (epsilonZero : ℝ)
    (caps : Section15CapsProducer d Gamma L gainConstants epsilonZero)
    (relations : TransportConstants Gamma gainConstants constants epsilonZero) :
    ParticleLargeBranchProducer d Gamma L constants epsilonZero :=
  particleLargeBranchProducer_of_named_producers d Gamma L gainConstants constants epsilonZero caps
    particleLargeComposite
    (artificialRootTransportCoreProducer d Gamma L gainConstants constants epsilonZero relations)

/-- FRONT's root cap `s ≤ A_L` gives the producer's root cap `s ≤ Λℓ`:
`A_L ≤ Aℓ ≤ Λℓ` by (1.32) for a positive dimension. -/
theorem rootCard_le_Lambda_of_le_terminal (parameters : Proposition325Parameters)
    (dimension : 1 ≤ parameters.scaleDimension) (ell : PositiveCumulantLayerIndex parameters.L)
    {source : InitialGainMolecule}
    (cap : Proposition97Blueprint.rootCard source ≤ parameters.A parameters.L) :
    Proposition97Blueprint.rootCard source ≤ parameters.Lambda ell.1 := by
  have index : ell.1 ≤ parameters.L := (Finset.mem_Icc.mp ell.2).2
  exact cap.trans ((parameters.terminal_le_A dimension index).trans
    (parameters.A_le_Lambda dimension index))

end Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge
