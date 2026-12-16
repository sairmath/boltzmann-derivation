module

public import Boltzmann.Estimates.Section15QuantitativeTreeAssemblyConstants

/-!
# Section 15 tree, file 12: the per-class assembly

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3 assuming Proposition 15.1, both alternatives of (3.7).

At the joint constants of `jointProducers` (case base before `L`; per `L`
the constants and `ε₀`, all before `ε`), every truncation class is
dispatched by the alternative of (3.7) it lies in:
* `Γ < ρ(Mℓ)`: the DOWN and artificial-root producers, with the class's
  same-E top provenance, feed the one whole-sequence selection
  `section15Output_of_selection` (the per-class step of the committed
  `section15TreeStatement_of_named_producers`), which gives the (15.2')
  `Section15Output`;
* `¬ Γ < ρ(Mℓ)`: the particle-large producer, under the root cap, gives the
  artificial-root `BranchOutput` with ledger at least `C13⁻¹(ρ' + κ) − 2(d−1)`,
  and `particleLargeSize` gives `Λℓ < 2|M°| + s`.

The result `section15AssemblyTarget` is conditional only on the two named
premises: GAIN's caps statement on its frozen `section15Caps` and cc's DOWN
branch with its constants. The consumers of both outputs are HUB's
ledger-generic truncation class rate (through `RemovalWholeIdentity`) and
FRONT's (3.20) class sum, as described in the statement module.
`section15TreeStatement_of_premises` also gives the committed tree target
`Section15TreeStatement` from the same premises, through the committed
`section15TreeStatement_of_named_producers`.

Nonclaims: neither premise is proved here; nothing about the Section 9.2
rate, Proposition 6.3 or equation (3.20) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeAssembly

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeTree
open Boltzmann.Estimates.Section15QuantitativeTreeParticleLarge

/-- **The Chapter 15 per-class assembly**: GAIN's caps statement on
`section15Caps` and cc's DOWN branch with its constants give the class
statement, covering both alternatives of (3.7). -/
theorem section15AssemblyTarget (d Gamma : ℕ) : Section15AssemblyTarget d Gamma := by
  intro caps down
  obtain ⟨caseBase, baseOne, joint⟩ := jointProducers d Gamma caps down
  refine ⟨caseBase, baseOne, ?_⟩
  intro L
  obtain ⟨constants, sameBase, epsilonZero, positive, atMostOne, downProducer, artificial,
    particleLarge⟩ := joint L
  refine ⟨constants, sameBase, epsilonZero, positive, atMostOne, ?_⟩
  intro parameters compatible sameL sameGamma epsilonSmall ell source qualified rootCap links
    provenance input aligned
  by_cases large : TopRecollisionLarge parameters.Gamma source
  · obtain ⟨output⟩ := section15Output_of_selection constants input
      (fun _ => artificial parameters compatible sameL sameGamma epsilonSmall ell source qualified
        large links input aligned)
      (fun _ => downProducer parameters compatible sameL sameGamma epsilonSmall ell source qualified
        large links (provenance large) input aligned)
    exact ⟨.recollision large output⟩
  · obtain ⟨output⟩ := particleLarge parameters compatible sameL sameGamma epsilonSmall ell source
      qualified rootCap links input aligned
    exact ⟨.particleLarge large (particleLargeSize parameters ell source qualified.1 large) output⟩

/-- The committed tree target `Section15TreeStatement` from the same two
premises, through `section15TreeStatement_of_named_producers`. -/
theorem section15TreeStatement_of_premises (d Gamma : ℕ)
    (caps : Section15CapsGainStatement d Gamma) (down : DownBranchStatement d Gamma) :
    Section15TreeStatement d Gamma := by
  obtain ⟨caseBase, baseOne, joint⟩ := jointProducers d Gamma caps down
  refine section15TreeStatement_of_named_producers d Gamma caseBase baseOne fun L => ?_
  obtain ⟨constants, sameBase, epsilonZero, positive, atMostOne, downProducer, artificial, _⟩ :=
    joint L
  exact ⟨constants, sameBase, epsilonZero, positive, atMostOne, downProducer, artificial⟩

end Boltzmann.Estimates.Section15QuantitativeTreeAssembly
