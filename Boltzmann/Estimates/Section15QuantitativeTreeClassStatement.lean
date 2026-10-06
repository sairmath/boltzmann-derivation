module

public import Boltzmann.Estimates.Section15QuantitativeTreeDownStatement
public import Boltzmann.Estimates.Section15QuantitativeTreeCapsBridge
public import Boltzmann.Estimates.Prop97Section15CapsProducer

/-!
# Section 15 trees: the class statement (cc)

Source: arXiv:2408.07818v3, printed page 178, proof of Proposition 6.3
assuming Proposition 15.1, with Definition 1.6(3) (printed page 14: `Γ = Γ(d)`
is fixed sufficiently large depending only on `d`).

`section15ClassStatement_of_caps` reduces the Chapter 15 class statement to the
caps statement `Section15CapsGainStatement`, stated on GAIN's `section15Caps`.
These caps are the tree's `artificialParameters` (`rfl`,
`artificialParameters_eq_section15Caps`), and the tree's
`Section15CapsStatement` on them is proved (`c12_section15CapsStatement`).
Hence `section15ClassStatement`: the Chapter 15 class statement for every `Γ`
at least the DOWN threshold `section15GammaThreshold d`.

Nonclaims: nothing about the Section 9.2 rate, Proposition 6.3 or equation
(3.20) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeAssembly

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeTree

/-- **GAIN's caps statement on `section15Caps` holds**: it is the tree's
`Section15CapsStatement`, since `section15Caps = artificialParameters`. -/
theorem section15CapsGainStatement_holds (d Gamma : ℕ) : Section15CapsGainStatement d Gamma := by
  obtain ⟨caseBase, one, producers⟩ := c12_section15CapsStatement d Gamma
  refine ⟨caseBase, one, fun L => ?_⟩
  obtain ⟨constants, sameBase, epsilonZero, positive, small, producer⟩ := producers L
  refine ⟨constants, sameBase, epsilonZero, positive, small, ?_⟩
  intro parameters compatible sameL sameGamma epsilonSmall ell carrier member roots input aligned
  rw [← artificialParameters_eq_section15Caps] at member
  exact producer parameters compatible sameL sameGamma epsilonSmall ell carrier member roots input
    aligned

/-- **The Chapter 15 class statement**, for every `Γ` at least the DOWN
threshold. -/
theorem section15ClassStatement (d Gamma : ℕ) (gammaLarge : section15GammaThreshold d ≤ Gamma) :
    Section15ClassStatement d Gamma :=
  section15ClassStatement_of_caps d Gamma gammaLarge (section15CapsGainStatement_holds d Gamma)

end Boltzmann.Estimates.Section15QuantitativeTreeAssembly
