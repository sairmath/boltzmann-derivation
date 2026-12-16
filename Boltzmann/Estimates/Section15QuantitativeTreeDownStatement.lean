module

public import Boltzmann.Estimates.Section15QuantitativeTreeDownProducer
public import Boltzmann.Estimates.Section15QuantitativeTreeAssembly

/-!
# Section 15 trees: the DOWN branch statement and the class statement

Source: arXiv:2408.07818v3, printed page 178, proof of Proposition 6.3
assuming Proposition 15.1, with Definition 1.6(3) (printed page 14: "We fix
`Γ = Γ(d)` sufficiently large but depending only on `d`") and the convention
that every constant is fixed before `ε`.

`downBranchStatement` discharges the premise `DownBranchStatement` of the
committed per-class assembly (`Section15QuantitativeTreeAssemblyStatement`)
from `downBranchProducer_of_constants`: the case base `2^82` is fixed before
`L`, and for every `L` the constants `downConstants` (`C* = 1`, `C13 = 1`) and
`ε₀ = e⁻¹`, all before `ε`; the only relation is `Γ ≥ section15GammaThreshold d`
(Proposition 15.1's `D·K_D < Γ`).

`section15ClassStatement_of_caps` then applies the committed
`section15AssemblyTarget`: the Chapter 15 class statement depends only on
GAIN's caps statement `Section15CapsGainStatement` (plus the per-class inputs
of `Section15ClassStatement` itself: the literal qualifications, the root cap,
`LinkQualified` and, in the recollision branch, the same-E provenance).

Nonclaims: GAIN's caps statement is a premise, not proved here; nothing about
the Section 9.2 rate, Proposition 6.3 or equation (3.20) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeAssembly

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeTree

noncomputable section

/-- The constants of the DOWN branch: case base `2^82`, `C* = 1`, `C13 = 1`.
The DOWN ledger bound `υ/2 + (d − 1)κ` reads none of them. -/
def downConstants : Constants where
  caseBase := 2 ^ 82
  caseBase_one := one_le_pow₀ (by norm_num)
  cStar := 1
  cStar_one := le_rfl
  cThirteen := 1
  cThirteen_pos := one_pos

/-- **cc's DOWN branch with its constants**: the case base `2^82` before `L`,
and for every `L` the constants `downConstants` and `ε₀ = e⁻¹`. -/
theorem downBranchStatement (d Gamma : ℕ) (gammaLarge : section15GammaThreshold d ≤ Gamma) :
    DownBranchStatement d Gamma :=
  ⟨2 ^ 82, one_le_pow₀ (by norm_num), fun L =>
    ⟨downConstants, rfl, Real.exp (-1), Real.exp_pos _, Real.exp_le_one_iff.mpr (by norm_num),
      downBranchProducer_of_constants d Gamma L downConstants _ gammaLarge le_rfl⟩⟩

/-- **The Chapter 15 class statement from GAIN's caps statement**, through the
committed per-class assembly. -/
theorem section15ClassStatement_of_caps (d Gamma : ℕ)
    (gammaLarge : section15GammaThreshold d ≤ Gamma)
    (caps : Section15CapsGainStatement d Gamma) : Section15ClassStatement d Gamma :=
  section15AssemblyTarget d Gamma caps (downBranchStatement d Gamma gammaLarge)

end

end Boltzmann.Estimates.Section15QuantitativeTreeAssembly
