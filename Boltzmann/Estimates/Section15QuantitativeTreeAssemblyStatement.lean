module

public import Boltzmann.Estimates.Section15QuantitativeTreeCapsBridge
public import Boltzmann.Estimates.Section15QuantitativeTreeParticleLargeStatement

/-!
# Section 15 tree, file 12: the per-class assembly (statements)

Locked source: arXiv:2408.07818v3, printed page 178, proof of Proposition
6.3 assuming Proposition 15.1, both alternatives of (3.7):

> "We will assume `ρ(Mℓ) > Γ` in (3.7); otherwise `|Mℓ|p > Λℓ`, in which
> case we can argue similarly as below, and the powers of `τ^{Λℓ/10}` coming
> from time integration will provide enough gain, similar to the proof of
> (6.4)."

**One statement for every truncation class.**  `Section15ClassStatement`:
constants before `ε` (one case base before `L`; per `L` the constants and
`ε₀`); then for every actual class `M` with the literal Definition 3.20(4)
pair, the root cap `s ≤ Λℓ` (FRONT's `s ≤ A_L` gives it by
`rootCard_le_Lambda_of_le_terminal`), `NoTwoOvSegments` and GAIN's regular
link qualification, and the same-E provenance of its top whenever
`Γ < ρ(Mℓ)`, every aligned regular qualified input of `M° = removal M` has a
`Section15ClassOutput`:
* `recollision`: in the branch `Γ < ρ(Mℓ)`, the (15.2') `Section15Output` of
  the one selected whole sequence (DOWN or artificial roots, the selection of
  `section15Output_of_selection`);
* `particleLarge`: in the alternative `¬ Γ < ρ(Mℓ)` (so `Λℓ < |p(Mℓ)|`), the
  artificial-root `BranchOutput` with ledger at least `C13⁻¹(ρ' + κ) − 2(d−1)`
  and the size certificate `Λℓ < 2|M°| + s`.

**Consumers.**  Both outputs are read by HUB's ledger-generic truncation
class rate (the Section 9.2 rate for `F^{trc.err}`, through the whole
identity `RemovalWholeIdentity` of `M` and `M°`): the `recollision` output
with the (15.2') exponent, the `particleLarge` output with its lower bound and
the size certificate, whose deficit is paid by the time factor through
`ParticleLargeAbsorption`. FRONT's (3.20) class sum dispatches each class to
its constructor and supplies the root cap and the provenance.

**Named premises.**  `Section15CapsGainStatement` is GAIN's Proposition 9.7
for the Chapter 15 caps on its frozen record `section15Caps` (equal to the
tree's `artificialParameters` by `rfl`, `section15CapsProducer_of_section15Caps`),
in the quantifier order of `Section15CapsStatement`. `DownBranchStatement` is
cc's DOWN branch with its own constants, in the same quantifier order.
`Section15AssemblyTarget` says that these two premises give the class
statement; it is proved in `Section15QuantitativeTreeAssembly`.

Nonclaims: neither premise is proved here; nothing about the Section 9.2
rate, Proposition 6.3 or equation (3.20) is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates.Section15QuantitativeTreeAssembly

open Classical Boltzmann.Molecule Boltzmann.HardSphere
open Boltzmann.HardSphere.Proposition97Qualified
open Boltzmann.Estimates.Section15QuantitativeCount
open Boltzmann.Estimates.Section15QuantitativeTreeRemoval
open Boltzmann.Estimates.Section15QuantitativeTree

noncomputable section

/-! ## The two named premises -/

/-- **GAIN's Chapter 15 caps statement on its frozen `section15Caps`**: one
case base before `L`; per `L` constants and `ε₀ ∈ (0, 1]`; then Proposition
9.7 with explicit roots for every regular qualified member of
`section15Caps parameters ell` and every aligned input. -/
def Section15CapsGainStatement (d Gamma : ℕ) : Prop :=
  ∃ caseBase : ℝ, 1 ≤ caseBase ∧ ∀ L : ℕ,
    ∃ constants : Constants, constants.caseBase = caseBase ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        ∀ parameters : Proposition325Parameters,
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon < epsilonZero →
          ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ carrier : InitialGainMolecule,
            QualifiedMember (section15Caps parameters ell) .regular carrier →
            ∀ roots : ExplicitRoots carrier,
            ∀ input : QualifiedSourceInput carrier .regular d parameters.epsilon,
              ActualInputAligned parameters input → Nonempty (OutputAtRoots constants roots input)

/-- **cc's DOWN branch with its constants**: one case base before `L`; per
`L` constants and `ε₀ ∈ (0, 1]` for which `DownBranchProducer` holds. -/
def DownBranchStatement (d Gamma : ℕ) : Prop :=
  ∃ caseBase : ℝ, 1 ≤ caseBase ∧ ∀ L : ℕ,
    ∃ constants : Constants, constants.caseBase = caseBase ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        DownBranchProducer d Gamma L constants epsilonZero

/-! ## The per-class output -/

/-- **The per-class Chapter 15 output**, one constructor for each alternative
of (3.7), on the input of `M° = removal M`. -/
inductive Section15ClassOutput {d : ℕ} (constants : Constants)
    (parameters : Proposition325Parameters) (ell : PositiveCumulantLayerIndex parameters.L)
    (source : InitialGainMolecule)
    (input : QualifiedSourceInput (removal source) .regular d parameters.epsilon) : Type where
  /-- `Γ < ρ(Mℓ)`: the (15.2') output of the one selected whole sequence. -/
  | recollision (large : TopRecollisionLarge parameters.Gamma source)
      (output : Section15Output constants input)
  /-- `¬ Γ < ρ(Mℓ)`: the size certificate `Λℓ < 2|M°| + s` and the artificial-root
  output with ledger at least `C13⁻¹(ρ' + κ) − 2(d−1)`. -/
  | particleLarge (small : ¬ TopRecollisionLarge parameters.Gamma source)
      (size : parameters.Lambda ell.1 <
        2 * (removal source).molecule.data.incidence.atomCount +
          Proposition97Blueprint.rootCard source)
      (output : BranchOutput constants input
        (constants.cThirteen⁻¹ * ((truncationLowerRho (removal source) : ℝ) +
            (truncationTopKappa (removal source) : ℝ)) - 2 * ((d : ℝ) - 1)))

/-! ## The class statement and the assembly target -/

/-- **The Chapter 15 class statement**: constants before `ε`; then every
actual truncation class with the literal qualifications, the root cap, and
the same-E top provenance in the branch `Γ < ρ(Mℓ)`, and every aligned
regular qualified input of `M°`, have a `Section15ClassOutput`. -/
def Section15ClassStatement (d Gamma : ℕ) : Prop :=
  ∃ caseBase : ℝ, 1 ≤ caseBase ∧ ∀ L : ℕ,
    ∃ constants : Constants, constants.caseBase = caseBase ∧
      ∃ epsilonZero : ℝ, 0 < epsilonZero ∧ epsilonZero ≤ 1 ∧
        ∀ parameters : Proposition325Parameters,
          parameters.DimensionCompatible d → parameters.L = L → parameters.Gamma = Gamma →
          parameters.epsilon < epsilonZero →
          ∀ ell : PositiveCumulantLayerIndex parameters.L, ∀ source : InitialGainMolecule,
            TruncationQualified (parameters.fParameters ell) source →
            Proposition97Blueprint.rootCard source ≤ parameters.Lambda ell.1 →
            LinkQualified source →
            (TopRecollisionLarge parameters.Gamma source →
              Nonempty (TopCoreProvenance source d parameters.epsilon)) →
            ∀ input : QualifiedSourceInput (removal source) .regular d parameters.epsilon,
              ActualInputAligned parameters input →
              Nonempty (Section15ClassOutput constants parameters ell source input)

/-- **The assembly target**: GAIN's caps statement on `section15Caps` and cc's
DOWN branch with its constants give the class statement. -/
def Section15AssemblyTarget (d Gamma : ℕ) : Prop :=
  Section15CapsGainStatement d Gamma → DownBranchStatement d Gamma →
    Section15ClassStatement d Gamma

end

end Boltzmann.Estimates.Section15QuantitativeTreeAssembly
