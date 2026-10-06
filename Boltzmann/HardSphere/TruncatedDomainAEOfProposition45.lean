module

public import Boltzmann.HardSphere.TruncatedDomainAE
public import Boltzmann.HardSphere.Proposition45

/-!
# The repaired Section-4.3 records from Proposition 4.5

Locked source: arXiv:2408.07818v3, Proposition 4.5(1) and 4.5(4), printed
page 35; Definition 4.6, printed pages 35-36; Definition 4.8, printed pages
37-38.

Proposition 4.5(1) says the E-dynamics and each layer's T-dynamics are well
defined for almost every initial configuration, and Proposition 4.5(4) says
the corresponding flows preserve the `L^1` integral.  On the total carriers
those statements could not inhabit `Definition48SectorDynamics`, because a
total realization does not exist.  On the repaired carriers they do: the
almost-everywhere well-definedness selects a certificate off a null set
(`ModifiedDynamicsAERealization.ofWellDefinedAE`), and with the `L^1`
preservation of the selected realizations the Definition-4.6 context and the
Definition-4.8 sector record are constructed outright.

This is the inhabitation half of "actual dynamics data".  Not claimed:
Proposition 4.5 itself, which is the Appendix-A input, and Proposition 4.7.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open ModifiedDynamicsAERealization
open scoped NNReal

noncomputable section

/-- The E-realization selected by Proposition 4.5(1). -/
def extendedDynamicsAERealizationOfWellDefined {d N : ℕ} {epsilon : ℝ}
    (h : ExtendedDynamicsWellDefinedAE d N epsilon) : ExtendedDynamicsAERealization d N epsilon :=
  ofWellDefinedAE h

/-- The T-realization selected by Proposition 4.5(1) for one truncation
context. -/
def definition43TruncatedDynamicsAERealizationOfWellDefined
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (reading : Definition43ClusterSizeReading)
    (context : Definition43TruncationContext d N epsilon tau Lambda Gamma)
    (h : Definition43TruncatedDynamicsWellDefinedAE reading context) :
    Definition43TruncatedDynamicsAERealization reading context :=
  ofWellDefinedAE h

/-- **Definition 4.6's context from Proposition 4.5(1).** -/
def Definition46AEContext.ofProposition45Part1
    {d N : ℕ} {epsilon : ℝ} {tau : ℝ≥0} {Lambda Gamma : ℕ}
    (truncation : SemanticallyCertifiedDefinition43TruncationContext d N epsilon tau Lambda Gamma)
    (part1 : Proposition45Part1Claim .particleLineCount truncation.toDefinition43TruncationContext) :
    Definition46AEContext d N epsilon tau Lambda Gamma where
  truncation := truncation
  extendedRealization := extendedDynamicsAERealizationOfWellDefined part1.1

/-- **Definition 4.8's sector record from Proposition 4.5(1) and 4.5(4).**
The inputs are: the certified truncation contexts of every layer, the
almost-everywhere well-definedness of the E-dynamics and of each layer's
T-dynamics, and the `L^1` preservation of the selected realizations. -/
def Definition48SectorAEDynamics.ofProposition45
    {d N : ℕ} {parameters : Definition48Parameters}
    (truncation : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      SemanticallyCertifiedDefinition43TruncationContext
        d N parameters.epsilon parameters.tau (parameters.Lambda ell) parameters.Gamma)
    (extendedWellDefined : ExtendedDynamicsWellDefinedAE d N parameters.epsilon)
    (truncatedWellDefined : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      Definition43TruncatedDynamicsWellDefinedAE .particleLineCount
        (truncation ell).toDefinition43TruncationContext)
    (extendedPreserves :
      (extendedDynamicsAERealizationOfWellDefined extendedWellDefined).PreservesL1Integral)
    (truncatedPreserves : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      (definition43TruncatedDynamicsAERealizationOfWellDefined .particleLineCount
        (truncation ell).toDefinition43TruncationContext
        (truncatedWellDefined ell)).PreservesL1Integral) :
    Definition48SectorAEDynamics d N parameters where
  extended := extendedDynamicsAERealizationOfWellDefined extendedWellDefined
  truncation := truncation
  truncated ell := definition43TruncatedDynamicsAERealizationOfWellDefined .particleLineCount
    (truncation ell).toDefinition43TruncationContext (truncatedWellDefined ell)
  extended_preserves_integral := extendedPreserves
  truncated_preserves_integral := truncatedPreserves

/-- The sector record built from Proposition 4.5 has the Proposition-4.5(1)
context of every layer. -/
theorem Definition48SectorAEDynamics.ofProposition45_domainContext
    {d N : ℕ} {parameters : Definition48Parameters}
    (truncation : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      SemanticallyCertifiedDefinition43TruncationContext
        d N parameters.epsilon parameters.tau (parameters.Lambda ell) parameters.Gamma)
    (extendedWellDefined : ExtendedDynamicsWellDefinedAE d N parameters.epsilon)
    (truncatedWellDefined : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      Definition43TruncatedDynamicsWellDefinedAE .particleLineCount
        (truncation ell).toDefinition43TruncationContext)
    (extendedPreserves :
      (extendedDynamicsAERealizationOfWellDefined extendedWellDefined).PreservesL1Integral)
    (truncatedPreserves : ∀ ell : Definition48PositiveLayerIndex parameters.L,
      (definition43TruncatedDynamicsAERealizationOfWellDefined .particleLineCount
        (truncation ell).toDefinition43TruncationContext
        (truncatedWellDefined ell)).PreservesL1Integral)
    (ell : Definition48PositiveLayerIndex parameters.L) :
    (Definition48SectorAEDynamics.ofProposition45 truncation extendedWellDefined
        truncatedWellDefined extendedPreserves truncatedPreserves).domainContext ell =
      Definition46AEContext.ofProposition45Part1 (truncation ell)
        ⟨extendedWellDefined, truncatedWellDefined ell⟩ :=
  rfl

end

end Boltzmann.HardSphere
