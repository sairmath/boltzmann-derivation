module

public import Boltzmann.Basic.Definition16Sequences
public import Boltzmann.Estimates.Main
public import Boltzmann.Estimates.PageSixtyTwoCommonStepFourRate
public import Boltzmann.Molecule.CumulantFormula

/-!
# Legacy page-62 Step-4 terminal wrapper after combinatorics-owner migration

## Source map and preserved API

Proposition 6.2, equation (6.3), on printed page 61 supplies the nonempty
cumulant exponent and cardinality gain.  Step 4 on printed page 62 sums the
nonempty-subset terms under s <= |log epsilon|.  The existing terminal-
absorption wrapper below keeps its fully qualified name, signature, and proof
body unchanged.

The representation-independent binomial majorant now belongs uniquely to
PageSixtyTwoCommonStepFourRate and remains visible through this importing
legacy module under the same fully qualified name.  The left-hand sum retains
PaperLabelSubset, its nonempty filter, the PaperParticleLabel complement
subtype and Fintype cardinality, ENNReal.ofReal, and the exact real-rpow
exponent.

The supplied parameter record retains the full A_terminal_spec.  This wrapper
uses its direction from the literal paper range (s : Real) <= |log epsilon|
to the natural inequality s <= A_L; it neither identifies the cap with a real
number nor uses a successor approximation.  The terminal absorption remains
an explicit premise and is not manufactured from qualitative smallness.

The four lexical imports directly own the paper exponent,
legacy context, common combinatorial majorant, and paper-label/floor carriers.
This module constructs no context, hierarchy, epsilon threshold, rate
allocation, Formulae package, high-dimensional estimate, uniform-time
statement, or Theorem 1 conclusion.  It supplies no common-to-legacy map and
derives no termwise fact from an aggregate inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.Estimates

open Boltzmann.Molecule
open scoped BigOperators ENNReal NNReal

noncomputable section

/-- The strongest fixed-context paper-rate consequence once the missing
epsilon-smallness comparison is supplied as one scalar gate at the terminal
particle cap.  The hypothesis hslog is the literal range on printed page 62;
A_terminal_spec is its exact integer-cap bridge. -/
theorem stepFourNonemptySubsetSum_le_paperTheta_of_terminalAbsorption
    {d s : ℕ} {ctx : MainEstimateContext d}
    (hslog : (s : ℝ) ≤ |Real.log ctx.parameters.epsilon|)
    {massBound : ℝ≥0∞} (hmassBound : 1 ≤ massBound)
    (hterminalAbsorption :
      ENNReal.ofReal
          (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
        (massBound +
            ENNReal.ofReal
              (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
          ctx.parameters.A ctx.layerCount ≤
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ (paperThetaZero d / 2))) :
    (∑ H ∈ Finset.univ.filter
        (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
      ENNReal.ofReal
          (ctx.parameters.epsilon ^
            (mainEstimateBaseExponent d +
              (ctx.Cstar 14)⁻¹ * (H.1.card : ℝ))) *
        massBound ^ Fintype.card
          {label : PaperParticleLabel s // label.1 ∉ H.1}) ≤
      ENNReal.ofReal
        (ctx.parameters.epsilon ^ (paperThetaZero d / 2)) := by
  have hsA : s ≤ ctx.parameters.A ctx.layerCount :=
    (ctx.parameters.A_terminal_spec s).2 hslog
  have hbase :
      1 ≤ massBound +
        ENNReal.ofReal
          (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹) :=
    hmassBound.trans (le_add_right le_rfl)
  calc
    (∑ H ∈ Finset.univ.filter
        (fun H : PaperLabelSubset s ↦ H.1.Nonempty),
      ENNReal.ofReal
          (ctx.parameters.epsilon ^
            (mainEstimateBaseExponent d +
              (ctx.Cstar 14)⁻¹ * (H.1.card : ℝ))) *
        massBound ^ Fintype.card
          {label : PaperParticleLabel s // label.1 ∉ H.1}) ≤
        ENNReal.ofReal
            (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
          (massBound +
              ENNReal.ofReal
                (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^ s :=
      stepFourNonemptySubsetSum_le_binomial
        ctx.parameters.epsilon_positive massBound
    _ ≤ ENNReal.ofReal
            (ctx.parameters.epsilon ^ mainEstimateBaseExponent d) *
          (massBound +
              ENNReal.ofReal
                (ctx.parameters.epsilon ^ (ctx.Cstar 14)⁻¹)) ^
            ctx.parameters.A ctx.layerCount := by
      exact mul_le_mul' le_rfl
        (pow_le_pow_right' hbase hsA)
    _ ≤ ENNReal.ofReal
          (ctx.parameters.epsilon ^ (paperThetaZero d / 2)) :=
      hterminalAbsorption

end

end Boltzmann.Estimates

#print axioms Boltzmann.Estimates.stepFourNonemptySubsetSum_le_paperTheta_of_terminalAbsorption
