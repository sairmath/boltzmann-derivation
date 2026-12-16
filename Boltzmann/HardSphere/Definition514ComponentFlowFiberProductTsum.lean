module

public import Boltzmann.HardSphere.Definition514ComponentFlowFiberFactorization

/-!
# Finite component-flow fiber sums factor as a product

the component flow-fiber factorization supplies the exact equivalence between an ambient flow fiber and the
dependent family of genuine component fibers.  This file proves the finite
fiber sum that may legitimately be transported across that equivalence: a
product density sums to the product of the local fiber sums.  Finiteness of
every displayed local fiber is an explicit premise, so no unproved signed
Fubini interchange is hidden in the statement.

The final result is also stated through the existing signed modified-flow
operators.  The component multipliers remain arbitrary functions on the
actual local configuration carriers.  Their identification with the paper's
initial-link factors and reduced cumulants is still separate, as are semantic
restriction closure, local well-definedness, and physical fiber finiteness.
Consequently this is an exact conditional transport-product theorem, not an
unconditional equation (5.59) or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

noncomputable section

/-- For finitely many coordinates with finite displayed fibers, the sum of a
product over the fiber family is the product of the individual sums. -/
theorem definition514PiFlowFiberProductTsum
    {ι : Type*} [Fintype ι]
    {X : ι → Type*}
    (flow : (i : ι) → X i → X i)
    (output : (i : ι) → X i)
    (density : (i : ι) → X i → ℝ)
    (hfinite : ∀ i, Finite (Definition55FlowPreimage (flow i) (output i))) :
    (∑' input : (i : ι) → Definition55FlowPreimage (flow i) (output i),
      ∏ i, density i (input i).1) =
      ∏ i, ∑' input : Definition55FlowPreimage (flow i) (output i),
        density i input.1 := by
  letI (i : ι) : Finite (Definition55FlowPreimage (flow i) (output i)) :=
    hfinite i
  letI (i : ι) : Fintype (Definition55FlowPreimage (flow i) (output i)) :=
    Fintype.ofFinite _
  calc
    (∑' input : (i : ι) → Definition55FlowPreimage (flow i) (output i),
      ∏ i, density i (input i).1) =
        ∑ input : (i : ι) →
          Definition55FlowPreimage (flow i) (output i),
          ∏ i, density i (input i).1 :=
      tsum_fintype _
    _ = ∏ i, ∑ input : Definition55FlowPreimage (flow i) (output i),
          density i input.1 :=
      (Fintype.prod_sum fun i
        (input : Definition55FlowPreimage (flow i) (output i)) =>
          density i input.1).symm
    _ = ∏ i, ∑' input : Definition55FlowPreimage (flow i) (output i),
          density i input.1 := by
      congr 1
      funext i
      exact (tsum_fintype _).symm

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    {d : ℕ} {epsilon : ℝ} {tau : ℝ≥0}
    (context : CMoleculePrescriptionContext d M.1.data epsilon tau)
    (ambientLabels : NormalizedLineLabeling M.1.data.incidence)
    (ambientRealization : ModifiedDynamicsRealization epsilon
      (moleculePrescribedGoverningProperty context ambientLabels))
    (componentLabels : (part : Option (Definition514SingleRoot M Hprev)) →
      NormalizedLineLabeling
        (definition514ComponentPart M Hprev part).data.incidence)
    (base : Configuration d M.1.data.incidence.lineCount)
    (localContext : (part : Option (Definition514SingleRoot M Hprev)) →
      CMoleculePrescriptionContext d
        (definition514ComponentPart M Hprev part).data epsilon tau)
    (hclosure : ∀ part z,
      Definition514ComponentReductionClosedUnderRestriction M Hprev context
        ambientLabels ambientRealization part (componentLabels part) z
          (localContext part))
    (hwellDefined : ∀ part localZ,
      ModifiedDynamicsWellDefinedAt epsilon
        (moleculePrescribedGoverningProperty (localContext part)
          (componentLabels part)) localZ)

include hwellDefined

/-- At one output, the genuine ambient flow-fiber sum of a product of actual
component densities is exactly the product of the genuine local fiber sums. -/
theorem definition514AmbientFlowFiberProductTsum
    (time : ℝ≥0)
    (z : Configuration d M.1.data.incidence.lineCount)
    (density : (part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (hfinite : ∀ part, Finite (ModifiedFlowPreimage
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part) time
      (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
        componentLabels z part))) :
    (∑' input : ModifiedFlowPreimage ambientRealization time z,
      ∏ part, density part
        (definition514ReadNormalizedComponentConfiguration M Hprev
          ambientLabels part (componentLabels part) input.1)) =
      ∏ part,
        ∑' input : ModifiedFlowPreimage
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part) time
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels z part),
          density part input.1 := by
  let reindex := definition514AmbientFlowPreimageEquivComponentFibers M Hprev
    context ambientLabels ambientRealization componentLabels base localContext
      (fun part => hclosure part base) hclosure hwellDefined time z
  calc
    (∑' input : ModifiedFlowPreimage ambientRealization time z,
      ∏ part, density part
        (definition514ReadNormalizedComponentConfiguration M Hprev
          ambientLabels part (componentLabels part) input.1)) =
        ∑' input : (part : Option (Definition514SingleRoot M Hprev)) →
          ModifiedFlowPreimage
            (definition514ComponentRealizationFamily M Hprev context
              ambientLabels ambientRealization componentLabels base localContext
                (fun p => hclosure p base) part) time
            (definition514ComponentConfigurationFamilyEquiv M Hprev
              ambientLabels componentLabels z part),
          ∏ part, density part (input part).1 := by
      simpa [reindex] using
        (reindex.tsum_eq (fun input => ∏ part, density part (input part).1))
    _ = ∏ part,
        ∑' input : ModifiedFlowPreimage
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part) time
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels z part),
          density part input.1 :=
      definition514PiFlowFiberProductTsum
        (fun part => modifiedFlowMap
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part) time)
        (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
          componentLabels z) density hfinite

/-- Explicit finiteness of every local fiber makes the ambient product density
summable on every genuine ambient flow fiber. -/
theorem definition514AmbientProductDensityFlowFiberSummable
    (time : ℝ≥0)
    (density : (part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (hfinite : ∀ part localOutput, Finite (ModifiedFlowPreimage
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part) time localOutput)) :
    ModifiedFlowFiberSummable ambientRealization time
      (fun input => ∏ part, density part
        (definition514ReadNormalizedComponentConfiguration M Hprev
          ambientLabels part (componentLabels part) input)) := by
  intro z
  let reindex := definition514AmbientFlowPreimageEquivComponentFibers M Hprev
    context ambientLabels ambientRealization componentLabels base localContext
      (fun part => hclosure part base) hclosure hwellDefined time z
  letI (part : Option (Definition514SingleRoot M Hprev)) :
      Finite (ModifiedFlowPreimage
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part) time
        (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
          componentLabels z part)) :=
    hfinite part _
  letI : Finite (ModifiedFlowPreimage ambientRealization time z) :=
    Finite.of_equiv
      ((part : Option (Definition514SingleRoot M Hprev)) →
        ModifiedFlowPreimage
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part) time
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels z part)) reindex.symm
  exact Summable.of_finite

/-- The existing signed ambient modified-flow operator on an actual product
density equals the product of the corresponding genuine local operators. -/
theorem definition514AmbientProductFlowOperator_eq_prod
    (time : ℝ≥0)
    (density : (part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (hfinite : ∀ part localOutput, Finite (ModifiedFlowPreimage
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part) time localOutput))
    (z : Configuration d M.1.data.incidence.lineCount) :
    modifiedFlowOperator ambientRealization time
        (fun input => ∏ part, density part
          (definition514ReadNormalizedComponentConfiguration M Hprev
            ambientLabels part (componentLabels part) input))
        (definition514AmbientProductDensityFlowFiberSummable M Hprev context
          ambientLabels ambientRealization componentLabels base localContext
            hclosure hwellDefined time density hfinite) z =
      ∏ part,
        modifiedFlowOperator
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part) time (density part)
          (fun localOutput => by
            letI : Finite (ModifiedFlowPreimage
              (definition514ComponentRealizationFamily M Hprev context
                ambientLabels ambientRealization componentLabels base
                  localContext (fun p => hclosure p base) part) time
              localOutput) := hfinite part localOutput
            exact Summable.of_finite)
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels z part) := by
  rw [modifiedFlowOperator_eq_tsum]
  simp_rw [modifiedFlowOperator_eq_tsum]
  exact definition514AmbientFlowFiberProductTsum M Hprev context ambientLabels
    ambientRealization componentLabels base localContext hclosure hwellDefined
      time z density (fun part => hfinite part _)

end

end Boltzmann.HardSphere
