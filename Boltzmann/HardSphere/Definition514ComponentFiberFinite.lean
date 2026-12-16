module

public import Boltzmann.HardSphere.Definition514ComponentFlowFiberFactorization

/-!
# Ambient raw-fiber finiteness descends to the actual component flows

The exact configuration-family equivalence and the actual product-flow
conjugacy embed each component fiber into an ambient fiber. The other
component inputs are taken from the existing ambient base; their outputs
are their actual flow images. Thus neither surjectivity of a flow nor
nonemptiness of an arbitrary output fiber is assumed.

Summability of the ambient constant input 1 forces the chosen ambient fiber
to be finite. Consequently every actual component fiber is finite and its
raw transport series is summable for every real-valued local input. This
is a consequence of the stronger legacy raw-summability interface, not a
replacement for the paper-facing indicator-support injectivity condition.
The semantic restriction-closure and local well-definedness hypotheses
of the actual product-flow theorem remain unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal

noncomputable section

private theorem coordinateFiberFiniteOfConjugacy
    {Ambient : Type*} {Index : Type*} {Local : Index → Type*}
    (coordinate : Ambient ≃ ((i : Index) → Local i))
    (ambientFlow : Ambient → Ambient)
    (localFlow : (i : Index) → Local i → Local i)
    (conjugacy : ∀ z,
      coordinate (ambientFlow z) = fun i => localFlow i (coordinate z i))
    (fixedInput : (i : Index) → Local i)
    (ambientFinite : ∀ output, Finite {input // ambientFlow input = output})
    (selected : Index) (output : Local selected) :
    Finite {input // localFlow selected input = output} := by
  let target := coordinate.symm
    (Function.update (fun i => localFlow i (fixedInput i)) selected output)
  letI : Finite {input // ambientFlow input = target} := ambientFinite target
  let embed : {input // localFlow selected input = output} →
      {input // ambientFlow input = target} := fun input =>
    ⟨coordinate.symm (Function.update fixedInput selected input.1), by
      apply coordinate.injective
      rw [conjugacy]
      simp only [target, Equiv.apply_symm_apply]
      funext i
      by_cases hi : i = selected
      · subst i
        simpa only [Function.update_self] using input.2
      · simp [Function.update, hi]⟩
  apply Finite.of_injective embed
  intro first second equality
  apply Subtype.ext
  have values := congrArg
    (fun input : {input // ambientFlow input = target} =>
      coordinate input.1 selected) equality
  simpa only [embed, Equiv.apply_symm_apply, Function.update_self] using values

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

/-- Ambient summability for the constant input 1 makes every genuine local
component raw flow fiber finite. The actual realization family is the one
selected at the existing ambient base, with all restriction and uniqueness
hypotheses retained. -/
theorem definition514ComponentFlowFiber_finite_of_ambientConstantSummable
    (time : ℝ≥0)
    (ambientConstantSummable : ModifiedFlowFiberSummable ambientRealization time
      (fun _ => (1 : ℝ)))
    (part : Option (Definition514SingleRoot M Hprev))
    (output : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount) :
    Finite (ModifiedFlowPreimage
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part) time output) := by
  let coordinate := definition514ComponentConfigurationFamilyEquiv (d := d) M Hprev
    ambientLabels componentLabels
  let localFlow := fun currentPart => modifiedFlowMap
    (definition514ComponentRealizationFamily M Hprev context ambientLabels
      ambientRealization componentLabels base localContext
        (fun p => hclosure p base) currentPart) time
  apply coordinateFiberFiniteOfConjugacy coordinate
    (modifiedFlowMap ambientRealization time) localFlow
    (fun z => definition514ComponentProductFlowMap_conjugacy M Hprev context
      ambientLabels ambientRealization componentLabels base localContext
        hclosure hwellDefined time z)
    (coordinate base) _ part output
  intro ambientOutput
  apply Finite.of_summable_const (b := (1 : ℝ)) zero_lt_one
  exact ambientConstantSummable ambientOutput

/-- The same ambient constant-input hypothesis supplies universal raw
summability for the genuine local component realizations. No independently
chosen local transport realizations or extra local analytic assumptions are
introduced. -/
theorem definition514ComponentFlowFiberSummable_of_ambientConstantSummable
    (time : ℝ≥0)
    (ambientConstantSummable : ModifiedFlowFiberSummable ambientRealization time
      (fun _ => (1 : ℝ)))
    (part : Option (Definition514SingleRoot M Hprev))
    (f : Configuration d
      (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ) :
    ModifiedFlowFiberSummable
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part) time f := by
  intro output
  letI : Finite (ModifiedFlowPreimage
      (definition514ComponentRealizationFamily M Hprev context ambientLabels
        ambientRealization componentLabels base localContext
          (fun p => hclosure p base) part) time output) :=
    definition514ComponentFlowFiber_finite_of_ambientConstantSummable M Hprev
      context ambientLabels ambientRealization componentLabels base localContext
        hclosure hwellDefined time ambientConstantSummable part output
  exact summable_of_hasFiniteSupport (Set.toFinite _)

end

end Boltzmann.HardSphere
