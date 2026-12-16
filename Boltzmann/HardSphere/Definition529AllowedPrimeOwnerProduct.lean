module

public import Boltzmann.HardSphere.Definition529AllowedPrimeComponentOwnership

/-!
# The original allowed-prime multiplier as a product over actual owners

We partition the original equation-(5.29) `AL'(F)` index carrier by its
proved canonical Definition-5.14 owners. Every factor is unchanged, including
its neutral value outside either cluster event. Each owner product depends
only on its actual component's inherited particle subset of the SAME `[N]`.

The restricted multiplier is evaluated through the existing exact
restriction/merge maps, and arbitrary complementary coordinates are proved
irrelevant. No subset is replaced by a cardinality-only carrier, no owner
fiber is identified with `AL'` of a new local forest, and no truncated-order
factor or complete Penrose equation is asserted to split here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators

noncomputable section

namespace Definition510Equation529RetainedBoundary

variable {N ell s d : ℕ}
    {base : Definition55FullOneLayerCMolecule N ell} {s_le_N : s ≤ N}
    {Lambda : ℕ} {two_le_Lambda : 2 ≤ Lambda} {Gamma : ℕ}
    {F : Definition510SelectionForest base s_le_N Lambda}
    {epsilon : ℝ} {tau : PositiveLayerWidth}
    (realization : Definition510Equation529RetainedBoundary (d := d)
      base s_le_N Lambda two_le_Lambda Gamma F epsilon tau)
    (Hprev : Finset ℕ)

/-- Product of the original factors whose actual canonical owner is `part`.
The index is a literal fiber of the original selected-forest `AL'(F)`. -/
def allowedPrimeOwnerMultiplier
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    Definition51FullConfiguration d N → ℝ :=
  fun z0 =>
    ∏ index : {index : Definition510AllowedPrimeIndex
        base s_le_N Lambda two_le_Lambda F //
          realization.allowedPrimeComponentPart Hprev index = part},
      realization.retainedAllowedPrimeAmbientFactor index.1 z0

/-- Each whole owner product depends only on that actual component's
physical support. The owner equality is used factorwise, not inferred from
an aggregate product identity. -/
theorem allowedPrimeOwnerMultiplier_dependsOnly_component
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    Definition51FunctionDependsOnlyOn
      (realization.retainedComponentParticleSubset Hprev part)
      (realization.allowedPrimeOwnerMultiplier Hprev part) := by
  apply definition51FunctionDependsOnlyOn_fintypeProduct
  intro index
  have hlocal := realization.retainedAllowedPrimeAmbientFactor_dependsOnly_component
    Hprev index.1
  rw [index.2] at hlocal
  exact hlocal

/-- Exact finite-product decomposition of the COMPLETE original `AL'(F)`
multiplier, evaluated at one unchanged physical ambient configuration. -/
theorem allowedPrimeNoninteractionMultiplier_eq_ownerProduct
    (z0 : Definition51FullConfiguration d N) :
    realization.allowedPrimeNoninteractionMultiplier z0 =
      ∏ part : Option
          (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        realization.allowedPrimeOwnerMultiplier Hprev part z0 := by
  rw [← realization.retainedAllowedPrimeAmbientFactor_product_eq z0]
  have hproduct := (realization.allowedPrimeComponentFiberEquiv Hprev).prod_comp
    (fun index => realization.retainedAllowedPrimeAmbientFactor index z0)
  rw [Fintype.prod_sigma] at hproduct
  simpa only [allowedPrimeOwnerMultiplier,
    allowedPrimeComponentFiberEquiv_apply] using hproduct.symm

/-- The same actual owner multiplier on its inherited physical subset.
Zero extension is only a section of the exact restriction map; the next
theorem proves that every other complementary configuration gives the same
value. This is not a normalized replacement of the subset carrier. -/
def allowedPrimeOwnerPartialMultiplier
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev)) :
    Definition51PartialConfiguration d
      (realization.retainedComponentParticleSubset Hprev part) → ℝ :=
  fun z => realization.allowedPrimeOwnerMultiplier Hprev part
    (definition51MergeConfiguration
      (realization.retainedComponentParticleSubset Hprev part) z 0)

/-- Filling arbitrary complementary coordinates gives the original owner
product the same value as its exact partial-support multiplier. -/
theorem allowedPrimeOwnerMultiplier_merge_eq_partial
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (z : Definition51PartialConfiguration d
      (realization.retainedComponentParticleSubset Hprev part))
    (complement : Definition51ComplementConfiguration d
      (realization.retainedComponentParticleSubset Hprev part)) :
    realization.allowedPrimeOwnerMultiplier Hprev part
        (definition51MergeConfiguration
          (realization.retainedComponentParticleSubset Hprev part) z complement) =
      realization.allowedPrimeOwnerPartialMultiplier Hprev part z := by
  apply realization.allowedPrimeOwnerMultiplier_dependsOnly_component Hprev part
  exact (congrArg Prod.fst
    ((definition51SplitConfiguration
      (realization.retainedComponentParticleSubset Hprev part)).apply_symm_apply
        (z, complement))).trans
    (congrArg Prod.fst
      ((definition51SplitConfiguration
        (realization.retainedComponentParticleSubset Hprev part)).apply_symm_apply
          (z, 0))).symm

/-- Exact recovery of each original owner product by reading its own
physical coordinates from any ambient configuration. -/
theorem allowedPrimeOwnerPartialMultiplier_restrict
    (part : Option
      (Definition514SingleRoot realization.retainedExactFAtRoot Hprev))
    (z0 : Definition51FullConfiguration d N) :
    realization.allowedPrimeOwnerPartialMultiplier Hprev part
        (definition51RestrictConfiguration
          (realization.retainedComponentParticleSubset Hprev part) z0) =
      realization.allowedPrimeOwnerMultiplier Hprev part z0 := by
  apply realization.allowedPrimeOwnerMultiplier_dependsOnly_component Hprev part
  exact congrArg Prod.fst
    ((definition51SplitConfiguration
      (realization.retainedComponentParticleSubset Hprev part)).apply_symm_apply
        (definition51RestrictConfiguration
          (realization.retainedComponentParticleSubset Hprev part) z0, 0))

/-- The original complete allowed-prime multiplier is the product of the
actual owner-fiber multipliers evaluated at their literal restricted
physical coordinates. No local selected forest is supplied or inferred. -/
theorem allowedPrimeNoninteractionMultiplier_eq_partialOwnerProduct
    (z0 : Definition51FullConfiguration d N) :
    realization.allowedPrimeNoninteractionMultiplier z0 =
      ∏ part : Option
          (Definition514SingleRoot realization.retainedExactFAtRoot Hprev),
        realization.allowedPrimeOwnerPartialMultiplier Hprev part
          (definition51RestrictConfiguration
            (realization.retainedComponentParticleSubset Hprev part) z0) := by
  rw [realization.allowedPrimeNoninteractionMultiplier_eq_ownerProduct Hprev z0]
  apply Finset.prod_congr rfl
  intro part _
  exact (realization.allowedPrimeOwnerPartialMultiplier_restrict
    Hprev part z0).symm

end Definition510Equation529RetainedBoundary

end

end Boltzmann.HardSphere
