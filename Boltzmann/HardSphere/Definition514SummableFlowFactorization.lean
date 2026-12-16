module

public import Boltzmann.HardSphere.Definition514AmbientReductionIndicatorFactorization

/-!
# Signed component-flow factorization from coordinatewise summability

the component flow-fiber product-sum theorem obtains the finite-component product formula from finiteness of every
complete displayed flow fiber, while the support-injective flow factorization replaces that condition by
injectivity on the nonzero support.  Neither strengthening is needed for real
series: summability of each coordinate series already gives absolute
summability, and finite iteration of the two-series product theorem is valid.

This file proves that finite dependent-product theorem and transports it
through the component flow-fiber factorization's literal equivalence between the ambient flow fiber and the
family of genuine component fibers.  The resulting signed ambient operator
factorization assumes only coordinatewise local flow-fiber summability.

Semantic restriction closure, pointwise local well-definedness, and the
coordinatewise summability itself remain explicit.  The component densities
are still arbitrary.  Thus these results remove a separate analytic
hypothesis from the Definition-5.14 route, but they do not prove equation
(5.59), equation (5.60), or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

noncomputable section

universe u v

private theorem definition514PiSummableProductCore
    {ι : Type u} [Fintype ι]
    {X : ι → Type v}
    (f : (i : ι) → X i → ℝ)
    (hsummable : ∀ i, Summable (f i)) :
    Summable (fun input : (i : ι) → X i => ∏ i, f i (input i)) ∧
      (∑' input : (i : ι) → X i, ∏ i, f i (input i)) =
        ∏ i, ∑' input : X i, f i input := by
  classical
  let P : ∀ (index : Type u) [Fintype index], Prop :=
    fun index _ => ∀ (Y : index → Type v)
      (g : (i : index) → Y i → ℝ),
      (∀ i, Summable (g i)) →
        Summable (fun input : (i : index) → Y i => ∏ i, g i (input i)) ∧
          (∑' input : (i : index) → Y i, ∏ i, g i (input i)) =
            ∏ i, ∑' input : Y i, g i input
  refine (Fintype.induction_empty_option (P := P) ?_ ?_ ?_ ι) X f hsummable
  · intro α β _instβ e hα
    letI : Fintype α := Fintype.ofEquiv β e.symm
    intro Y g hg
    let reindex : ((a : α) → Y (e a)) ≃ ((b : β) → Y b) :=
      Equiv.piCongrLeft Y e
    let sourceDensity : ((a : α) → Y (e a)) → ℝ :=
      fun input => ∏ a, g (e a) (input a)
    let targetDensity : ((b : β) → Y b) → ℝ :=
      fun input => ∏ b, g b (input b)
    have hsource := hα (fun a => Y (e a)) (fun a => g (e a))
      (fun a => hg (e a))
    have hcomp : targetDensity ∘ reindex = sourceDensity := by
      funext input
      change (∏ b, g b ((reindex input) b)) = ∏ a, g (e a) (input a)
      symm
      apply Fintype.prod_equiv e
      intro a
      simp [reindex]
    constructor
    · apply reindex.summable_iff.mp
      rw [hcomp]
      exact hsource.1
    · calc
        (∑' input : (b : β) → Y b, ∏ b, g b (input b)) =
            ∑' input : (a : α) → Y (e a), targetDensity (reindex input) := by
              symm
              exact reindex.tsum_eq targetDensity
        _ = ∑' input : (a : α) → Y (e a), sourceDensity input := by
              change tsum (targetDensity ∘ reindex) = tsum sourceDensity
              exact congrArg tsum hcomp
        _ = ∏ a, ∑' input : Y (e a), g (e a) input := hsource.2
        _ = ∏ b, ∑' input : Y b, g b input := by
          apply Fintype.prod_equiv e
          intro a
          rfl
  · intro Y _g _hg
    let center : (i : PEmpty) → Y i := fun i => i.elim
    have hs : Summable (fun _input : (i : PEmpty) → Y i => (1 : ℝ)) := by
      apply summable_of_hasFiniteSupport
      apply Set.Subsingleton.finite
      intro first _ second _
      funext i
      exact i.elim
    constructor
    · simpa using hs
    · have hsum : (∑' _input : (i : PEmpty) → Y i, (1 : ℝ)) = 1 := by
        apply tsum_eq_single center
        intro other hne
        exfalso
        apply hne
        funext i
        exact i.elim
      simpa only [Fintype.prod_empty] using hsum
  · intro α _instα hα Y g hg
    let tail : ((a : α) → Y (some a)) → ℝ :=
      fun input => ∏ a, g (some a) (input a)
    have htail := hα (fun a => Y (some a)) (fun a => g (some a))
      (fun a => hg (some a))
    have hheadAbs : Summable (fun x : Y none => ‖g none x‖) := by
      simpa [Real.norm_eq_abs] using (hg none).abs
    have htailAbs :
        Summable (fun input : (a : α) → Y (some a) => ‖tail input‖) := by
      simpa [Real.norm_eq_abs] using htail.1.abs
    let reindex : ((i : Option α) → Y i) ≃
        Y none × ((a : α) → Y (some a)) :=
      Equiv.piOptionEquivProd
    constructor
    · apply reindex.symm.summable_iff.mp
      simpa [Function.comp_def, reindex, tail, Fintype.prod_option] using
        (summable_mul_of_summable_norm hheadAbs htailAbs)
    · calc
        (∑' input : (i : Option α) → Y i, ∏ i, g i (input i)) =
            ∑' input : Y none × ((a : α) → Y (some a)),
              g none input.1 * tail input.2 := by
                symm
                simpa [reindex, tail, Fintype.prod_option] using
                  (reindex.symm.tsum_eq
                    (fun input : (i : Option α) → Y i => ∏ i, g i (input i)))
        _ = (∑' input : Y none, g none input) *
            ∑' input : (a : α) → Y (some a), tail input := by
              exact (tsum_mul_tsum_of_summable_norm hheadAbs htailAbs).symm
        _ = (∑' input : Y none, g none input) *
            ∏ a, ∑' input : Y (some a), g (some a) input := by
              rw [htail.2]
        _ = ∏ i, ∑' input : Y i, g i input := by
          rw [Fintype.prod_option]

/-- A finite dependent product of summable real series is summable.  No
finiteness or sparse-support condition on the coordinate types is required. -/
theorem definition514PiSummableProduct
    {ι : Type u} [Fintype ι]
    {X : ι → Type v}
    (f : (i : ι) → X i → ℝ)
    (hsummable : ∀ i, Summable (f i)) :
    Summable (fun input : (i : ι) → X i => ∏ i, f i (input i)) :=
  (definition514PiSummableProductCore f hsummable).1

/-- The `tsum` of a finite dependent product of summable real series is the
product of the coordinate `tsum`s. -/
theorem definition514PiSummableProductTsum
    {ι : Type u} [Fintype ι]
    {X : ι → Type v}
    (f : (i : ι) → X i → ℝ)
    (hsummable : ∀ i, Summable (f i)) :
    (∑' input : (i : ι) → X i, ∏ i, f i (input i)) =
      ∏ i, ∑' input : X i, f i input :=
  (definition514PiSummableProductCore f hsummable).2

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

/-- Coordinatewise summability on every genuine local flow fiber makes the
actual ambient product density summable on every genuine ambient flow fiber. -/
theorem definition514AmbientProductDensityFlowFiberSummable_of_componentSummable
    (time : ℝ≥0)
    (density : (part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (hsummable : ∀ part localOutput,
      Summable (fun input : ModifiedFlowPreimage
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part) time localOutput =>
          density part input.1)) :
    ModifiedFlowFiberSummable ambientRealization time
      (fun input => ∏ part, density part
        (definition514ReadNormalizedComponentConfiguration M Hprev
          ambientLabels part (componentLabels part) input)) := by
  intro z
  let reindex := definition514AmbientFlowPreimageEquivComponentFibers M Hprev
    context ambientLabels ambientRealization componentLabels base localContext
      (fun part => hclosure part base) hclosure hwellDefined time z
  let Fiber : Option (Definition514SingleRoot M Hprev) → Type :=
    fun part =>
      ModifiedFlowPreimage
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part) time
        (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
          componentLabels z part)
  let term : (part : Option (Definition514SingleRoot M Hprev)) →
      Fiber part → ℝ := fun part input => density part input.1
  have hpi : Summable
      (fun input : (part : Option (Definition514SingleRoot M Hprev)) → Fiber part =>
        ∏ part, term part (input part)) :=
    definition514PiSummableProduct term (fun part => hsummable part _)
  have hambient := reindex.summable_iff.mpr hpi
  refine hambient.congr ?_
  intro input
  change (∏ part, density part ((reindex input) part).1) =
    ∏ part, density part
      (definition514ReadNormalizedComponentConfiguration M Hprev ambientLabels
        part (componentLabels part) input.1)
  apply Fintype.prod_congr
  intro part
  rw [definition514AmbientFlowPreimageEquivComponentFibers_apply_val]

/-- At one ambient output, coordinatewise local flow-fiber summability gives
the exact signed product formula after the literal the component flow-fiber factorization fiber reindexing. -/
theorem definition514AmbientFlowFiberProductTsum_of_componentSummable
    (time : ℝ≥0)
    (z : Configuration d M.1.data.incidence.lineCount)
    (density : (part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (hsummable : ∀ part localOutput,
      Summable (fun input : ModifiedFlowPreimage
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part) time localOutput =>
          density part input.1)) :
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
  let Fiber : Option (Definition514SingleRoot M Hprev) → Type :=
    fun part =>
      ModifiedFlowPreimage
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part) time
        (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
          componentLabels z part)
  let term : (part : Option (Definition514SingleRoot M Hprev)) →
      Fiber part → ℝ := fun part input => density part input.1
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
          density part input.1 := by
      simpa [Fiber, term] using
        (definition514PiSummableProductTsum term
          (fun part => hsummable part _))

/-- The existing signed ambient modified-flow operator on an actual product
density equals the product of genuine local operators assuming only
coordinatewise local flow-fiber summability. -/
theorem definition514AmbientProductFlowOperator_eq_prod_of_componentSummable
    (time : ℝ≥0)
    (density : (part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (hsummable : ∀ part localOutput,
      Summable (fun input : ModifiedFlowPreimage
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part) time localOutput =>
          density part input.1))
    (z : Configuration d M.1.data.incidence.lineCount) :
    modifiedFlowOperator ambientRealization time
        (fun input => ∏ part, density part
          (definition514ReadNormalizedComponentConfiguration M Hprev
            ambientLabels part (componentLabels part) input))
        (definition514AmbientProductDensityFlowFiberSummable_of_componentSummable
          M Hprev context ambientLabels ambientRealization componentLabels base
            localContext hclosure hwellDefined time density hsummable) z =
      ∏ part,
        modifiedFlowOperator
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part) time (density part)
          (hsummable part)
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels z part) := by
  rw [modifiedFlowOperator_eq_tsum]
  simp_rw [modifiedFlowOperator_eq_tsum]
  exact definition514AmbientFlowFiberProductTsum_of_componentSummable M Hprev
    context ambientLabels ambientRealization componentLabels base localContext
      hclosure hwellDefined time z density hsummable

end

end Boltzmann.HardSphere
