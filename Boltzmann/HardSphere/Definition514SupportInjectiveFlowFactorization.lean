module

public import Boltzmann.HardSphere.Definition514InheritedInputFlowFactorization

/-!
# Component-flow factorization from support injectivity

the component flow-fiber product-sum theorem factors signed flow-fiber sums under finiteness of every complete local
fiber.  The paper-facing mechanism is weaker: the molecule indicator makes
each local summand vanish away from a support on which the modified flow is
injective.  This file proves the corresponding sparse finite-product theorem.

The generic result says that a finite dependent product of real-valued
functions, each having subsingleton support, is summable and its `tsum` is the
product of the coordinate `tsum`s.  It is then transported through the component flow-fiber factorization's
literal ambient/component flow-fiber equivalence.  No complete flow fiber is
assumed finite.

The component densities and their support-injectivity certificates remain
explicit.  They are not yet identified here with the exact molecule
indicators, inherited input factors, or Penrose operators.  Consequently the
last theorem is a conditional sparse transport factorization, not equation
(5.59), equation (5.60), or Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped NNReal BigOperators

noncomputable section

/-- A real-valued function whose nonzero support is subsingleton is summable,
even when its ambient index type is infinite. -/
theorem definition514SparseSummable
    {X : Type*} (f : X → ℝ)
    (hunique : ∀ first second, f first ≠ 0 → f second ≠ 0 → first = second) :
    Summable f := by
  apply summable_of_hasFiniteSupport
  apply Set.Subsingleton.finite
  intro first hfirst second hsecond
  exact hunique first second hfirst hsecond

/-- Coordinatewise subsingleton support makes the support of the dependent
product density subsingleton, hence summable. -/
theorem definition514PiSparseProductSummable
    {ι : Type*} [Fintype ι]
    {X : ι → Type*}
    (f : (i : ι) → X i → ℝ)
    (hunique : ∀ i first second,
      f i first ≠ 0 → f i second ≠ 0 → first = second) :
    Summable (fun input : (i : ι) → X i => ∏ i, f i (input i)) := by
  apply definition514SparseSummable
  intro first second hfirst hsecond
  funext i
  apply hunique i
  · intro hzero
    exact hfirst (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
  · intro hzero
    exact hsecond (Finset.prod_eq_zero (Finset.mem_univ i) hzero)

/-- A finite dependent product of sparse coordinate densities satisfies the
exact product formula for `tsum`, without finiteness of the coordinate types
or any infinite signed Fubini interchange. -/
theorem definition514PiSparseProductTsum
    {ι : Type*} [Fintype ι]
    {X : ι → Type*}
    (f : (i : ι) → X i → ℝ)
    (hunique : ∀ i first second,
      f i first ≠ 0 → f i second ≠ 0 → first = second) :
    (∑' input : (i : ι) → X i, ∏ i, f i (input i)) =
      ∏ i, ∑' input : X i, f i input := by
  classical
  by_cases hall : ∀ i, ∃ input, f i input ≠ 0
  · choose center hcenter using hall
    calc
      (∑' input : (i : ι) → X i, ∏ i, f i (input i)) =
          ∏ i, f i (center i) := by
        apply tsum_eq_single center
        intro other hne
        have hdiff : ∃ i, other i ≠ center i := by
          by_contra hsame
          push Not at hsame
          exact hne (funext hsame)
        obtain ⟨i, hi⟩ := hdiff
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        by_contra hnonzero
        exact hi (hunique i (other i) (center i) hnonzero (hcenter i))
      _ = ∏ i, ∑' input : X i, f i input := by
        apply Fintype.prod_congr
        intro i
        symm
        apply tsum_eq_single (center i)
        intro other hne
        by_contra hnonzero
        exact hne (hunique i other (center i) hnonzero (hcenter i))
  · push Not at hall
    obtain ⟨emptyCoordinate, hempty⟩ := hall
    have hglobal :
        (fun input : (i : ι) → X i => ∏ i, f i (input i)) =
          (fun _ => (0 : ℝ)) := by
      funext input
      exact Finset.prod_eq_zero (Finset.mem_univ emptyCoordinate)
        (hempty (input emptyCoordinate))
    rw [hglobal, tsum_zero]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ emptyCoordinate)
    simp only [hempty, tsum_zero]

/-- Injectivity of a flow on the nonzero support of a density makes that
density summable on every flow fiber. -/
theorem definition514FlowFiberDensitySummable_of_supportInjective
    {X : Type*}
    (flow : X → X) (density : X → ℝ)
    (hsupport : Set.InjOn flow {input | density input ≠ 0}) :
    Definition55FlowFiberSummable flow density := by
  intro output
  apply definition514SparseSummable
  intro first second hfirst hsecond
  apply Subtype.ext
  exact hsupport hfirst hsecond (first.2.trans second.2.symm)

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

/-- Support injectivity of each genuine local component flow makes the actual
ambient product density summable on every genuine ambient flow fiber. -/
theorem definition514AmbientProductDensityFlowFiberSummable_of_supportInjective
    (time : ℝ≥0)
    (density : (part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (hsupport : ∀ part, Set.InjOn
      (modifiedFlowMap
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part) time)
      {localZ | density part localZ ≠ 0}) :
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
  have hterm : ∀ part first second,
      term part first ≠ 0 → term part second ≠ 0 → first = second := by
    intro part first second hfirst hsecond
    apply Subtype.ext
    exact hsupport part hfirst hsecond (first.2.trans second.2.symm)
  have hpi : Summable
      (fun input : (part : Option (Definition514SingleRoot M Hprev)) → Fiber part =>
        ∏ part, term part (input part)) :=
    definition514PiSparseProductSummable term hterm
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

/-- The genuine ambient flow-fiber sum of a product of support-injective local
densities is the product of the genuine local flow-fiber sums. -/
theorem definition514AmbientFlowFiberProductTsum_of_supportInjective
    (time : ℝ≥0)
    (z : Configuration d M.1.data.incidence.lineCount)
    (density : (part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (hsupport : ∀ part, Set.InjOn
      (modifiedFlowMap
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part) time)
      {localZ | density part localZ ≠ 0}) :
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
  have hterm : ∀ part first second,
      term part first ≠ 0 → term part second ≠ 0 → first = second := by
    intro part first second hfirst hsecond
    apply Subtype.ext
    exact hsupport part hfirst hsecond (first.2.trans second.2.symm)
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
        (definition514PiSparseProductTsum term hterm)

/-- The existing signed ambient modified-flow operator factors into genuine
local operators under support injectivity, with no finite-whole-fiber premise. -/
theorem definition514AmbientProductFlowOperator_eq_prod_of_supportInjective
    (time : ℝ≥0)
    (density : (part : Option (Definition514SingleRoot M Hprev)) →
      Configuration d
        (definition514ComponentPart M Hprev part).data.incidence.lineCount → ℝ)
    (hsupport : ∀ part, Set.InjOn
      (modifiedFlowMap
        (definition514ComponentRealizationFamily M Hprev context ambientLabels
          ambientRealization componentLabels base localContext
            (fun p => hclosure p base) part) time)
      {localZ | density part localZ ≠ 0})
    (z : Configuration d M.1.data.incidence.lineCount) :
    modifiedFlowOperator ambientRealization time
        (fun input => ∏ part, density part
          (definition514ReadNormalizedComponentConfiguration M Hprev
            ambientLabels part (componentLabels part) input))
        (definition514AmbientProductDensityFlowFiberSummable_of_supportInjective
          M Hprev context ambientLabels ambientRealization componentLabels base
            localContext hclosure hwellDefined time density hsupport) z =
      ∏ part,
        modifiedFlowOperator
          (definition514ComponentRealizationFamily M Hprev context ambientLabels
            ambientRealization componentLabels base localContext
              (fun p => hclosure p base) part) time (density part)
          (definition514FlowFiberDensitySummable_of_supportInjective
            (modifiedFlowMap
              (definition514ComponentRealizationFamily M Hprev context
                ambientLabels ambientRealization componentLabels base
                  localContext (fun p => hclosure p base) part) time)
            (density part) (hsupport part))
          (definition514ComponentConfigurationFamilyEquiv M Hprev ambientLabels
            componentLabels z part) := by
  rw [modifiedFlowOperator_eq_tsum]
  simp_rw [modifiedFlowOperator_eq_tsum]
  exact definition514AmbientFlowFiberProductTsum_of_supportInjective M Hprev
    context ambientLabels ambientRealization componentLabels base localContext
      hclosure hwellDefined time z density hsupport

end

end Boltzmann.HardSphere
