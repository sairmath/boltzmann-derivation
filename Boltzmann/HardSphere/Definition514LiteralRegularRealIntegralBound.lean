module

public import Boltzmann.HardSphere.Definition514LiteralEquation78InputFactorization
public import Boltzmann.HardSphere.Definition514FullRegularAssociatedIntegralProduct
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# Derived original L1 and real regular bound for the literal input

Locked source: arXiv:2408.07818v3, Definition 5.14 and Definition 7.3,
equations (7.6)--(7.8), in the explicitly full setting of Proposition 7.5,
printed pages 49 and 64--67.

Local integrability is required for the EXISTING actual component literal
MINUS inputs under their actual full regular measures. ORIGINAL literal
input integrability is DERIVED: its genuine cross-part factor gives a
nonnegative pointwise domination by the integrable component product for
0 < epsilon <= 1. Measurability and nonnegativity are also derived.

The EXISTING real regular functional is then bounded by the product of
the EXISTING component real regular functionals, with the exact literal
Definition-7.3 prefactors. No nonintegrable real integral is totalized,
no cross factor is declared equal to one, and no extra original-L1
hypothesis, positive-part observable or epsilon-exponent replacement is
introduced. All real clocks, empty ends and empty parts are retained.

Source fullness, local L1, positive epsilon at most one, independent
schedules/presentations and source-inherited boundary conventions remain
explicit. This is regular-only; no complete Delta, general fixed-end
integral, physical-prescription indicator identity or P7.5 is claimed.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory Classical
open scoped BigOperators NNReal

noncomputable section

private theorem literalRealInput_nonnegative
    {d : ℕ} {data : MoleculeData} {wellFormed : data.WellFormed} {epsilon : ℝ}
    (hfull : data.IsFull) (lowestLayerPositive : 1 ≤ data.layers.bounds.ellLo)
    (labels : NormalizedLineLabeling data.incidence)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (initialLinks : AdmissibleInitialLinkFactor (d := d) wellFormed labels epsilon)
    (hepsilon : 0 < epsilon)
    (input : Definition73RealAssociatedVariables d data.incidence) :
    0 ≤ definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input hfull lowestLayerPositive
        labels tau fA initialLinks) input := by
  rw [definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight]
  split_ifs
  · exact definition73LiteralEquation78BottomWeight_nonneg
      lowestLayerPositive labels tau fA initialLinks hepsilon _
  · exact le_rfl

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)
    (hfull : M.1.data.IsFull) {d : ℕ}
    (sourceSchedule : M.1.data.incidence.Definition73AtomLinearization)
    (componentSchedules : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomLinearization)
    (sourcePresentations : M.1.data.incidence.Definition73AtomBranchPresentationFamily)
    (componentPresentations : ∀ part : Option (Definition514SingleRoot M Hprev),
      (definition514ComponentPart M Hprev part).data.incidence.Definition73AtomBranchPresentationFamily)

attribute [local instance 100] Fintype.ofFinite

/-- Local L1 derives ORIGINAL L1 and the actual real regular input bound.
Every functional and measure is the existing literal one. -/
theorem definition514FullRegularAssociatedIntegral_literalEquation78_integrable_and_le_components
    (sourceLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (boundary : M.1.data.incidence.Link → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (hintegrable : ∀ part : Option (Definition514SingleRoot M Hprev),
      Integrable (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input
              (definition514ComponentPart_isFull M Hprev hfull part)
              ((definition514AssociatedLowestLayersPositive M Hprev).2 part)
              (componentLabels part) tau fA
              (AdmissibleInitialLinkFactor.ofBoundary
                (definition514ComponentPart M Hprev part).wellFormed
                (componentLabels part) epsilon
                (fun link => boundary (((definition514ActualComponentRestriction M Hprev part
                  ).linkEquiv.symm link).1)))))
        ((componentSchedules part).definition73FullRegularAssociatedMeasure
          (definition514ComponentPart_isFull M Hprev hfull part)
          (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
          (componentPresentations part) epsilon)) :
    Integrable (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull
          (definition514AssociatedLowestLayersPositive M Hprev).1 sourceLabels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary M.1.wellFormed sourceLabels
            epsilon boundary)))
      (sourceSchedule.definition73FullRegularAssociatedMeasure
        hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon) ∧
    sourceSchedule.definition73FullRegularAssociatedIntegral
      hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon
      (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull
          (definition514AssociatedLowestLayersPositive M Hprev).1 sourceLabels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary M.1.wellFormed sourceLabels
            epsilon boundary))) ≤
      ∏ part : Option (Definition514SingleRoot M Hprev),
        (componentSchedules part).definition73FullRegularAssociatedIntegral
          (definition514ComponentPart_isFull M Hprev hfull part)
          (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
          (componentPresentations part) epsilon
          (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input
              (definition514ComponentPart_isFull M Hprev hfull part)
              ((definition514AssociatedLowestLayersPositive M Hprev).2 part)
              (componentLabels part) tau fA
              (AdmissibleInitialLinkFactor.ofBoundary
                (definition514ComponentPart M Hprev part).wellFormed
                (componentLabels part) epsilon
                (fun link => boundary (((definition514ActualComponentRestriction M Hprev part
                  ).linkEquiv.symm link).1))))) := by
  let sourceInitial := AdmissibleInitialLinkFactor.ofBoundary (d := d)
    M.1.wellFormed sourceLabels epsilon boundary
  let localInitial (part : Option (Definition514SingleRoot M Hprev)) :=
    AdmissibleInitialLinkFactor.ofBoundary (d := d)
      (definition514ComponentPart M Hprev part).wellFormed
      (componentLabels part) epsilon
      (fun link => boundary (((definition514ActualComponentRestriction M Hprev part
        ).linkEquiv.symm link).1))
  let sourceInput := definition73RealTimeZeroExtension
    (definition73FullLiteralEquation78Input hfull
      (definition514AssociatedLowestLayersPositive M Hprev).1 sourceLabels tau fA sourceInitial)
  let localInput (part : Option (Definition514SingleRoot M Hprev)) :=
    definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input
        (definition514ComponentPart_isFull M Hprev hfull part)
        ((definition514AssociatedLowestLayersPositive M Hprev).2 part)
        (componentLabels part) tau fA (localInitial part))
  let chart := definition514FullAssociatedMeasurableEquiv M Hprev hfull d
  let sourceMeasure := sourceSchedule.definition73FullRegularAssociatedMeasure
        (d := d) hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon
  have sourceNonnegative (input : Definition73RealAssociatedVariables d M.1.data.incidence) :
      0 ≤ sourceInput input :=
    literalRealInput_nonnegative hfull
      (definition514AssociatedLowestLayersPositive M Hprev).1 sourceLabels tau fA
      sourceInitial hepsilon input
  have localNonnegative (part : Option (Definition514SingleRoot M Hprev))
      (input : Definition73RealAssociatedVariables d
        (definition514ComponentPart M Hprev part).data.incidence) :
      0 ≤ localInput part input :=
    literalRealInput_nonnegative
      (definition514ComponentPart_isFull M Hprev hfull part)
      ((definition514AssociatedLowestLayersPositive M Hprev).2 part)
      (componentLabels part) tau fA (localInitial part) hepsilon input
  have sourceMeasurable : Measurable sourceInput :=
    measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullLiteralEquation78Input hfull
        (definition514AssociatedLowestLayersPositive M Hprev).1 sourceLabels tau fA sourceInitial)
  have pointwise (input : Definition73RealAssociatedVariables d M.1.data.incidence) :
      sourceInput input ≤ ∏ part, localInput part (chart input part) := by
    have productNonnegative : 0 ≤ ∏ part, localInput part (chart input part) :=
      Finset.prod_nonneg (fun part _ => localNonnegative part (chart input part))
    have crossBounds := definition514CrossPartInitialLinkFactor_mem_Ioc M Hprev
      sourceLabels boundary hepsilon hepsilonOne
      (definition73NormalizedBottomEndConfiguration
        M.1.wellFormed.lineEndWellFormed sourceLabels
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input).1)
    have identity := definition514LiteralEquation78Input_eq_components_mul_cross M Hprev
      hfull sourceLabels componentLabels boundary epsilon tau fA input
    have bound := mul_le_mul_of_nonneg_left crossBounds.2 productNonnegative
    rw [mul_one] at bound
    exact identity.trans_le bound
  have productIntegrable : Integrable
      (fun input => ∏ part, localInput part (chart input part)) sourceMeasure := by
    have result :
        Integrable (fun input => ∏ part, localInput part (chart input part)) sourceMeasure ∧
        (∫ input, ∏ part, localInput part (chart input part) ∂sourceMeasure) =
          ∏ part, ∫ input, localInput part input ∂((componentSchedules part).definition73FullRegularAssociatedMeasure
          (definition514ComponentPart_isFull M Hprev hfull part)
          (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
          (componentPresentations part) epsilon) := by
      have product := definition514FullRegularAssociatedMeasure_integrable_and_integral_prod
        M Hprev hfull sourceSchedule componentSchedules sourcePresentations
        componentPresentations epsilon localInput hintegrable
      have sameRootEnumeration :
          (Subtype.fintype fun root => M.1.data.layers.IsRootLine root ∧
            definition57ExactComponentOfLine M.1 root ∉
              definition514CanonicalResidualComponents M.1 Hprev) =
          Fintype.ofFinite (Definition514SingleRoot M Hprev) := Subsingleton.elim _ _
      rw [← sameRootEnumeration] at product
      exact product
    exact result.1
  have sourceIntegrable : Integrable sourceInput sourceMeasure :=
    productIntegrable.mono_nonneg sourceMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall sourceNonnegative) (Filter.Eventually.of_forall pointwise)
  refine ⟨sourceIntegrable, ?_⟩
  change sourceSchedule.definition73FullRegularAssociatedIntegral
      hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon sourceInput ≤
    ∏ part, (componentSchedules part).definition73FullRegularAssociatedIntegral
      (definition514ComponentPart_isFull M Hprev hfull part)
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon (localInput part)
  calc
    _ ≤ sourceSchedule.definition73FullRegularAssociatedIntegral
        hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => ∏ part, localInput part (chart input part)) := by
      unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedIntegral
      exact mul_le_mul_of_nonneg_left
        (integral_mono sourceIntegrable productIntegrable pointwise)
        (le_of_lt (zpow_pos hepsilon _))
    _ = _ := by
      have product := definition514FullRegularAssociatedIntegral_prod M Hprev hfull
        sourceSchedule componentSchedules sourcePresentations componentPresentations hepsilon
        localInput hintegrable
      have sameRootEnumeration :
          (Subtype.fintype fun root => M.1.data.layers.IsRootLine root ∧
            definition57ExactComponentOfLine M.1 root ∉
              definition514CanonicalResidualComponents M.1 Hprev) =
          Fintype.ofFinite (Definition514SingleRoot M Hprev) := Subsingleton.elim _ _
      rw [← sameRootEnumeration] at product
      exact product

end

end Boltzmann.HardSphere
