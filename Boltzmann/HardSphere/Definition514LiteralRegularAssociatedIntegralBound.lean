module

public import Boltzmann.HardSphere.Definition514LiteralEquation78InputFactorization
public import Boltzmann.HardSphere.Definition514FullRegularAssociatedLIntegralProduct
public import Boltzmann.Molecule.Definition73LiteralRegularAssociatedIntegral

/-!
# A regular-only lower-integral bound for the actual literal input

Locked source: arXiv:2408.07818v3, equation (3.9), Definition 5.14,
Definition 7.3 and equation (7.8), printed pages 33, 49 and 64--67.

The EXISTING original full regular associated lower functional evaluated
at ofReal of its EXISTING literal equation-(7.8) real-time zero extension
is at most the product of the corresponding EXISTING component functionals.
The exact input identity retains every cross-part initial link; its genuine
real factor is bounded by one for 0 < epsilon <= 1, not declared equal to
one. Each local factor inherits the original boundary choice at its literal
decoded link. Independent normalized labels require no alignment premise.

Pointwise local nonnegativity follows from the actual absolute bottom
density and initial-link factors, including outside the real strict domain.
Measurability follows from the existing literal-input and zero-extension
APIs. Thus no integrability, finite-mass, AE-measurability, observable-split
or other analytic hypothesis is added. The actual full measure product and
literal Definition-7.3 epsilon factors give the final functional product.

Source fullness remains explicit, component fullness and positive lowest
layers are derived, and independent schedules/presentations, empty ends,
empty components, arbitrary real clocks and infinite lower integrals remain.
The printed MINUS sign is unchanged. This is a REGULAR-only measure bound,
not an unrestricted Delta identification, a physical prescription-indicator
factorization or Proposition 7.5.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule MeasureTheory Classical
open scoped BigOperators ENNReal NNReal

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

/-- The original EXISTING literal regular lower functional is bounded by
the actual component literal regular functionals for 0 < epsilon <= 1.
The cross-part link factor is bounded, not omitted from an equality. All
local measurability and nonnegativity needed in the proof are derived. -/
theorem definition514FullRegularAssociatedLIntegral_literalEquation78_le_components
    (sourceLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (boundary : M.1.data.incidence.Link → InitialLinkBoundaryConvention)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hepsilonOne : epsilon ≤ 1)
    (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d) :
    sourceSchedule.definition73FullRegularAssociatedLIntegral
      hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon
      (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull
          (definition514AssociatedLowestLayersPositive M Hprev).1 sourceLabels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary M.1.wellFormed sourceLabels
            epsilon boundary)) input)) ≤
      ∏ part : Option (Definition514SingleRoot M Hprev),
        (componentSchedules part).definition73FullRegularAssociatedLIntegral
          (definition514ComponentPart_isFull M Hprev hfull part)
          (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
          (componentPresentations part) epsilon
          (fun input => ENNReal.ofReal (definition73RealTimeZeroExtension
            (definition73FullLiteralEquation78Input
              (definition514ComponentPart_isFull M Hprev hfull part)
              ((definition514AssociatedLowestLayersPositive M Hprev).2 part)
              (componentLabels part) tau fA
              (AdmissibleInitialLinkFactor.ofBoundary
                (definition514ComponentPart M Hprev part).wellFormed
                (componentLabels part) epsilon
                (fun link => boundary (((definition514ActualComponentRestriction M Hprev part
                  ).linkEquiv.symm link).1)))) input)) := by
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
  let observable (part : Option (Definition514SingleRoot M Hprev)) :=
    fun input => ENNReal.ofReal (localInput part input)
  let chart := definition514FullAssociatedMeasurableEquiv M Hprev hfull d
  have localNonnegative (part : Option (Definition514SingleRoot M Hprev))
      (input : Definition73RealAssociatedVariables d
        (definition514ComponentPart M Hprev part).data.incidence) :
      0 ≤ localInput part input :=
    literalRealInput_nonnegative
      (definition514ComponentPart_isFull M Hprev hfull part)
      ((definition514AssociatedLowestLayersPositive M Hprev).2 part)
      (componentLabels part) tau fA (localInitial part) hepsilon input
  have localMeasurable (part : Option (Definition514SingleRoot M Hprev)) :
      Measurable (observable part) :=
    ENNReal.measurable_ofReal.comp (measurable_definition73RealTimeZeroExtension
      (measurable_definition73FullLiteralEquation78Input
        (definition514ComponentPart_isFull M Hprev hfull part)
        ((definition514AssociatedLowestLayersPositive M Hprev).2 part)
        (componentLabels part) tau fA (localInitial part)))
  have pointwise (input : Definition73RealAssociatedVariables d M.1.data.incidence) :
      ENNReal.ofReal (sourceInput input) ≤ ∏ part, observable part (chart input part) := by
    have productNonnegative : 0 ≤ ∏ part, localInput part (chart input part) :=
      Finset.prod_nonneg (fun part _ => localNonnegative part (chart input part))
    have crossBounds := definition514CrossPartInitialLinkFactor_mem_Ioc M Hprev
      sourceLabels boundary hepsilon hepsilonOne
      (definition73NormalizedBottomEndConfiguration
        M.1.wellFormed.lineEndWellFormed sourceLabels
        (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input).1)
    have realBound : sourceInput input ≤ ∏ part, localInput part (chart input part) := by
      have identity := definition514LiteralEquation78Input_eq_components_mul_cross M Hprev
        hfull sourceLabels componentLabels boundary epsilon tau fA input
      have bound := mul_le_mul_of_nonneg_left crossBounds.2 productNonnegative
      rw [mul_one] at bound
      exact identity.trans_le bound
    calc
      _ ≤ ENNReal.ofReal (∏ part, localInput part (chart input part)) :=
        ENNReal.ofReal_le_ofReal realBound
      _ = _ := ENNReal.ofReal_prod_of_nonneg
        (fun part _ => localNonnegative part (chart input part))
  change sourceSchedule.definition73FullRegularAssociatedLIntegral
      hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon
      (fun input => ENNReal.ofReal (sourceInput input)) ≤
    ∏ part, (componentSchedules part).definition73FullRegularAssociatedLIntegral
      (definition514ComponentPart_isFull M Hprev hfull part)
      (definition514ComponentPart M Hprev part).wellFormed.linePathWellFormed
      (componentPresentations part) epsilon (observable part)
  calc
    _ ≤ sourceSchedule.definition73FullRegularAssociatedLIntegral
        hfull M.1.wellFormed.linePathWellFormed sourcePresentations epsilon
        (fun input => ∏ part, observable part (chart input part)) := by
      unfold RawIncidence.Definition73AtomLinearization.definition73FullRegularAssociatedLIntegral
      exact mul_le_mul_right (lintegral_mono pointwise) _
    _ = _ := by
      have product := definition514FullRegularAssociatedLIntegral_prod M Hprev hfull
        sourceSchedule componentSchedules sourcePresentations componentPresentations hepsilon
        observable (fun part => (localMeasurable part).aemeasurable)
      have sameRootEnumeration :
          (Subtype.fintype fun root => M.1.data.layers.IsRootLine root ∧
            definition57ExactComponentOfLine M.1 root ∉
              definition514CanonicalResidualComponents M.1 Hprev) =
          Fintype.ofFinite (Definition514SingleRoot M Hprev) := Subsingleton.elim _ _
      rw [← sameRootEnumeration] at product
      exact product

end

end Boltzmann.HardSphere
