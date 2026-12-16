module

public import Boltzmann.HardSphere.Definition514FullAssociatedBottomDensityProduct
public import Boltzmann.HardSphere.Definition514AssociatedInitialLinkFactorProduct
public import Boltzmann.HardSphere.Definition514AssociatedTimeDomainFactorization
public import Boltzmann.Molecule.Definition73LiteralRealInputHistory

/-!
# The actual literal equation-(7.8) input across Definition-5.14 parts

Locked source: arXiv:2408.07818v3, Definition 3.1(2)--(3), equation (3.9),
Definition 5.14 and equation (7.8), with Definition 7.3 and Proposition 7.5,
printed pages 26, 33, 49 and 64--67.

The ORIGINAL existing real-time zero extension of the full literal input
equals the product of the EXISTING local zero-extended literal inputs,
evaluated under the same full associated coordinate chart, times the
explicit original cross-part initial-link product. Local initial-link
factors inherit the SAME original per-link boundary convention through
the actual inverse link maps; arbitrary admissible factors are not assumed
to agree. Independent normalized labels read the literal bottom phases.

The exact strict-domain equivalence handles all real clocks pointwise:
outside the original domain an actual local factor is zero. Every original
bottom end, including empty ends, occurs exactly once in the proved
minus-shift density product. Fullness is explicit only for the original;
local fullness and positive lowest layers are derived. Epsilon is any real.

Cross-part links are never dropped and their far values are not Boolean.
The printed MINUS shift is unchanged and no plus-sign identification,
physical prescription-indicator identity, unrestricted Delta statement or
Proposition 7.5 is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule Classical
open scoped BigOperators NNReal

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
    (M : Definition57ExactFAtRoot parameters ell Q) (Hprev : Finset ℕ)

attribute [local instance 100] Fintype.ofFinite

/-- The actual literal equation-(7.8) input factors into the actual local
literal inputs and the COMPLETE cross-part link remainder. This is exact
at every real associated input, including outside the nonnegative orthant. -/
theorem definition514LiteralEquation78Input_eq_components_mul_cross
    (hfull : M.1.data.IsFull) {d : ℕ}
    (sourceLabels : NormalizedLineLabeling M.1.data.incidence)
    (componentLabels : ∀ part : Option (Definition514SingleRoot M Hprev),
      NormalizedLineLabeling (definition514ComponentPart M Hprev part).data.incidence)
    (boundary : M.1.data.incidence.Link → InitialLinkBoundaryConvention)
    (epsilon : ℝ) (tau : PositiveLayerWidth) (fA : ApproximateOneParticleDensity d)
    (input : Definition73RealAssociatedVariables d M.1.data.incidence) :
    definition73RealTimeZeroExtension
        (definition73FullLiteralEquation78Input hfull
          (definition514AssociatedLowestLayersPositive M Hprev).1 sourceLabels tau fA
          (AdmissibleInitialLinkFactor.ofBoundary M.1.wellFormed sourceLabels
            epsilon boundary)) input =
      (∏ part : Option (Definition514SingleRoot M Hprev),
        definition73RealTimeZeroExtension
          (definition73FullLiteralEquation78Input
            (definition514ComponentPart_isFull M Hprev hfull part)
            ((definition514AssociatedLowestLayersPositive M Hprev).2 part)
            (componentLabels part) tau fA
            (AdmissibleInitialLinkFactor.ofBoundary
              (definition514ComponentPart M Hprev part).wellFormed
              (componentLabels part) epsilon
              (fun link => boundary (((definition514ActualComponentRestriction M Hprev part
                ).linkEquiv.symm link).1))))
          (definition514FullAssociatedMeasurableEquiv M Hprev hfull d input part)) *
        ∏ link : {link : M.1.data.incidence.Link //
          ¬ ∃ part : Option (Definition514SingleRoot M Hprev),
            M.1.data.InitialLinkInternalToMoleculeComponents
              (definition514ActualComponentSet M Hprev part) link},
          initialLinkSingleFactor M.1.wellFormed sourceLabels (boundary link.1) epsilon
            (definition73NormalizedBottomEndConfiguration
              M.1.wellFormed.lineEndWellFormed sourceLabels
              (definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input).1)
            link.1 := by
  let sourceState := definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv hfull input
  let localInput := definition514FullAssociatedMeasurableEquiv M Hprev hfull d input
  let localState (part : Option (Definition514SingleRoot M Hprev)) :=
    definition73FullRealAssociatedVariablesAllEdgeMeasurableEquiv
      (definition514ComponentPart_isFull M Hprev hfull part) (localInput part)
  let sourceInitial := AdmissibleInitialLinkFactor.ofBoundary (d := d)
    M.1.wellFormed sourceLabels epsilon boundary
  let localInitial (part : Option (Definition514SingleRoot M Hprev)) :=
    AdmissibleInitialLinkFactor.ofBoundary (d := d)
      (definition514ComponentPart M Hprev part).wellFormed
      (componentLabels part) epsilon
      (fun link => boundary (((definition514ActualComponentRestriction M Hprev part
        ).linkEquiv.symm link).1))
  let originalInput := definition73RealTimeZeroExtension
    (definition73FullLiteralEquation78Input hfull
      (definition514AssociatedLowestLayersPositive M Hprev).1 sourceLabels tau fA
      sourceInitial) input
  let componentInput (part : Option (Definition514SingleRoot M Hprev)) :=
    definition73RealTimeZeroExtension
      (definition73FullLiteralEquation78Input
        (definition514ComponentPart_isFull M Hprev hfull part)
        ((definition514AssociatedLowestLayersPositive M Hprev).2 part)
        (componentLabels part) tau fA (localInitial part)) (localInput part)
  let sourceWeight := definition73LiteralEquation78BottomWeight
    (definition514AssociatedLowestLayersPositive M Hprev).1 sourceLabels tau fA
    sourceInitial (definition73BottomEndPhaseRestriction sourceState.1)
  let localWeight (part : Option (Definition514SingleRoot M Hprev)) :=
    definition73LiteralEquation78BottomWeight
      ((definition514AssociatedLowestLayersPositive M Hprev).2 part)
      (componentLabels part) tau fA (localInitial part)
      (definition73BottomEndPhaseRestriction (localState part).1)
  let sourceLinks := initialLinkFactor M.1.wellFormed sourceLabels boundary epsilon
    (definition73NormalizedBottomEndConfiguration
      M.1.wellFormed.lineEndWellFormed sourceLabels sourceState.1)
  let localLinks (part : Option (Definition514SingleRoot M Hprev)) :=
    initialLinkFactor (definition514ComponentPart M Hprev part).wellFormed
      (componentLabels part)
      (fun link => boundary (((definition514ActualComponentRestriction M Hprev part
        ).linkEquiv.symm link).1)) epsilon
      (definition73NormalizedBottomEndConfiguration
        (definition514ComponentPart M Hprev part).wellFormed.lineEndWellFormed
        (componentLabels part) (localState part).1)
  let sourceDensity := ∏ endEdge : M.1.data.incidence.BottomEnd,
    |fA (definition73BottomEndStartTime
      (definition514AssociatedLowestLayersPositive M Hprev).1 tau endEdge)
      (associatedInputQMLiteralEquation78Phase
        (definition514AssociatedLowestLayersPositive M Hprev).1 tau sourceState.1 endEdge)|
  let localDensity (part : Option (Definition514SingleRoot M Hprev)) :=
    ∏ endEdge : (definition514ComponentPart M Hprev part).data.incidence.BottomEnd,
      |fA (definition73BottomEndStartTime
        ((definition514AssociatedLowestLayersPositive M Hprev).2 part) tau endEdge)
        (associatedInputQMLiteralEquation78Phase
          ((definition514AssociatedLowestLayersPositive M Hprev).2 part) tau
          (localState part).1 endEdge)|
  let cross := ∏ link : {link : M.1.data.incidence.Link //
      ¬ ∃ part : Option (Definition514SingleRoot M Hprev),
        M.1.data.InitialLinkInternalToMoleculeComponents
          (definition514ActualComponentSet M Hprev part) link},
    initialLinkSingleFactor M.1.wellFormed sourceLabels (boundary link.1) epsilon
      (definition73NormalizedBottomEndConfiguration
        M.1.wellFormed.lineEndWellFormed sourceLabels sourceState.1) link.1
  have stateReader (part : Option (Definition514SingleRoot M Hprev)) :
      localState part = (definition514ActualComponentRestriction M Hprev part
        ).pullbackAllEdgeRealAssociatedState sourceState :=
    (definition514FullAssociatedMeasurableEquiv_allEdge M Hprev hfull d input part).trans
      (definition514AssociatedStateMeasurableEquiv_apply M Hprev d sourceState part)
  have linkProduct : sourceLinks = (∏ part, localLinks part) * cross := by
    have result := definition514InitialLinkFactor_eq_components_mul_cross M Hprev
      sourceLabels componentLabels boundary epsilon sourceState
    simpa only [← stateReader] using result
  have densityProduct : sourceDensity = ∏ part, localDensity part :=
    definition514FullAssociatedBottomDensity_minus_prod M Hprev hfull tau fA input
  have weightProduct : sourceWeight = (∏ part, localWeight part) * cross := by
    change sourceLinks * sourceDensity =
      (∏ part, localLinks part * localDensity part) * cross
    rw [linkProduct, densityProduct, Finset.prod_mul_distrib]
    exact mul_right_comm _ _ _
  have originalReading : originalInput =
      if input.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau then
        sourceWeight else 0 :=
    definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight hfull
      (definition514AssociatedLowestLayersPositive M Hprev).1 sourceLabels tau fA
      sourceInitial input
  have localReading (part : Option (Definition514SingleRoot M Hprev)) :
      componentInput part =
        if (localInput part).2 ∈ definition73RealAssociatedTimeDomain
            (definition514ComponentPart M Hprev part).data.layers tau then
          localWeight part else 0 :=
    definition73RealTimeZeroExtension_literalEquation78_eq_bottomWeight
      (definition514ComponentPart_isFull M Hprev hfull part)
      ((definition514AssociatedLowestLayersPositive M Hprev).2 part)
      (componentLabels part) tau fA (localInitial part) (localInput part)
  have timeReader (part : Option (Definition514SingleRoot M Hprev)) :
      (localInput part).2 = fun atom =>
        input.2 ((definition514ActualComponentRestriction M Hprev part).atomEquiv.symm atom).1 := by
    funext atom
    exact definition514FullAssociatedMeasurableEquiv_time M Hprev hfull d input part atom
  have domains : input.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau ↔
      ∀ part, (localInput part).2 ∈ definition73RealAssociatedTimeDomain
        (definition514ComponentPart M Hprev part).data.layers tau := by
    simpa only [timeReader] using
      definition514RealAssociatedTimeDomain_iff_componentDomains M Hprev tau input.2
  change originalInput = (∏ part, componentInput part) * cross
  by_cases member : input.2 ∈ definition73RealAssociatedTimeDomain M.1.data.layers tau
  · rw [originalReading, ite_eq_left member, weightProduct]
    apply congrArg (fun value : ℝ => value * cross)
    apply Fintype.prod_congr
    intro part
    rw [localReading, ite_eq_left ((domains.mp member) part)]
  · have absent : ¬ ∀ part, (localInput part).2 ∈ definition73RealAssociatedTimeDomain
        (definition514ComponentPart M Hprev part).data.layers tau :=
      fun members => member (domains.mpr members)
    obtain ⟨part, notMember⟩ := not_forall.mp absent
    have localZero : componentInput part = 0 := by
      rw [localReading, ite_eq_right notMember]
    have productZero : (∏ part, componentInput part) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ part) localZero
    rw [originalReading, ite_eq_right member, productZero, zero_mul]

end

end Boltzmann.HardSphere
