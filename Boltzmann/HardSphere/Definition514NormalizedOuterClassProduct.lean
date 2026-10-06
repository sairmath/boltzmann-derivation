module

public import Boltzmann.HardSphere.Definition514NormalizedAssemblyOrbitAverage
public import Boltzmann.HardSphere.Definition514NormalizedComponentClassAverage
public import Boltzmann.HardSphere.Definition514RealizedComponentRootRestriction
public import Boltzmann.HardSphere.Definition514ConstructedAmbientOrbitEndpoint
public import Boltzmann.HardSphere.Definition514LaterLayerOuterClassEquiv

/-!
# Actual normalized component class weights in the outer marked-class sum

For the class averages of Remark 5.13 and (5.61)--(5.67), printed pp. 48
and 52--54, an arbitrary chosen component raw average cannot be substituted
for its class weight. The actual same-RHS normalized replacement now gives
an isomorphic component in a proved normalized label set, and its assembled
marked class is exactly the existing section.

Under pointwise Penrose compatibility for THAT normalized actual assembly,
its genuine class average is therefore the product of the EXISTING class
averages of the original chosen components. Root coordinates all come from
one ambient configuration; the marking and factorials are retained.

At ell != 1, the already proved equivalence reindexes the original marked
class tsum into this sum of component-class-weight products. These are
totalized-tsum identities. They neither prove convergence nor regroup the
dependent independent-choice carrier into separate retained/single series.
The analytic integrability and every-permutation product law remain explicit;
no physical law is inferred from the isomorphisms or finite averages.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}

/-- The existing section weight is a product of genuine original component
class weights, using the actual normalized replacement in the pointwise
Penrose premise. Every component normalization has already been proved. -/
theorem definition514Equation561Section_classOrbitAverage_eq_prod_componentClassAverages
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := Q) penrose fA cumulant)
    (componentIntegrable : ∀ part,
      Definition514MarkedNormalizedOrbitIntegrable
        (parameters := parameters)
        (Q := definition514Equation561RealizedComponentRootLabels
          (definition514Equation561IndependentRHSRealizationOf
            (definition514Equation561IndependentRHSOfClassChoice choice)) part)
        penrose fA cumulant)
    (z : Definition514RootLabelConfiguration d Q)
    (compatible : Definition514Equation561ConstructedAmbientPenroseCompatibility penrose
      (definition514Equation561ActualPermutationRobustReconstruction
        (definition514Equation561NormalizedIndependentRHSRealization
          (definition514Equation561IndependentRHSRealizationOf
            (definition514Equation561IndependentRHSOfClassChoice choice))))
      epsilon fA cumulant z
      (definition514Equation561RealizedComponentRootRestriction
        (definition514Equation561IndependentRHSRealizationOf
          (definition514Equation561IndependentRHSOfClassChoice choice)) z)) :
    definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
        equation515 epsilon fA cumulant integrable
        (definition514Equation561MarkedClassChoiceSection choice) z =
      ∏ part, definition514MarkedEquation542ClassOrbitAverage parameters ell
        (definition514Equation561RealizedComponentRootLabels
          (definition514Equation561IndependentRHSRealizationOf
            (definition514Equation561IndependentRHSOfClassChoice choice)) part)
        penrose equation515 epsilon fA cumulant (componentIntegrable part)
        (definition514MarkedExactFAtRootClass parameters ell
          (definition514Equation561RealizedComponentRootLabels
            (definition514Equation561IndependentRHSRealizationOf
              (definition514Equation561IndependentRHSOfClassChoice choice)) part)
          (definition514Equation561RealizedMarkedComponent
            (definition514Equation561IndependentRHSRealizationOf
              (definition514Equation561IndependentRHSOfClassChoice choice)) part))
        (definition514Equation561RealizedComponentRootRestriction
          (definition514Equation561IndependentRHSRealizationOf
            (definition514Equation561IndependentRHSOfClassChoice choice)) z part) := by
  refine (congrFun
    (definition514Equation561MarkedClassChoiceSection_classOrbitAverage_normalizedAssembly
      choice penrose equation515 epsilon fA cumulant integrable) z).trans ?_
  refine (definition514Equation561ConstructedAmbientMarkedOrbitAverage_eq
    penrose epsilon fA cumulant z _ compatible).trans ?_
  apply Finset.prod_congr rfl
  intro part _
  exact (congrFun
    (definition514Equation561NormalizedComponent_classOrbitAverage
      (definition514Equation561IndependentRHSRealizationOf
        (definition514Equation561IndependentRHSOfClassChoice choice))
      part penrose equation515 epsilon fA cumulant (componentIntegrable part))
    (definition514Equation561RealizedComponentRootRestriction
      (definition514Equation561IndependentRHSRealizationOf
        (definition514Equation561IndependentRHSOfClassChoice choice)) z part)).symm

/-- The original marked-class tsum reindexes into products of existing
component-class averages at ell != 1. Convergence and separation of the
independent-choice sum are separate obligations. -/
theorem definition514Equation561ClassOrbitAverage_tsum_eq_prod_componentClassAverages_of_layer_ne_one
    (hell : ell ≠ 1)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := Q) penrose fA cumulant)
    (componentIntegrable : ∀ choice : Definition514Equation561IndependentClassChoice parameters ell Q,
      ∀ part, Definition514MarkedNormalizedOrbitIntegrable
        (parameters := parameters)
        (Q := definition514Equation561RealizedComponentRootLabels
          (definition514Equation561IndependentRHSRealizationOf
            (definition514Equation561IndependentRHSOfClassChoice choice)) part)
        penrose fA cumulant)
    (z : Definition514RootLabelConfiguration d Q)
    (compatible : ∀ choice : Definition514Equation561IndependentClassChoice parameters ell Q,
      Definition514Equation561ConstructedAmbientPenroseCompatibility penrose
        (definition514Equation561ActualPermutationRobustReconstruction
          (definition514Equation561NormalizedIndependentRHSRealization
            (definition514Equation561IndependentRHSRealizationOf
              (definition514Equation561IndependentRHSOfClassChoice choice))))
        epsilon fA cumulant z
        (definition514Equation561RealizedComponentRootRestriction
          (definition514Equation561IndependentRHSRealizationOf
            (definition514Equation561IndependentRHSOfClassChoice choice)) z)) :
    (∑' markedClass, definition514MarkedEquation542ClassOrbitAverage parameters ell Q
      penrose equation515 epsilon fA cumulant integrable markedClass z) =
      ∑' choice : Definition514Equation561IndependentClassChoice parameters ell Q,
        ∏ part, definition514MarkedEquation542ClassOrbitAverage parameters ell
          (definition514Equation561RealizedComponentRootLabels
            (definition514Equation561IndependentRHSRealizationOf
              (definition514Equation561IndependentRHSOfClassChoice choice)) part)
          penrose equation515 epsilon fA cumulant (componentIntegrable choice part)
          (definition514MarkedExactFAtRootClass parameters ell
            (definition514Equation561RealizedComponentRootLabels
              (definition514Equation561IndependentRHSRealizationOf
                (definition514Equation561IndependentRHSOfClassChoice choice)) part)
            (definition514Equation561RealizedMarkedComponent
              (definition514Equation561IndependentRHSRealizationOf
                (definition514Equation561IndependentRHSOfClassChoice choice)) part))
          (definition514Equation561RealizedComponentRootRestriction
            (definition514Equation561IndependentRHSRealizationOf
              (definition514Equation561IndependentRHSOfClassChoice choice)) z part) := by
  let weight := fun markedClass => definition514MarkedEquation542ClassOrbitAverage
    parameters ell Q penrose equation515 epsilon fA cumulant integrable markedClass z
  refine ((definition514Equation561MarkedClassChoiceEquivOfLayerNeOne
    parameters ell Q hell).symm.tsum_eq weight).symm.trans ?_
  apply tsum_congr
  intro choice
  rw [definition514Equation561MarkedClassChoiceEquivOfLayerNeOne_symm_apply]
  exact definition514Equation561Section_classOrbitAverage_eq_prod_componentClassAverages
    choice penrose equation515 epsilon fA cumulant integrable
    (componentIntegrable choice) z (compatible choice)

end

end Boltzmann.HardSphere
