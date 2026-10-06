module

public import Boltzmann.HardSphere.Definition514SectionAmbientNormalization
public import Boltzmann.HardSphere.Definition514RealizedComponentRootRestriction
public import Boltzmann.HardSphere.Definition514LaterLayerOuterClassEquiv
public import Boltzmann.HardSphere.Definition514ConstructedAmbientOrbitEndpoint

/-!
# Genuine outer marked-class reindexing away from layer one

Remark 5.13 and (5.61), printed pp. 48 and 52--54, require averages before
descending class-varying weights. The original marked quotient is already
equivalent to independent class choices at ell != 1, with the actual
finite-assembly section as inverse. Its ambient is proved normalized.
Here these facts reindex the genuine existing ClassOrbitAverage into the
direct averages of those same actual ambients.

Under the existing pointwise Penrose compatibility at EVERY permutation,
the resulting summand is the product of the actual realized-component
averages. Their root coordinates are constructed from the SAME ambient
configuration: retained labels stay literal and each normalized single
root is evaluated at its displayed discarded root.

These are identities of totalized tsums, not claims of convergence. No
summability, pointwise Penrose law, normalized chosen component, separate
retained/single series factorization, first-layer correspondence, or full
equation (5.61) is inferred from the outer equivalence.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}

/-- The genuine original class average at the existing section factors
under the exact pointwise law, with component roots derived from `z`. -/
theorem definition514Equation561MarkedClassChoiceSection_classOrbitAverage_eq_prod
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := Q) penrose fA cumulant)
    (z : Definition514RootLabelConfiguration d Q)
    (compatible : Definition514Equation561ConstructedAmbientPenroseCompatibility penrose
      (definition514Equation561ActualPermutationRobustReconstruction
        (definition514Equation561IndependentRHSRealizationOf
          (definition514Equation561IndependentRHSOfClassChoice choice)))
      epsilon fA cumulant z
      (definition514Equation561RealizedComponentRootRestriction
        (definition514Equation561IndependentRHSRealizationOf
          (definition514Equation561IndependentRHSOfClassChoice choice)) z)) :
    definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
        equation515 epsilon fA cumulant integrable
        (definition514Equation561MarkedClassChoiceSection choice) z =
      ∏ part, definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizedMarkedComponent
          (definition514Equation561IndependentRHSRealizationOf
            (definition514Equation561IndependentRHSOfClassChoice choice)) part)
        epsilon fA cumulant
        (definition514Equation561RealizedComponentRootRestriction
          (definition514Equation561IndependentRHSRealizationOf
            (definition514Equation561IndependentRHSOfClassChoice choice)) z part) := by
  exact (congrFun
    (definition514Equation561MarkedClassChoiceSection_classOrbitAverage
      choice penrose equation515 epsilon fA cumulant integrable) z).trans
    (definition514Equation561ConstructedAmbientMarkedOrbitAverage_eq
      penrose epsilon fA cumulant z _ compatible)

/-- At ell != 1, the totalized sum on the original marked quotient equals
the totalized sum of direct orbit averages of the existing actual section.
This uses a genuine equivalence and makes no convergence assertion. -/
theorem definition514Equation561ClassOrbitAverage_tsum_eq_actualAmbient_of_layer_ne_one
    (hell : ell ≠ 1)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := Q) penrose fA cumulant)
    (z : Definition514RootLabelConfiguration d Q) :
    (∑' markedClass, definition514MarkedEquation542ClassOrbitAverage
      parameters ell Q penrose equation515 epsilon fA cumulant integrable markedClass z) =
      ∑' choice : Definition514Equation561IndependentClassChoice parameters ell Q,
        definition514MarkedEquation542OrbitAverage penrose
          (definition514Equation561ActualPermutationRobustReconstruction
            (definition514Equation561IndependentRHSRealizationOf
              (definition514Equation561IndependentRHSOfClassChoice choice))).ambient
          epsilon fA cumulant z := by
  let classWeight := fun markedClass => definition514MarkedEquation542ClassOrbitAverage
    parameters ell Q penrose equation515 epsilon fA cumulant integrable markedClass z
  calc
    _ = ∑' choice, classWeight
        ((definition514Equation561MarkedClassChoiceEquivOfLayerNeOne
          parameters ell Q hell).symm choice) :=
      ((definition514Equation561MarkedClassChoiceEquivOfLayerNeOne
        parameters ell Q hell).symm.tsum_eq classWeight).symm
    _ = _ := by
      apply tsum_congr
      intro choice
      rw [definition514Equation561MarkedClassChoiceEquivOfLayerNeOne_symm_apply]
      exact congrFun
        (definition514Equation561MarkedClassChoiceSection_classOrbitAverage
          choice penrose equation515 epsilon fA cumulant integrable) z

/-- The genuine original marked-class sum is reindexed into a sum of
actual component-average products, under the still explicit pointwise
compatibility for every independent choice. Component normalization and
analytic summability are not supplied by this identity. -/
theorem definition514Equation561ClassOrbitAverage_tsum_eq_prod_of_layer_ne_one
    (hell : ell ≠ 1)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := Q) penrose fA cumulant)
    (z : Definition514RootLabelConfiguration d Q)
    (compatible : ∀ choice : Definition514Equation561IndependentClassChoice parameters ell Q,
      Definition514Equation561ConstructedAmbientPenroseCompatibility penrose
        (definition514Equation561ActualPermutationRobustReconstruction
          (definition514Equation561IndependentRHSRealizationOf
            (definition514Equation561IndependentRHSOfClassChoice choice)))
        epsilon fA cumulant z
        (definition514Equation561RealizedComponentRootRestriction
          (definition514Equation561IndependentRHSRealizationOf
            (definition514Equation561IndependentRHSOfClassChoice choice)) z)) :
    (∑' markedClass, definition514MarkedEquation542ClassOrbitAverage
      parameters ell Q penrose equation515 epsilon fA cumulant integrable markedClass z) =
      ∑' choice : Definition514Equation561IndependentClassChoice parameters ell Q,
        ∏ part, definition514MarkedEquation542OrbitAverage penrose
          (definition514Equation561RealizedMarkedComponent
            (definition514Equation561IndependentRHSRealizationOf
              (definition514Equation561IndependentRHSOfClassChoice choice)) part)
          epsilon fA cumulant
          (definition514Equation561RealizedComponentRootRestriction
            (definition514Equation561IndependentRHSRealizationOf
              (definition514Equation561IndependentRHSOfClassChoice choice)) z part) := by
  refine (definition514Equation561ClassOrbitAverage_tsum_eq_actualAmbient_of_layer_ne_one
    hell penrose equation515 epsilon fA cumulant integrable z).trans ?_
  apply tsum_congr
  intro choice
  exact definition514Equation561ConstructedAmbientMarkedOrbitAverage_eq
    penrose epsilon fA cumulant z _ (compatible choice)

end

end Boltzmann.HardSphere
