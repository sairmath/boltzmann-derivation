module

public import Boltzmann.HardSphere.Definition514CoveredOuterClassEquiv
public import Boltzmann.HardSphere.Definition514LaterLayerClassSumFactorization

/-!
# Equation (5.61) on link-covered classes, at every layer

Locked source: Proposition 5.16, equations (5.61)-(5.69), printed pages
52-54; Proposition 5.18 and equations (5.70)-(5.72), printed page 54.

`definition514Equation561ClassOrbitAverage_tsum_factorization_of_layer_ne_one`
proves the weighted class separation of (5.61) for `ell` other than one.  Its
layer hypothesis is used in exactly one place: to know that the outer decoder
is injective, which at layer one is false for the full carrier.

`definition514Equation561CoveredMarkedClassChoiceEquiv` supplies the same
bijection at every layer, on the classes whose original initial links are
each internal to one canonical slot (not necessarily one connected
component). This file repeats the weighted chain over that restricted
carrier, so the layer hypothesis disappears. Proposition 5.18 motivates a
bridge from the actual physical expansion to this carrier; that bridge is
not proved here and cannot be inferred from the cumulant bound alone.

Away from layer one the coverage condition is vacuous, by
`definition514MarkedInitialLinksCoveredClass_of_layer_ne_one`, so this is an
extension of the existing result and not a weakening of it.

The remaining premises are exactly the ones the layer-restricted version
already had: integrability on retained root subsets of `Q` and on the
single-root carrier, and the per-choice pointwise Penrose compatibility.
Nothing here proves that compatibility, derives the coverage condition from
Proposition 5.18, or claims Proposition 5.16.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}

private theorem coveredComponentIntegrable_of_rootSubsets
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (retainedIntegrable : ∀ H : Finset ℕ, H ⊆ Q →
      Definition514MarkedNormalizedOrbitIntegrable
        (parameters := parameters) (Q := H) penrose fA cumulant)
    (singleIntegrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := Finset.Icc 1 1) penrose fA cumulant)
    (part : Definition514Equation561Component rhs.classChoice) :
    Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters)
      (Q := definition514Equation561RealizedComponentRootLabels realization part)
      penrose fA cumulant := by
  cases part with
  | none =>
      change Definition514MarkedNormalizedOrbitIntegrable
        (parameters := parameters) (Q := realization.retainedRepresentative.rootLabels)
        penrose fA cumulant
      exact (congrArg (fun roots : Finset ℕ =>
        Definition514MarkedNormalizedOrbitIntegrable
          (parameters := parameters) (Q := roots) penrose fA cumulant)
        realization.retainedRootLabels_eq).mpr
          (retainedIntegrable rhs.classChoice.retainedRootLabels
            rhs.classChoice.retainedRootLabels_subset)
  | some _root => exact singleIntegrable

/-- The covered class series equals the sum over independent choices of the
product of actual component class averages, at every layer.  The proof is the
layer-free reindexing along the covered equivalence. -/
theorem definition514Equation561CoveredClassOrbitAverage_tsum_eq_prod_componentClassAverages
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
    (∑' markedClass : Definition514CoveredMarkedExactFAtRootClass parameters ell Q,
      definition514MarkedEquation542ClassOrbitAverage parameters ell Q
        penrose equation515 epsilon fA cumulant integrable markedClass.1 z) =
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
  let weight := fun markedClass : Definition514CoveredMarkedExactFAtRootClass parameters ell Q =>
    definition514MarkedEquation542ClassOrbitAverage
      parameters ell Q penrose equation515 epsilon fA cumulant integrable markedClass.1 z
  refine ((definition514Equation561CoveredMarkedClassChoiceEquiv
    parameters ell Q).symm.tsum_eq weight).symm.trans ?_
  apply tsum_congr
  intro choice
  change definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
      equation515 epsilon fA cumulant integrable
      ((definition514Equation561CoveredMarkedClassChoiceEquiv
        parameters ell Q).symm choice).1 z = _
  rw [definition514Equation561CoveredMarkedClassChoiceEquiv_symm_apply]
  exact definition514Equation561Section_classOrbitAverage_eq_prod_componentClassAverages
    choice penrose equation515 epsilon fA cumulant integrable
    (componentIntegrable choice) z (compatible choice)

/-- **Equation (5.61) on link-covered classes, at every layer.**  The covered
marked-class series is summable and equals the sum over retained root subsets
of the retained fixed-root class series times the single-root class series at
each discarded root.  There is no layer hypothesis. -/
theorem definition514Equation561CoveredClassOrbitAverage_tsum_factorization
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (retainedIntegrable : ∀ H : Finset ℕ, H ⊆ Q →
      Definition514MarkedNormalizedOrbitIntegrable
        (parameters := parameters) (Q := H) penrose fA cumulant)
    (singleIntegrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := Finset.Icc 1 1) penrose fA cumulant)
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
    Summable (fun markedClass :
        Definition514CoveredMarkedExactFAtRootClass parameters ell Q =>
      definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
        equation515 epsilon fA cumulant (retainedIntegrable Q (fun _ member => member))
        markedClass.1 z) ∧
      (∑' markedClass :
          Definition514CoveredMarkedExactFAtRootClass parameters ell Q,
        definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
          equation515 epsilon fA cumulant (retainedIntegrable Q (fun _ member => member))
          markedClass.1 z) =
        ∑' H : {H : Finset ℕ // H ⊆ Q},
          (∑' retained :
              {retained : Definition514AnyRootMarkedExactFClass parameters ell //
                definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H.1 ∧
                  Definition514Equation561RetainedClassEligible parameters ell retained},
            definition514MarkedEquation542ClassOrbitAverage parameters ell H.1 penrose
              equation515 epsilon fA cumulant (retainedIntegrable H.1 H.2)
              (definition514AnyRootMarkedExactFClassFiberEquiv parameters ell H.1
                ⟨retained.1, retained.2.1⟩)
              (fun label => z ⟨label.1, H.2 label.2⟩)) *
            ∏ root : {root : ℕ // root ∈ Q \ H.1},
              ∑' single : Definition511T parameters ell,
                definition514MarkedEquation542ClassOrbitAverage parameters ell
                  (Finset.Icc 1 1) penrose equation515 epsilon fA cumulant singleIntegrable
                  (definition514SingleClassMarkedEmbedding parameters ell single)
                  (fun _ => z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩) := by
  let componentIntegrable := fun
      (choice : Definition514Equation561IndependentClassChoice parameters ell Q) =>
    coveredComponentIntegrable_of_rootSubsets
      (definition514Equation561IndependentRHSRealizationOf
        (definition514Equation561IndependentRHSOfClassChoice choice))
      penrose fA cumulant retainedIntegrable singleIntegrable
  let retainedWeight : ∀ H : Finset ℕ,
      {retained : Definition514AnyRootMarkedExactFClass parameters ell //
        definition514AnyRootMarkedExactFClassRootLabels parameters ell retained = H ∧
          Definition514Equation561RetainedClassEligible parameters ell retained} → ℝ :=
    fun H retained => if subset : H ⊆ Q then
      definition514MarkedEquation542ClassOrbitAverage parameters ell H penrose
        equation515 epsilon fA cumulant (retainedIntegrable H subset)
        (definition514AnyRootMarkedExactFClassFiberEquiv parameters ell H
          ⟨retained.1, retained.2.1⟩)
        (fun label => z ⟨label.1, subset label.2⟩)
    else 0
  let singleWeight : {root : ℕ // root ∈ Q} → Definition511T parameters ell → ℝ :=
    fun root single => definition514MarkedEquation542ClassOrbitAverage parameters ell
      (Finset.Icc 1 1) penrose equation515 epsilon fA cumulant singleIntegrable
      (definition514SingleClassMarkedEmbedding parameters ell single)
      (fun _ => z root)
  constructor
  · letI : Finite (Definition514MarkedExactFAtRootClass parameters ell Q) :=
      definition514MarkedExactFAtRootClass_finite
    exact Summable.of_finite
  · have separated := definition514Equation561IndependentClassChoice_tsum_factorization
      retainedWeight singleWeight
    refine (definition514Equation561CoveredClassOrbitAverage_tsum_eq_prod_componentClassAverages
      penrose equation515 epsilon fA cumulant
      (retainedIntegrable Q (fun _ member => member)) componentIntegrable z compatible).trans ?_
    refine (tsum_congr ?_).trans (separated.trans ?_)
    · intro choice
      have actualProduct := definition514Equation561IndependentComponentClassProduct
        (definition514Equation561IndependentRHSRealizationOf
          (definition514Equation561IndependentRHSOfClassChoice choice))
        penrose equation515 epsilon fA cumulant (componentIntegrable choice) z
      simp only [retainedWeight, singleWeight,
        dite_eq_left choice.retainedRootLabels_subset]
      exact actualProduct
    · apply tsum_congr
      intro H
      simp only [retainedWeight, singleWeight, dite_eq_left H.2]

end

end Boltzmann.HardSphere
