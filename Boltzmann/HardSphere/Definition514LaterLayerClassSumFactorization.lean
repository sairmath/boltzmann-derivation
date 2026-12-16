module

public import Boltzmann.HardSphere.Definition514IndependentClassChoiceFinite
public import Boltzmann.HardSphere.Definition514NormalizedOuterClassProduct
public import Boltzmann.HardSphere.Definition514IndependentComponentClassProduct

/-!
# Conditional later-layer separation of the original marked class sum

Proposition 5.16, printed pp. 52--54, (5.61)--(5.69), separates the retained
class at a literal root subset from one single class at each discarded root.
The existing later-layer equivalence, actual normalized-assembly class-weight
formula, and actual component-class readers give precisely those factors.
Finiteness of the original marked and independent-choice quotients supplies
summability and permits the two class-sum separations.

Integrability is required only on retained root sets H contained in Q and
on the single-root carrier [1,1]. Each actual retained representative's root
carrier is transported along its stored root equality; integrability on all
finite root sets is not added. The proof's auxiliary all-H scalar weight is
zero outside H contained in Q and is eliminated from the final identity.

The every-choice, every-permutation Penrose compatibility premise remains
exactly that of the existing normalized alternative assembly. It is not
proved by finite class algebra. The result is restricted to ell different
from 1, retains the original existential eligibility and factorial-normalized
class orbit weights, and does not claim Proposition 5.16 or the first-layer
class decomposition. No raw representative weight replaces a class average.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}

private theorem componentIntegrable_of_rootSubsets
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

/-- At ell different from 1, the original marked-class series is summable
and, under the unchanged physical compatibility premise, equals the sum of
retained fixed-root class averages times the independent single-class sums.
All root carriers, markings, factorials and external coordinates are the
existing ones; no extra convergence or all-root integrability is assumed. -/
theorem definition514Equation561ClassOrbitAverage_tsum_factorization_of_layer_ne_one
    (hell : ell ≠ 1)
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
    Summable (fun markedClass : Definition514MarkedExactFAtRootClass parameters ell Q =>
      definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
        equation515 epsilon fA cumulant (retainedIntegrable Q (fun _ member => member))
        markedClass z) ∧
      (∑' markedClass : Definition514MarkedExactFAtRootClass parameters ell Q,
        definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
          equation515 epsilon fA cumulant (retainedIntegrable Q (fun _ member => member))
          markedClass z) =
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
    componentIntegrable_of_rootSubsets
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
    refine (definition514Equation561ClassOrbitAverage_tsum_eq_prod_componentClassAverages_of_layer_ne_one
      hell penrose equation515 epsilon fA cumulant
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
