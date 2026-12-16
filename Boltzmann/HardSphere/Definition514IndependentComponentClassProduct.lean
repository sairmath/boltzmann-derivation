module

public import Boltzmann.HardSphere.Definition514SingleClassMarkedEmbedding
public import Boltzmann.HardSphere.Definition514RealizedRetainedClassFiber
public import Boltzmann.HardSphere.Definition514RealizedComponentRootRestriction
public import Boltzmann.HardSphere.Definition514MarkedNormalizedOrbitAverage

/-!
# Independent-choice factors of the actual component class product

Remark 5.13 and Proposition 5.16, printed pp. 48 and 52--54, use genuine
class orbit averages, with the retained roots restricted from the ambient
configuration and each single root evaluated at its displayed label.
The finite product appearing in the actual component-class formula can
therefore be read entirely from the stored independent class choice.

Here the retained fixed-root quotient and its root configuration are
transported only along the realization's actual root-set equality. Its
uniform normalized-integrability proof is transported along that same
equality; no integrability on other root carriers is requested. Singles
use the original Definition-5.11 quotient with the empty marking. Their
configuration is constant at the corresponding original discarded root.

This is a quotient and coordinate identity for the actual finite product.
It does not assert invariance of a raw average, identify an operator with
a product, assume physical compatibility, or regroup an infinite sum.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Classical
open Definition514MarkedExactFAtRootIso
open scoped BigOperators

noncomputable section

variable {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}

private theorem classOrbitAverage_rootCast
    {sourceRoots targetRoots : Finset ℕ}
    (sameRoots : sourceRoots = targetRoots)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (sourceIntegrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := sourceRoots) penrose fA cumulant)
    (targetIntegrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := targetRoots) penrose fA cumulant)
    (sourceClass : Definition514MarkedExactFAtRootClass parameters ell sourceRoots)
    (z : Definition514RootLabelConfiguration d Q)
    (subset : targetRoots ⊆ Q) :
    definition514MarkedEquation542ClassOrbitAverage parameters ell sourceRoots
        penrose equation515 epsilon fA cumulant sourceIntegrable sourceClass
        (fun label => z ⟨label.1, subset (sameRoots ▸ label.2)⟩) =
      definition514MarkedEquation542ClassOrbitAverage parameters ell targetRoots
        penrose equation515 epsilon fA cumulant targetIntegrable
        (Eq.mp (congrArg (Definition514MarkedExactFAtRootClass parameters ell)
          sameRoots) sourceClass)
        (fun label => z ⟨label.1, subset label.2⟩) := by
  cases sameRoots
  rfl

/-- The finite product of actual component class averages is exactly the
retained fixed-root fiber weight times the product of the stored original
single-class weights, at the literal ambient-root restrictions. -/
theorem definition514Equation561IndependentComponentClassProduct
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (componentIntegrable : ∀ part : Definition514Equation561Component rhs.classChoice,
      Definition514MarkedNormalizedOrbitIntegrable
        (parameters := parameters)
        (Q := definition514Equation561RealizedComponentRootLabels realization part)
        penrose fA cumulant)
    (z : Definition514RootLabelConfiguration d Q) :
    let retainedIntegrable := Eq.mp
      (congrArg (fun roots => Definition514MarkedNormalizedOrbitIntegrable
        (parameters := parameters) (Q := roots) penrose fA cumulant)
        realization.retainedRootLabels_eq)
      (componentIntegrable none)
    (∏ part : Definition514Equation561Component rhs.classChoice,
      definition514MarkedEquation542ClassOrbitAverage parameters ell
        (definition514Equation561RealizedComponentRootLabels realization part)
        penrose equation515 epsilon fA cumulant (componentIntegrable part)
        (definition514MarkedExactFAtRootClass parameters ell
          (definition514Equation561RealizedComponentRootLabels realization part)
          (definition514Equation561RealizedMarkedComponent realization part))
        (definition514Equation561RealizedComponentRootRestriction realization z part)) =
      definition514MarkedEquation542ClassOrbitAverage parameters ell
        rhs.classChoice.retainedRootLabels
        penrose equation515 epsilon fA cumulant retainedIntegrable
        (definition514AnyRootMarkedExactFClassFiberEquiv parameters ell
          rhs.classChoice.retainedRootLabels
          ⟨rhs.classChoice.retainedClass, rhs.classChoice.retainedClass_rootLabels⟩)
        (fun label => z ⟨label.1, rhs.classChoice.retainedRootLabels_subset label.2⟩) *
      ∏ root : Definition514Equation561DiscardedRoot rhs.classChoice,
        definition514MarkedEquation542ClassOrbitAverage parameters ell (Finset.Icc 1 1)
          penrose equation515 epsilon fA cumulant (componentIntegrable (some root))
          (definition514SingleClassMarkedEmbedding parameters ell
            (rhs.classChoice.singleClasses root))
          (fun _ => z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩) := by
  let retainedIntegrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := rhs.classChoice.retainedRootLabels)
      penrose fA cumulant := Eq.mp
    (congrArg (fun roots => Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := roots) penrose fA cumulant)
      realization.retainedRootLabels_eq)
    (componentIntegrable none)
  dsimp only
  rw [Fintype.prod_option]
  apply congrArg₂ (fun first second : ℝ => first * second)
  · have transported := classOrbitAverage_rootCast realization.retainedRootLabels_eq
      penrose equation515 epsilon fA cumulant
      (componentIntegrable none) retainedIntegrable
      (definition514MarkedExactFAtRootClass parameters ell
        realization.retainedRepresentative.rootLabels
        realization.retainedRepresentative.marked)
      z rhs.classChoice.retainedRootLabels_subset
    refine transported.trans ?_
    exact congrArg
      (fun retainedClass => definition514MarkedEquation542ClassOrbitAverage
        parameters ell rhs.classChoice.retainedRootLabels penrose equation515
        epsilon fA cumulant retainedIntegrable retainedClass
        (fun label => z ⟨label.1, rhs.classChoice.retainedRootLabels_subset label.2⟩))
      (definition514Equation561RealizedRetainedComponent_markedClass realization)
  · apply Finset.prod_congr rfl
    intro root _
    exact congrArg
      (fun singleClass => definition514MarkedEquation542ClassOrbitAverage
        parameters ell (Finset.Icc 1 1) penrose equation515 epsilon fA cumulant
        (componentIntegrable (some root)) singleClass
        (fun _ => z ⟨root.1, (Finset.mem_sdiff.mp root.2).1⟩))
      (definition514Equation561RealizedSingleComponent_markedClass realization root)

end

end Boltzmann.HardSphere
