module

public import Boltzmann.HardSphere.Definition514NormalizedIndependentRHSRealization

/-!
# Class weights of the genuinely normalized independent components

Remark 5.13 and the component averages in (5.65)--(5.67), printed pp. 48
and 53--54, normalize a complete label set before taking a class average.
The same-RHS replacement actually constructs such a normalized component
and a genuine marked isomorphism from the original chosen component.

Here the EXISTING class average of the original component class equals
the direct orbit average of that constructed normalized component. Both
normalization conditions are proved by their constructions. The analytic
premise is only the existing uniform normalized-orbit integrability at
the component's literal root carrier; no integrability of an unrelated
old raw representative is assumed. The retained marking, root coordinates,
epsilon weight and factorial remain unchanged. No old raw-average
invariance, Penrose product law or separated class-series identity follows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

noncomputable section

variable {parameters : Definition57Parameters} {ell d : ℕ} {Q : Finset ℕ}

/-- The original component's quotient weight is the direct orbit average
of its actual normalized same-RHS replacement, not of an arbitrary old
raw representative. This applies to retained and single components alike. -/
theorem definition514Equation561NormalizedComponent_classOrbitAverage
    {rhs : Definition514Equation561IndependentRHS parameters ell Q}
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters)
      (Q := definition514Equation561RealizedComponentRootLabels realization part)
      penrose fA cumulant) :
    definition514MarkedEquation542ClassOrbitAverage parameters ell
        (definition514Equation561RealizedComponentRootLabels realization part)
        penrose equation515 epsilon fA cumulant integrable
        (definition514MarkedExactFAtRootClass parameters ell
          (definition514Equation561RealizedComponentRootLabels realization part)
          (definition514Equation561RealizedMarkedComponent realization part)) =
      definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561RealizedMarkedComponent
          (definition514Equation561NormalizedIndependentRHSRealization realization) part)
        epsilon fA cumulant := by
  let original := definition514Equation561RealizedMarkedComponent realization part
  rw [definition514MarkedEquation542ClassOrbitAverage_mk]
  funext z
  exact (definition514MarkedEquation542OrbitAverage_eq_of_normalized_iso
    ((definition514QNormalizationMarkedIso original).symm.trans
      (definition514Equation561NormalizedIndependentRHSRealization_componentIso
        realization part))
    (definition514QNormalizedMarkedExactFAtRoot_isNormalized original)
    (definition514Equation561NormalizedIndependentRHSRealization_isNormalized
      realization part)
    equation515 epsilon fA cumulant (integrable original) z).symm

end

end Boltzmann.HardSphere
