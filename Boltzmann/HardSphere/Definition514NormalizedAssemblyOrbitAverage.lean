module

public import Boltzmann.HardSphere.Definition514RealizationIndependentAssemblyClass
public import Boltzmann.HardSphere.Definition514MarkedNormalizedOrbitAverage

/-!
# The section average on its actual normalized alternative assembly

Remark 5.13, printed p. 48, fixes the complete particle-label set before
forming the finite nonroot-label average. The allocation in Proposition
5.16, printed pp. 52--54, (5.61)--(5.69), likewise fixes the ambient label
set separately from the representatives chosen for the components.

Every realization of the existing canonical RHS recovers that same exact
ambient nonroot interval. Its actual nonroot line count follows from the
cardinality of that interval, and its exact root labels complete the
normalization proof. This does not require normalized component inputs.

The alternative with normalized component representatives is one such
actual realization. Its marked class is the existing section, so the
section class average equals the direct finite orbit average of this
alternative ambient. Equation (5.15), coherent cumulants, and uniform
normalized-orbit integrability remain explicit. No old raw component
average is identified with its normalized class average here; no product,
outer-sum rearrangement, convergence, or unrestricted (5.61) claim follows.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- Any realization of the actual canonical RHS has a normalized ambient.
The complete label set and its actual nonroot count are derived from the
existing reconstruction, not supplied as representative assumptions. -/
theorem definition514Equation561CanonicalRHSAssembly_ambient_isNormalized
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (realization : Definition514Equation561IndependentRHSRealization
      (definition514Equation561IndependentRHSOfClassChoice choice)) :
    Definition514QNormalizedLabelSet
      (definition514Equation561ActualPermutationRobustReconstruction realization).ambient := by
  let rhs := definition514Equation561IndependentRHSOfClassChoice choice
  let reconstructed := definition514Equation561ActualPermutationRobustReconstruction realization
  let ambient := reconstructed.ambient
  have nonrootLabels : ambient.molecule.1.labels.nonrootLabelSet
      ambient.molecule.1.data.layers = rhs.ambientNonrootLabels :=
    reconstructed.ambientNonrootLabels_eq
  have canonical : rhs.ambientNonrootLabels =
      definition514CanonicalNonrootLabelSet Q rhs.totalNonrootCount :=
    definition514Equation561IndependentRHSOfClassChoice_canonicalNonrootCarrier choice
  have count : ambient.molecule.1.data.layers.nonrootLineNumber =
      rhs.totalNonrootCount := by
    calc
      _ = (ambient.molecule.1.labels.nonrootLabelSet
          ambient.molecule.1.data.layers).card :=
        (ambient.molecule.1.labels.card_nonrootLabelSet
          ambient.molecule.1.data.layers).symm
      _ = rhs.ambientNonrootLabels.card := congrArg Finset.card nonrootLabels
      _ = rhs.totalNonrootCount := by
        rw [canonical, definition514CanonicalNonrootLabelSet_card]
  change ambient.molecule.1.labels.labelSet =
    Q ∪ definition514CanonicalNonrootLabelSet Q
      ambient.molecule.1.data.layers.nonrootLineNumber
  calc
    _ = ambient.molecule.1.labels.rootLabelSet ambient.molecule.1.data.layers ∪
        ambient.molecule.1.labels.nonrootLabelSet ambient.molecule.1.data.layers :=
      (ambient.molecule.1.labels.rootLabelSet_union_nonrootLabelSet
        ambient.molecule.1.data.layers).symm
    _ = Q ∪ definition514CanonicalNonrootLabelSet Q rhs.totalNonrootCount := by
      rw [definition57ExactFAtRoot_rootLabelSet_eq ambient.molecule,
        nonrootLabels, canonical]
    _ = Q ∪ definition514CanonicalNonrootLabelSet Q
        ambient.molecule.1.data.layers.nonrootLineNumber := by rw [count]

/-- On an already normalized marked representative, the descended class
average equals its direct finite orbit average. The available integrability
is used on its actual normalization, in the correct isomorphism direction. -/
theorem definition514MarkedEquation542ClassOrbitAverage_eq_of_isNormalized
    {d : ℕ}
    (marked : Definition514MarkedExactFAtRoot parameters ell Q)
    (normalized : Definition514QNormalizedLabelSet marked)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := Q) penrose fA cumulant) :
    definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
        equation515 epsilon fA cumulant integrable
        (definition514MarkedExactFAtRootClass parameters ell Q marked) =
      definition514MarkedEquation542OrbitAverage penrose marked epsilon fA cumulant := by
  rw [definition514MarkedEquation542ClassOrbitAverage_mk]
  funext z
  exact (definition514MarkedEquation542OrbitAverage_eq_of_normalized_iso
    (definition514QNormalizationMarkedIso marked).symm
    (definition514QNormalizedMarkedExactFAtRoot_isNormalized marked)
    normalized equation515 epsilon fA cumulant (integrable marked) z).symm

/-- The existing section's class average is the raw finite orbit average
of the actual alternative assembly with normalized component representatives.
Its own ambient normalization is proved above, not added as a hypothesis. -/
theorem definition514Equation561MarkedClassChoiceSection_classOrbitAverage_normalizedAssembly
    {d : ℕ}
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q)
    (penrose : Definition57CarrierExactPenroseFamily d ell)
    (equation515 : Definition57Equation515CarrierExact d ell penrose)
    (epsilon : ℝ) (fA : Boltzmann.PhasePoint d → ℝ)
    (cumulant : Definition514RelabelingCoherentCumulant d)
    (integrable : Definition514MarkedNormalizedOrbitIntegrable
      (parameters := parameters) (Q := Q) penrose fA cumulant) :
    definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
        equation515 epsilon fA cumulant integrable
        (definition514Equation561MarkedClassChoiceSection choice) =
      definition514MarkedEquation542OrbitAverage penrose
        (definition514Equation561ActualPermutationRobustReconstruction
          (definition514Equation561NormalizedIndependentRHSRealization
            (definition514Equation561IndependentRHSRealizationOf
              (definition514Equation561IndependentRHSOfClassChoice choice)))).ambient
        epsilon fA cumulant := by
  let realization := definition514Equation561NormalizedIndependentRHSRealization
    (definition514Equation561IndependentRHSRealizationOf
      (definition514Equation561IndependentRHSOfClassChoice choice))
  let ambient :=
    (definition514Equation561ActualPermutationRobustReconstruction realization).ambient
  have normalized : Definition514QNormalizedLabelSet ambient :=
    definition514Equation561CanonicalRHSAssembly_ambient_isNormalized choice realization
  have sameClass : definition514MarkedExactFAtRootClass parameters ell Q ambient =
      definition514Equation561MarkedClassChoiceSection choice :=
    definition514Equation561NormalizedAssembly_markedClass_eq_section choice
  calc
    _ = definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
        equation515 epsilon fA cumulant integrable
        (definition514MarkedExactFAtRootClass parameters ell Q ambient) :=
      congrArg (definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
        equation515 epsilon fA cumulant integrable) sameClass.symm
    _ = definition514MarkedEquation542OrbitAverage penrose ambient epsilon fA cumulant :=
      definition514MarkedEquation542ClassOrbitAverage_eq_of_isNormalized
        ambient normalized penrose equation515 epsilon fA cumulant integrable

end

end Boltzmann.HardSphere
