module

public import Boltzmann.HardSphere.Definition514OuterClassChoiceSection
public import Boltzmann.HardSphere.Definition514MarkedNormalizedOrbitAverage

/-!
# Actual section-ambient normalization and its marked orbit average

Remark 5.13, printed p. 48, and the proof of (5.61), printed pp. 53--54,
fix the complete particle-label set before averaging nonroot labels. For
an arbitrary literal root set `Q`, the existing convention uses the
canonical interval strictly above `Q.sup id` for the nonroot labels.

The existing independent-class-choice section already constructs an RHS
with this exact interval. Its actual reconstruction recovers the literal
nonroot label set, whose cardinality is the actual nonroot line number.
Together with the original root/nonroot label partition, this proves that
the section's own ambient is normalized; no normalization is assumed.

Consequently its descended class average equals the direct finite marked
orbit average of that same ambient. Equation (5.15), the existing coherent
cumulant family, and uniform normalized-orbit integrability stay explicit.
The marking, factorial denominator, and original Penrose weights are not
replaced. No normalization or class-average identity is inferred for the
independently chosen retained component, and no product factorization or
unrestricted weighted (5.61) identity is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}

/-- The existing class-choice section's actual reconstructed ambient has
the canonical complete `Q`-normalized label set, with its own actual
nonroot line count. -/
theorem definition514Equation561ClassChoiceReconstruction_ambient_isNormalized
    (choice : Definition514Equation561IndependentClassChoice parameters ell Q) :
    Definition514QNormalizedLabelSet
      (definition514Equation561ActualPermutationRobustReconstruction
        (definition514Equation561IndependentRHSRealizationOf
          (definition514Equation561IndependentRHSOfClassChoice choice))).ambient := by
  let rhs := definition514Equation561IndependentRHSOfClassChoice choice
  let realization := definition514Equation561IndependentRHSRealizationOf rhs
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

/-- On the existing section, the quotient average is the direct finite
marked orbit average of its already-normalized actual ambient. Only the
existing uniform normalized integrability is used, not a new analytic
assumption on independently chosen component representatives. -/
theorem definition514Equation561MarkedClassChoiceSection_classOrbitAverage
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
          (definition514Equation561IndependentRHSRealizationOf
            (definition514Equation561IndependentRHSOfClassChoice choice))).ambient
        epsilon fA cumulant := by
  let ambient :=
    (definition514Equation561ActualPermutationRobustReconstruction
      (definition514Equation561IndependentRHSRealizationOf
        (definition514Equation561IndependentRHSOfClassChoice choice))).ambient
  change definition514MarkedEquation542ClassOrbitAverage parameters ell Q penrose
      equation515 epsilon fA cumulant integrable
      (definition514MarkedExactFAtRootClass parameters ell Q ambient) =
    definition514MarkedEquation542OrbitAverage penrose ambient epsilon fA cumulant
  rw [definition514MarkedEquation542ClassOrbitAverage_mk]
  funext z
  exact (definition514MarkedEquation542OrbitAverage_eq_of_normalized_iso
    (definition514QNormalizationMarkedIso ambient).symm
    (definition514QNormalizedMarkedExactFAtRoot_isNormalized ambient)
    (definition514Equation561ClassChoiceReconstruction_ambient_isNormalized choice)
    equation515 epsilon fA cumulant (integrable ambient) z).symm

end

end Boltzmann.HardSphere
