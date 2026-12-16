module

public import Boltzmann.HardSphere.Definition514MarkedOrbitProductReindexing
public import Boltzmann.HardSphere.Remark513Definition511Average

/-!
# Normalized representatives of the same independent equation-(5.61) RHS

Remark 5.13, printed p. 48, first fixes a complete finite label set before
forming a class orbit average. Proposition 5.16, printed pp. 52--54,
(5.61)--(5.69), separately chooses component classes and allocates nonroot
labels. The existing independent RHS realization does not require its
selected representatives to have normalized complete label sets.

Here any actual realization is replaced by another realization of the SAME
RHS. The retained representative keeps its literal root labels and uses
the existing arbitrary-root normalization. Its previous-label marking is
transported on the same intrinsic lines, so root descent is preserved.
Every single representative uses the existing Remark-5.13 normalization.
All original molecule data and allocation blocks remain unchanged; the
label-to-block equivalences are composed through the actual nonroot-line
carriers. Both kinds of quotient class are preserved by genuine isomorphisms.

This constructs normalized representatives, not invariance of an old raw
Penrose orbit average under normalization. No pointwise product law,
integrability, class-sum identity, or Proposition-5.16 conclusion is assumed
or established here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule
open Definition514MarkedExactFAtRootIso
open Classical

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  {rhs : Definition514Equation561IndependentRHS parameters ell Q}

private def normalizedRetained
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514AnyRootMarkedExactF parameters ell where
  rootLabels := realization.retainedRepresentative.rootLabels
  marked := definition514QNormalizedMarkedExactFAtRoot
    realization.retainedRepresentative.marked

private def normalizedRetainedIso
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514AnyRootMarkedExactFIso realization.retainedRepresentative
      (normalizedRetained realization) where
  moleculeIso := (definition514QNormalizationMarkedIso
    realization.retainedRepresentative.marked).moleculeIso
  previous_mem_map := (definition514QNormalizationMarkedIso
    realization.retainedRepresentative.marked).previous_mem_map

private theorem normalizedRetained_linesLabeledBy
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (normalizedRetained realization).marked.molecule.1.labels.linesLabeledBy
        (normalizedRetained realization).marked.previousLabels =
      realization.retainedRepresentative.marked.molecule.1.labels.linesLabeledBy
        realization.retainedRepresentative.marked.previousLabels := by
  ext line
  exact (LineLabeling.mem_linesLabeledBy _ _ _).trans
    (((normalizedRetainedIso realization).previous_mem_map line).trans
      (LineLabeling.mem_linesLabeledBy _ _ _).symm)

private theorem normalizedRetained_qualified
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514RootDescendsIntoLabels
      (normalizedRetained realization).marked.molecule.1
      (normalizedRetained realization).marked.previousLabels := by
  refine ⟨(normalizedRetained realization).marked.previousLabels_subset, ?_⟩
  change Definition514RootDescendsInto
    realization.retainedRepresentative.marked.molecule.1.data
    ((normalizedRetained realization).marked.molecule.1.labels.linesLabeledBy
      (normalizedRetained realization).marked.previousLabels)
  rw [normalizedRetained_linesLabeledBy]
  exact realization.retainedQualified.2

/-- Normalize every chosen component representative while keeping the
independent RHS, its literal component blocks, and all quotient choices. -/
def definition514Equation561NormalizedIndependentRHSRealization
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    Definition514Equation561IndependentRHSRealization rhs where
  retainedRepresentative := normalizedRetained realization
  retainedRootLabels_eq := realization.retainedRootLabels_eq
  retainedClass_eq := by
    have sameClass :
        definition514AnyRootMarkedExactFClass parameters ell
            (normalizedRetained realization) =
          definition514AnyRootMarkedExactFClass parameters ell
            realization.retainedRepresentative :=
      Quotient.sound ⟨(normalizedRetainedIso realization).symm⟩
    exact sameClass.trans realization.retainedClass_eq
  retainedQualified := normalizedRetained_qualified realization
  singleRepresentatives := fun root =>
    definition57ExactFRemark513NormalizedRepresentative parameters ell 1
      (realization.singleRepresentatives root)
  singleClass_eq := fun root =>
    (definition511FClass_normalizedRepresentative parameters ell 1
      (realization.singleRepresentatives root)).trans
        (realization.singleClass_eq root)
  componentBlocks := realization.componentBlocks
  allocation_blocks := realization.allocation_blocks
  componentBlocks_subset := realization.componentBlocks_subset
  componentBlocks_disjoint := realization.componentBlocks_disjoint
  retainedNonrootLabelEquiv :=
    ((nonrootLineEquivNonrootLabelSet
      (normalizedRetained realization).marked.molecule.1).symm.trans
        (nonrootLineEquivNonrootLabelSet
          realization.retainedRepresentative.marked.molecule.1)).trans
            realization.retainedNonrootLabelEquiv
  singleNonrootLabelEquiv := fun root =>
    ((nonrootLineEquivNonrootLabelSet
      (definition57ExactFRemark513NormalizedRepresentative parameters ell 1
        (realization.singleRepresentatives root)).1).symm.trans
          (nonrootLineEquivNonrootLabelSet
            (realization.singleRepresentatives root).1)).trans
              (realization.singleNonrootLabelEquiv root)

/-- The replacement is a genuine marked isomorphism on each actual
component, with its own unchanged literal root-label carrier. -/
def definition514Equation561NormalizedIndependentRHSRealization_componentIso
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    Definition514MarkedExactFAtRootIso
      (definition514Equation561RealizedMarkedComponent realization part)
      (definition514Equation561RealizedMarkedComponent
        (definition514Equation561NormalizedIndependentRHSRealization realization)
        part) := by
  cases part with
  | none =>
      exact definition514QNormalizationMarkedIso
        realization.retainedRepresentative.marked
  | some root =>
      refine {
        moleculeIso := definition57ExactFRemark513NormalizationIso
          parameters ell 1 (realization.singleRepresentatives root)
        previous_mem_map := ?_ }
      intro line
      change _ ∈ (∅ : Finset ℕ) ↔ _ ∈ (∅ : Finset ℕ)
      simp only [Finset.notMem_empty]

/-- Every actual marked component of the replacement has the complete
arbitrary-root normalized label set, including empty components. -/
theorem definition514Equation561NormalizedIndependentRHSRealization_isNormalized
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    Definition514QNormalizedLabelSet
      (definition514Equation561RealizedMarkedComponent
        (definition514Equation561NormalizedIndependentRHSRealization realization)
        part) := by
  cases part with
  | none =>
      exact definition514QNormalizedMarkedExactFAtRoot_isNormalized
        realization.retainedRepresentative.marked
  | some root =>
      apply (definition514QNormalizedLabelSet_iff_remark513_of_Icc
        (definition514Equation561RealizedMarkedComponent
          (definition514Equation561NormalizedIndependentRHSRealization realization)
          (some root))).mpr
      exact definition57ExactFRemark513NormalizedRepresentative_isNormalized
        parameters ell 1 (realization.singleRepresentatives root)

/-- Only labels and their transported marking change; all five raw carriers,
incidence, layer data, and initial-link endpoint data remain literal. -/
theorem definition514Equation561NormalizedIndependentRHSRealization_component_data
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (part : Definition514Equation561Component rhs.classChoice) :
    (definition514Equation561RealizedMarkedComponent
        (definition514Equation561NormalizedIndependentRHSRealization realization)
        part).molecule.1.data =
      (definition514Equation561RealizedMarkedComponent realization part).molecule.1.data := by
  cases part <;> rfl

/-- The exact allocated literal label blocks are not reselected. -/
theorem definition514Equation561NormalizedIndependentRHSRealization_componentBlocks
    (realization : Definition514Equation561IndependentRHSRealization rhs) :
    (definition514Equation561NormalizedIndependentRHSRealization realization).componentBlocks =
      realization.componentBlocks :=
  rfl

end

end Boltzmann.HardSphere
