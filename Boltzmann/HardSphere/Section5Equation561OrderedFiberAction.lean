module

public import Boltzmann.HardSphere.Definition514AmbientAllocationPermutationEquiv
public import Boltzmann.HardSphere.Definition514OrderPreservingIndependentRHSRealization
public import Boltzmann.HardSphere.Definition514ActualPermutationRobustReconstruction

/-!
# The actual nonconstant component permutation in the (5.61) allocation

Locked source: arXiv:2408.07818v3, Proposition 5.16, printed pp. 53--54,
equations (5.64)--(5.67), and Definition 5.7(2c), printed p. 41.

An ambient nonroot permutation encodes an allocation and one permutation on
each actual component. The existing decoder uses increasing block charts.
For its actual increasing realization, the within-block order of the
relabeled ambient lines is exactly the order in the PERMUTED component.

In particular the component permutation is retained; it is not replaced by
the identity and a generally nonconstant orbit is not collapsed. These are
pointwise literal-label statements, not a claim of Penrose naturality under
arbitrary molecule-data isomorphisms. The two-line comparison is for nonroot
lines. For the actual finite assembly, the lift is proved equal to its
existing structural line embedding on both retained and single branches.
Root/nonroot comparisons, the weight transport, and the original (5.61)
sum remain separate obligations.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

variable {parameters : Definition57Parameters} {ell : ℕ} {Q : Finset ℕ}
  {rhs : Definition514Equation561IndependentRHS parameters ell Q}

/-- In the existing increasing realization, reference-block comparison is
exactly comparison of the component's own original labels. -/
theorem section5Equation561OrderedReferenceLabel_lt_iff
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        (definition514Equation561OrderPreservingIndependentRHSRealization realization))
    (part : Definition514Equation561Component rhs.classChoice)
    (first second : NonrootLine
      (definition514Equation561RealizedMarkedComponent
        (definition514Equation561OrderPreservingIndependentRHSRealization realization)
        part).molecule.1.data.layers) :
    (section5Equation561ReferenceLabelEquiv reconstruction part first).1 <
        (section5Equation561ReferenceLabelEquiv reconstruction part second).1 ↔
      (definition514Equation561RealizedMarkedComponent
        (definition514Equation561OrderPreservingIndependentRHSRealization realization)
        part).molecule.1.labels first.1 <
      (definition514Equation561RealizedMarkedComponent
        (definition514Equation561OrderPreservingIndependentRHSRealization realization)
        part).molecule.1.labels second.1 := by
  cases part with
  | none =>
      exact
        (definition514Equation561OrderPreservingIndependentRHSRealization_retainedNonrootLabelEquiv_strictMono
          realization).lt_iff_lt
  | some root =>
      exact
        (definition514Equation561OrderPreservingIndependentRHSRealization_singleNonrootLabelEquiv_strictMono
          realization root).lt_iff_lt

/-- The encoded component permutation, rather than the original component,
has exactly the within-block order of the actual ambient relabeling. The
statement is uniform over all ambient permutations and all allocations. -/
theorem section5Equation561OrderedRelabeledAmbientNonrootLift_lt_iff
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (reconstruction :
      Definition514Equation561PermutationRobustExactFComponentReconstruction
        (definition514Equation561OrderPreservingIndependentRHSRealization realization))
    (ambientPermutation : NonrootLinePermutation reconstruction.ambient.molecule.1)
    (part : Definition514Equation561Component rhs.classChoice)
    (first second : NonrootLine
      (definition514Equation561RealizedMarkedComponent
        (definition514Equation561OrderPreservingIndependentRHSRealization realization)
        part).molecule.1.data.layers) :
    (definition514MarkedRelabelByNonrootPermutation
        reconstruction.ambient ambientPermutation).molecule.1.labels
        (section5Equation561AmbientNonrootLift reconstruction part first).1 <
      (definition514MarkedRelabelByNonrootPermutation
        reconstruction.ambient ambientPermutation).molecule.1.labels
        (section5Equation561AmbientNonrootLift reconstruction part second).1 ↔
      (definition514MarkedRelabelByNonrootPermutation
        (definition514Equation561RealizedMarkedComponent
          (definition514Equation561OrderPreservingIndependentRHSRealization realization) part)
        ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstruction ambientPermutation).2 part)).molecule.1.labels first.1 <
      (definition514MarkedRelabelByNonrootPermutation
        (definition514Equation561RealizedMarkedComponent
          (definition514Equation561OrderPreservingIndependentRHSRealization realization) part)
        ((definition514Equation561ConstructedAmbientAllocatedPermutationEquiv
          reconstruction ambientPermutation).2 part)).molecule.1.labels second.1 := by
  exact (section5Equation561RelabeledAmbientNonrootLift_lt_iff
      reconstruction ambientPermutation part first second).trans
    (section5Equation561OrderedReferenceLabel_lt_iff realization reconstruction part _ _)

/-- For the actual finite assembly, the retained reference-label lift is
the existing structural component-line embedding, not a fresh choice. -/
theorem section5Equation561ActualRetainedNonrootLift_eq_embedding
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (line : NonrootLine realization.retainedRepresentative.marked.molecule.1.data.layers) :
    (section5Equation561AmbientNonrootLift
      (definition514Equation561ActualPermutationRobustReconstruction realization)
      none line).1 =
      definition514Equation561AssembledComponentLineEmbedding realization none line.1 := by
  apply (definition514Equation561AssembledMolecule realization).labels.injective
  exact (section5Equation561AmbientNonrootLift_label
      (definition514Equation561ActualPermutationRobustReconstruction realization)
      none line).trans
    ((definition514Equation561RetainedAllocatedLabel_nonroot realization line.1 line.2).symm.trans
      (definition514Equation561AssembledComponentLineEmbedding_label
        realization none line.1).symm)

/-- The same structural identification for every actual single-root
summand. In particular no single component is replaced by an arbitrary
same-cardinality carrier. -/
theorem section5Equation561ActualSingleNonrootLift_eq_embedding
    (realization : Definition514Equation561IndependentRHSRealization rhs)
    (root : Definition514Equation561DiscardedRoot rhs.classChoice)
    (line : NonrootLine (realization.singleRepresentatives root).1.data.layers) :
    (section5Equation561AmbientNonrootLift
      (definition514Equation561ActualPermutationRobustReconstruction realization)
      (some root) line).1 =
      definition514Equation561AssembledComponentLineEmbedding realization (some root) line.1 := by
  apply (definition514Equation561AssembledMolecule realization).labels.injective
  exact (section5Equation561AmbientNonrootLift_label
      (definition514Equation561ActualPermutationRobustReconstruction realization)
      (some root) line).trans
    ((definition514Equation561SingleAllocatedLabel_nonroot
      realization root line.1 line.2).symm.trans
      (definition514Equation561AssembledComponentLineEmbedding_label
        realization (some root) line.1).symm)

end

end Boltzmann.HardSphere
