module

public import Boltzmann.HardSphere.Definition57OrderPreservingLabelPostcomposition
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalRetainedNormalizationPermutation

/-!
# The equation-(5.37) normalization as a Definition-5.7(2c) relabeling

The equation-(5.37) normalization permutation carries the physical label set
of a strict retained class onto the initial segment `[1,|M|_p]`, fixing the
root block.  This file shows that it satisfies the hypothesis of Definition
5.7(2c) on locked page 41: for every representative of the class it is an
order-preserving non-root relabeling, in the exact sense of the structure
`Definition57OrderPreservingNonrootRelabeling`.

Both required conditions are already available.  Root labels are fixed
because the permutation is the identity on `[1,s]` and the root label set of
a retained class is exactly that interval.  Order is preserved because the
selected tail-subset equivalence is the increasing enumeration, which gives
strict monotonicity on the class's own label set; the ambient extension to
`ℕ` agrees with the one-based permutation on every carried label.

Locked page 49 restricts `p(M)` to `[|M|_p]` by appeal to Definition
5.7(2c).  This file supplies the relabeling that appeal quantifies over.  It
does not supply equation (5.15) itself: that is the realization boundary
`Definition57Equation515AtRealizationBoundary`, and the aggregate identity
`subset_eq_normalized` of the integrated reindexing boundary is likewise
untouched here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-- Every particle label carried by a retained representative lies in the
ambient one-based label interval. -/
theorem definition537PhysicalRetainedRepresentative_label_mem_Icc
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (representative : Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters)
    (line : representative.1.data.incidence.Line) :
    representative.1.labels line ∈ Finset.Icc 1 (s + n) := by
  refine definition537PhysicalRetainedLabelSet_subset_Icc
    (definition510Equation517PhysicalRetainedClass representative) ?_
  rw [definition537PhysicalRetainedLabelSet_mk]
  exact (representative.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩

/-- The ambient one-based packaging of a carried label. -/
def definition537PhysicalRetainedRepresentativeLabel
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (representative : Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters)
    (line : representative.1.data.incidence.Line) :
    Definition46ParticleLabel (s + n) :=
  ⟨representative.1.labels line,
    definition537PhysicalRetainedRepresentative_label_mem_Icc
      representative line⟩

/-- The equation-(5.37) normalization of a strict retained class is a
Definition-5.7(2c) order-preserving non-root relabeling of every
representative of that class. -/
def definition537PhysicalRetainedNormalizationOrderPreservingRelabeling
    {ell s n : ℕ} {parameters : Definition57Parameters}
    (representative : Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters) :
    Definition57OrderPreservingNonrootRelabeling representative.1
      (representative.1.postcomposeLabels
        (definition537PhysicalRetainedNormalizationPermutation
          (definition510Equation517PhysicalRetainedClass representative))) :=
  Definition57OrderPreservingNonrootRelabeling.ofLabelPostcomposition
    representative.1
    (definition537PhysicalRetainedNormalizationPermutation
      (definition510Equation517PhysicalRetainedClass representative))
    (by
      intro line hroot
      refine definition537PhysicalRetainedNormalizationPermutation_fixes_root
        (definition510Equation517PhysicalRetainedClass representative) ?_
      rw [← definition537PhysicalRetainedRootLabelSet_eq_Icc
        (definition510Equation517PhysicalRetainedClass representative),
        definition537PhysicalRetainedRootLabelSet_mk]
      exact (representative.1.labels.mem_rootLabelSet
        representative.1.data.layers _).mpr ⟨line, hroot, rfl⟩)
    (by
      intro first second order
      have carried : ∀ line : representative.1.data.incidence.Line,
          representative.1.labels line ∈
            definition537PhysicalRetainedLabelSet
              (definition510Equation517PhysicalRetainedClass
                representative) := by
        intro line
        rw [definition537PhysicalRetainedLabelSet_mk]
        exact (representative.1.labels.mem_labelSet _).mpr ⟨line, rfl⟩
      rw [show definition537PhysicalRetainedNormalizationPermutation
            (definition510Equation517PhysicalRetainedClass representative)
            (representative.1.labels second) =
          (definition537PhysicalRetainedOneBasedNormalizationPermutation
            (definition510Equation517PhysicalRetainedClass representative)
            (definition537PhysicalRetainedRepresentativeLabel
              representative second)).1 from
        definition537PhysicalRetainedNormalizationPermutation_apply_ambient
          (definition510Equation517PhysicalRetainedClass representative)
          (definition537PhysicalRetainedRepresentativeLabel
            representative second),
        show definition537PhysicalRetainedNormalizationPermutation
            (definition510Equation517PhysicalRetainedClass representative)
            (representative.1.labels first) =
          (definition537PhysicalRetainedOneBasedNormalizationPermutation
            (definition510Equation517PhysicalRetainedClass representative)
            (definition537PhysicalRetainedRepresentativeLabel
              representative first)).1 from
        definition537PhysicalRetainedNormalizationPermutation_apply_ambient
          (definition510Equation517PhysicalRetainedClass representative)
          (definition537PhysicalRetainedRepresentativeLabel
            representative first)]
      exact
        (definition537PhysicalRetainedOneBasedNormalizationPermutation_lt_iff_of_mem_labelSet
          (definition510Equation517PhysicalRetainedClass representative)
          (carried second) (carried first)).mpr order)

end

end Boltzmann.HardSphere
