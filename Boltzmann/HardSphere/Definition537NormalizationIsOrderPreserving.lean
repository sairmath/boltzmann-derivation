module

public import Boltzmann.HardSphere.Definition537NormalizedRetainedFiberProjection
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalSubsetNormalizationCertificate

/-!
# The normalization action is a Definition-5.7(2c) relabeling

The placement-fiber correspondence moves a retained representative by
postcomposing its labels with the equation-(5.37) normalization permutation.
Separately, the repository already has a Definition-5.7(2c) certificate for
that permutation, but only for molecules assumed to be labelled inside the
source tail subset.  The link between the two was left unformalized.

This module supplies it.  A retained representative whose class carries the
first admissible tail subset is labelled inside that subset: every label lies
in the ambient bound, every root line carries a root label because the root
labels are the initial segment, and every label is either a root label or the
label of a tail coordinate belonging to the subset, the last because the tail
subset is read off the physical retained label set.

Consequently the action used by the placement-fiber correspondence is an
order-preserving non-root relabeling in the sense of Definition 5.7(2c),
footnote 8 included.

This is a bridge between two existing objects.  It proves no covariance of any
source operator, and the pointwise covariance hypothesis of the equation-(5.37)
reduction is untouched.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## A retained representative is labelled inside its tail subset -/

/-- A retained representative whose class carries the first admissible tail
subset is a molecule labelled inside that subset. -/
theorem Definition537SubsetRetainedMolecule.ofRetainedRepresentative
    {ell s n q : ℕ} {parameters : Definition57Parameters}
    (representative : Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters)
    (first : Definition537FixedCardTailSubset n q)
    (carries : definition537PhysicalNonrootTailSubset
        (definition510Equation517PhysicalRetainedClass representative) =
      first.1) :
    Definition537SubsetRetainedMolecule s first representative.1 := by
  classical
  have label_mem : ∀ line : representative.1.data.incidence.Line,
      representative.1.labels line ∈ Finset.Icc 1 (s + n) := by
    intro line
    exact representative.2.2
      ((LineLabeling.mem_labelSet representative.1.labels
        (representative.1.labels line)).mpr ⟨line, rfl⟩)
  refine ⟨label_mem, ?_, ?_⟩
  · intro line
    have bounds := Finset.mem_Icc.mp (label_mem line)
    by_cases root_label : representative.1.labels line ≤ s
    · refine Or.inl ⟨⟨representative.1.labels line - 1, by omega⟩, ?_⟩
      refine Subtype.ext ?_
      rw [definition537OneBasedRootLabel_value]
      show representative.1.labels line =
        representative.1.labels line - 1 + 1
      omega
    · have index_lt : representative.1.labels line - (s + 1) < n := by omega
      have index_value :
          representative.1.labels line = s + 1 +
            (representative.1.labels line - (s + 1)) := by omega
      refine Or.inr ⟨⟨representative.1.labels line - (s + 1), index_lt⟩, ?_, ?_⟩
      · rw [← carries, definition537_mem_physicalNonrootTailSubset_iff]
        show s + 1 + (representative.1.labels line - (s + 1)) ∈
          definition537PhysicalRetainedLabelSet
            (definition510Equation517PhysicalRetainedClass representative)
        rw [← index_value]
        exact (LineLabeling.mem_labelSet representative.1.labels
          (representative.1.labels line)).mpr ⟨line, rfl⟩
      · refine Subtype.ext ?_
        rw [definition537OneBasedTailEmbedding_value]
        exact index_value
  · intro line hroot
    have initial :=
      Definition510Equation517PhysicalRetainedRepresentative.rootLabels_initial
        representative
    rw [← initial, LineLabeling.rootLabelSet]
    exact Finset.mem_image.mpr
      ⟨line, (representative.1.data.layers.mem_rootLines line).mpr hroot, rfl⟩

/-! ## The action is an order-preserving non-root relabeling -/

/-- The equation-(5.37) normalization action on a retained representative
carrying the first admissible tail subset is a Definition-5.7(2c)
order-preserving non-root relabeling onto the normalized representative.

This is the link that the placement-fiber correspondence was missing. -/
def definition537NormalizeRepresentative_orderPreservingRelabeling
    {ell s n q : ℕ} {parameters : Definition57Parameters}
    (representative : Definition510Equation517PhysicalRetainedRepresentative
      (s + n) ell s parameters)
    (first second : Definition537FixedCardTailSubset n q)
    (carries : definition537PhysicalNonrootTailSubset
        (definition510Equation517PhysicalRetainedClass representative) =
      first.1) :
    Definition57OrderPreservingNonrootRelabeling representative.1
      (Definition510Equation517PhysicalRetainedRepresentative.normalize
        representative
        (definition537TailSubsetNormalizationNatPermutation s first second)
        (definition537TailSubsetNormalizationNatPermutation_admissible s first
          second)).1 :=
  (Definition537SubsetRetainedMolecule.ofRetainedRepresentative representative
    first carries).orderPreservingRelabeling second

end

end Boltzmann.HardSphere
