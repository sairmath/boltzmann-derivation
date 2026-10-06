module

public import Boltzmann.HardSphere.Definition57PostcomposeLabelsRetainedClassAction
public import Boltzmann.HardSphere.PenroseClasses

/-!
# The normalized class carries the normalized tail subset

The ambient label action of the previous module sends the physical retained
label set of a class to its image.  That is not yet the statement the
equation-(5.37) subset normalization needs, which is about the admissible tail
subset itself: a class whose tail subset is the first fixed-cardinality subset
must be sent to a class whose tail subset is the second.

This module proves exactly that, for the equation-(5.37) tail-subset
normalization permutation.  Two facts drive it.  On a tail label `s+1+i` the
permutation is the one-based tail action, so it is `s+1+j` for the image `j` of
`i` under the selected tail permutation, which carries the first subset onto
the second.  On any other ambient label it is a root label, which is fixed and
therefore cannot become a tail label.

The root-label case uses the already available class-level ambient bound on
physical retained labels.

The module then records the other half at representative level.  Definition-3.3
equivalence asks labels to agree only on root lines, so a root-fixing ambient
permutation leaves the Definition-5.11 class of a representative unchanged; the
identity data isomorphism already witnesses it.  No order condition is needed
for this step.  That does not make the Definition-5.7(2c) certificate
redundant: the order condition is what the covariance of the source operator
under the relabeling will require, which is a different statement and is not
proved here.

What is still missing: the Definition-5.11 invariance is proved for
representatives, not yet transported through the retained-class projection, so
the placement-fiber bijection is not yet available.  The aggregate covariance
hypothesis `subset_eq_normalized` is untouched.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The normalization permutation on a tail label -/

/-- On the one-based label of a tail coordinate the normalization permutation
is the selected tail permutation, read in paper labels. -/
theorem definition537TailSubsetNormalizationNatPermutation_tail
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q) (index : Fin n) :
    definition537TailSubsetNormalizationNatPermutation s first second
        (s + 1 + index.1) =
      s + 1 + (definition537TailSubsetPermutation first second index).1 := by
  have value := definition537OneBasedTailEmbedding_value (s := s) (n := n) index
  have ambient :=
    definition537TailSubsetNormalizationNatPermutation_apply_ambient s first
      second (definition537OneBasedTailEmbedding s n index)
  have tail :=
    congrArg Subtype.val
      (definition537OneBasedRootFixedTailSubsetPermutation_tail s first second
        index)
  rw [← value, ambient, tail,
    definition537OneBasedTailEmbedding_value]

/-! ## Transport of the admissible tail subset -/

/-- The normalization permutation sends a retained class carrying the first
fixed-cardinality tail subset to one carrying the second.

Specialized at the normalized subset, this is the transport the
equation-(5.37) subset normalization performs. -/
theorem definition537PhysicalNonrootTailSubset_normalize
    {ell s n q : ℕ} {parameters : Definition57Parameters}
    (retained : Definition510Equation517PhysicalRetainedClass
      (s + n) ell s parameters)
    (first second : Definition537FixedCardTailSubset n q)
    (carries : definition537PhysicalNonrootTailSubset retained = first.1) :
    definition537PhysicalNonrootTailSubset
        (Definition510Equation517PhysicalRetainedClass.normalize retained
          (definition537TailSubsetNormalizationNatPermutation s first second)
          (definition537TailSubsetNormalizationNatPermutation_admissible s
            first second)) =
      second.1 := by
  classical
  refine Finset.ext fun index ↦ ?_
  rw [definition537_mem_physicalNonrootTailSubset_normalize_iff]
  constructor
  · intro image_mem
    obtain ⟨label, label_mem, label_value⟩ := Finset.mem_image.mp image_mem
    have label_bounds :=
      Finset.mem_Icc.mp
        (definition537PhysicalRetainedLabelSet_subset_Icc retained label_mem)
    have root_excluded : s + 1 ≤ label := by
      by_contra not_tail
      have root_mem : label ∈ Finset.Icc 1 s :=
        Finset.mem_Icc.mpr ⟨label_bounds.1, by omega⟩
      have fixed :=
        definition537TailSubsetNormalizationNatPermutation_fixes_root s first
          second root_mem
      omega
    have source_lt : label - (s + 1) < n := by omega
    have source_value : label = s + 1 + (label - (s + 1)) := by omega
    have source_mem : (⟨label - (s + 1), source_lt⟩ : Fin n) ∈ first.1 := by
      rw [← carries, definition537_mem_physicalNonrootTailSubset_iff]
      rw [← source_value]
      exact label_mem
    have action :=
      definition537TailSubsetNormalizationNatPermutation_tail s first second
        ⟨label - (s + 1), source_lt⟩
    rw [← source_value] at action
    have image_value :
        definition537TailSubsetPermutation first second
            ⟨label - (s + 1), source_lt⟩ = index := by
      apply Fin.ext
      omega
    rw [← image_value]
    exact definition537TailSubsetPermutation_mem first second _ source_mem
  · intro index_mem
    rw [← definition537TailSubsetPermutation_map_eq first second,
      Finset.mem_map] at index_mem
    obtain ⟨source, source_mem, source_value⟩ := index_mem
    have tail_mem : s + 1 + source.1 ∈
        definition537PhysicalRetainedLabelSet retained := by
      rw [← definition537_mem_physicalNonrootTailSubset_iff, carries]
      exact source_mem
    refine Finset.mem_image.mpr ⟨s + 1 + source.1, tail_mem, ?_⟩
    rw [definition537TailSubsetNormalizationNatPermutation_tail s first second
      source]
    exact congrArg (fun value : Fin n ↦ s + 1 + value.1) source_value

end

end Boltzmann.HardSphere

namespace Boltzmann.Molecule

open Boltzmann.HardSphere

noncomputable section

/-! ## Definition-3.3 equivalence of a postcomposed representative -/

/-- A root-fixing ambient permutation gives a Definition-3.3 equivalence
between a labeled molecule and its postcomposition.

Definition 3.3 asks labels to agree on root lines only, so the identity data
isomorphism witnesses it. -/
def LabeledMoleculeIso.ofPostcomposeLabels (M : LabeledMolecule)
    (sigma : Equiv.Perm ℕ)
    (root_fixed : ∀ line : M.data.incidence.Line,
      M.data.layers.IsRootLine line → sigma (M.labels line) = M.labels line) :
    LabeledMoleculeIso M (M.postcomposeLabels sigma) where
  dataIso := MoleculeDataIso.refl M.data
  rootLabel_map line hroot := by
    change sigma (M.labels
      ((RawIncidenceIso.refl M.data.incidence).lineEquiv line)) =
        M.labels line
    rw [RawIncidenceIso.refl_lineEquiv_apply]
    exact root_fixed line hroot

end

end Boltzmann.Molecule

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The Definition-5.11 class of a postcomposed representative -/

/-- The source-exact `F_Lambda^err` representative predicate survives
postcomposition by a root-fixing ambient permutation. -/
theorem Definition57ExactIsFErrorRepresentative.postcomposeLabels
    {parameters : Definition57Parameters} {ell s : ℕ}
    {M : LabeledMolecule} {sigma : Equiv.Perm ℕ}
    (root_fixed : ∀ line : M.data.incidence.Line,
      M.data.layers.IsRootLine line → sigma (M.labels line) = M.labels line)
    (isError : Definition57ExactIsFErrorRepresentative parameters ell s M) :
    Definition57ExactIsFErrorRepresentative parameters ell s
      (M.postcomposeLabels sigma) :=
  ⟨⟨isError.1.1, isError.1.2.1,
      Definition57RootLabelsAreInitialSegment.postcomposeLabels root_fixed
        isError.1.2.2.1,
      isError.1.2.2.2.1, isError.1.2.2.2.2.1, isError.1.2.2.2.2.2⟩,
    isError.2.1, isError.2.2⟩

/-- Postcomposition by a root-fixing ambient permutation does not change the
Definition-5.11 error class of a representative.

This is the Definition-5.11 half of the equation-(5.37) subset normalization,
and it needs no order condition: Definition 3.3 constrains labels only on root
lines. -/
theorem definition511FErrorClass_postcomposeLabels
    {parameters : Definition57Parameters} {ell s : ℕ}
    (M : Definition57ExactFError parameters ell s) (sigma : Equiv.Perm ℕ)
    (root_fixed : ∀ line : M.1.data.incidence.Line,
      M.1.data.layers.IsRootLine line →
        sigma (M.1.labels line) = M.1.labels line) :
    definition511FErrorClass parameters ell s
        ⟨M.1.postcomposeLabels sigma,
          Definition57ExactIsFErrorRepresentative.postcomposeLabels root_fixed
            M.2⟩ =
      definition511FErrorClass parameters ell s M :=
  Quotient.sound
    ⟨(LabeledMoleculeIso.ofPostcomposeLabels M.1 sigma root_fixed).symm⟩

end

end Boltzmann.HardSphere
