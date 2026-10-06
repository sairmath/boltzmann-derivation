module

public import Boltzmann.HardSphere.Definition57OrderPreservingLabelPostcomposition
public import Boltzmann.HardSphere.Proposition512Equation537PhysicalTailPermutation

/-!
# The equation-(5.37) subset normalization as a Definition-5.7(2c) relabeling

Equation (5.37) compares the aggregate at an arbitrary admissible tail
subset with the aggregate at the normalized subset of the same class.  The
comparison map is the root-fixed extension of the selected tail-subset
equivalence, which is the increasing enumeration.  This file shows that on
any molecule labelled inside the source subset that map is an
order-preserving non-root relabeling in the exact sense of
`Definition57OrderPreservingNonrootRelabeling`, so it is a relabeling of the
kind Definition 5.7(2c) on locked page 41 transports the Penrose operator
along.

The companion file for a strict retained class proves the same thing for the
class's own normalization permutation.  This one is stated for a bare pair of
fixed-cardinality subsets, which is the form the regular and error
integrated-subset aggregates use, and it takes the labelling situation of a
placement as an explicit hypothesis: labels are ambient, retained by the
source subset, and root lines carry root labels.

What this does not do is prove the aggregate identity.  The
`subset_eq_normalized` field of
`Definition537PhysicalRegularIntegratedSubsetCovarianceBoundary` compares two
double series of integrals; besides this relabeling it needs equation (5.15)
at the relevant Penrose realization, the placement and discarded-complement
fiber correspondences, and the measure-preserving coordinate change.  None of
those is supplied here.
-/

@[expose] public section

namespace Boltzmann.HardSphere

open Boltzmann.Molecule

noncomputable section

/-! ## The ambient permutation of natural-number labels -/

/-- The root-fixed subset permutation extended to all natural numbers.  Only
its action on the ambient interval `[1,s+n]` is used; outside that interval
the extension is unspecified. -/
def definition537TailSubsetNormalizationNatPermutation
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q) : Equiv.Perm ℕ :=
  (definition537OneBasedRootFixedTailSubsetPermutation s first
    second).extendSubtype

/-- On an ambient one-based label the extension agrees with the one-based
root-fixed permutation. -/
theorem definition537TailSubsetNormalizationNatPermutation_apply_ambient
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    (label : Definition46ParticleLabel (s + n)) :
    definition537TailSubsetNormalizationNatPermutation s first second
        label.1 =
      (definition537OneBasedRootFixedTailSubsetPermutation s first second
        label).1 :=
  Equiv.extendSubtype_apply_of_mem
    (definition537OneBasedRootFixedTailSubsetPermutation s first second)
    label.1 label.2

/-- Every root label is fixed by the extension. -/
theorem definition537TailSubsetNormalizationNatPermutation_fixes_root
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    {label : ℕ} (label_mem : label ∈ Finset.Icc 1 s) :
    definition537TailSubsetNormalizationNatPermutation s first second
        label = label := by
  have bounds := Finset.mem_Icc.mp label_mem
  have ambient_mem : label ∈ Finset.Icc 1 (s + n) :=
    Finset.mem_Icc.mpr ⟨bounds.1, by omega⟩
  have package_eq :
      (⟨label, ambient_mem⟩ : Definition46ParticleLabel (s + n)) =
        (definition46ParticleLabelEquivFin (s + n)).symm
          (Fin.castAdd n ⟨label - 1, by omega⟩) := by
    apply Subtype.ext
    rw [definition537OneBasedRootLabel_value]
    show label = label - 1 + 1
    omega
  calc
    definition537TailSubsetNormalizationNatPermutation s first second
        label =
        (definition537OneBasedRootFixedTailSubsetPermutation s first second
          ⟨label, ambient_mem⟩).1 :=
      definition537TailSubsetNormalizationNatPermutation_apply_ambient
        s first second ⟨label, ambient_mem⟩
    _ = label := by
      rw [package_eq,
        definition537OneBasedRootFixedTailSubsetPermutation_root,
        definition537OneBasedRootLabel_value]
      show label - 1 + 1 = label
      omega

/-- The extension preserves the strict order of the retained labels. -/
theorem definition537TailSubsetNormalizationNatPermutation_lt_iff_of_retained
    (s : ℕ) {n q : ℕ}
    (first second : Definition537FixedCardTailSubset n q)
    {source target : Definition46ParticleLabel (s + n)}
    (source_retained : Definition537OneBasedRetainedLabel s first source)
    (target_retained : Definition537OneBasedRetainedLabel s first target) :
    (definition537TailSubsetNormalizationNatPermutation s first second
          source.1 <
        definition537TailSubsetNormalizationNatPermutation s first second
          target.1) ↔
      source.1 < target.1 := by
  rw [definition537TailSubsetNormalizationNatPermutation_apply_ambient,
    definition537TailSubsetNormalizationNatPermutation_apply_ambient]
  exact definition537OneBasedRootFixedTailSubsetPermutation_lt_iff_of_retained
    s first second source_retained target_retained

/-! ## Molecules labelled inside one tail subset -/

/-- A molecule whose particle labels are ambient one-based labels retained
by a tail subset, with every root line carrying a root label.  This is the
labelling situation of a placement of a Definition-5.11 class at that
subset. -/
structure Definition537SubsetRetainedMolecule (s : ℕ) {n q : ℕ}
    (first : Definition537FixedCardTailSubset n q)
    (M : LabeledMolecule) : Prop where
  label_mem : ∀ line : M.data.incidence.Line,
    M.labels line ∈ Finset.Icc 1 (s + n)
  label_retained : ∀ line : M.data.incidence.Line,
    Definition537OneBasedRetainedLabel s first ⟨M.labels line, label_mem line⟩
  rootLabel_mem : ∀ line : M.data.incidence.Line,
    M.data.layers.IsRootLine line → M.labels line ∈ Finset.Icc 1 s

/-- The equation-(5.37) subset normalization is a Definition-5.7(2c)
order-preserving non-root relabeling of every molecule labelled inside the
source subset. -/
def Definition537SubsetRetainedMolecule.orderPreservingRelabeling
    {s n q : ℕ} {first : Definition537FixedCardTailSubset n q}
    {M : LabeledMolecule}
    (retained : Definition537SubsetRetainedMolecule s first M)
    (second : Definition537FixedCardTailSubset n q) :
    Definition57OrderPreservingNonrootRelabeling M
      (M.postcomposeLabels
        (definition537TailSubsetNormalizationNatPermutation s first
          second)) :=
  Definition57OrderPreservingNonrootRelabeling.ofLabelPostcomposition M
    (definition537TailSubsetNormalizationNatPermutation s first second)
    (fun line hroot ↦
      definition537TailSubsetNormalizationNatPermutation_fixes_root
        s first second (retained.rootLabel_mem line hroot))
    (fun _first _second order ↦
      (definition537TailSubsetNormalizationNatPermutation_lt_iff_of_retained
        s first second (retained.label_retained _second)
        (retained.label_retained _first)).mpr order)

end

end Boltzmann.HardSphere
